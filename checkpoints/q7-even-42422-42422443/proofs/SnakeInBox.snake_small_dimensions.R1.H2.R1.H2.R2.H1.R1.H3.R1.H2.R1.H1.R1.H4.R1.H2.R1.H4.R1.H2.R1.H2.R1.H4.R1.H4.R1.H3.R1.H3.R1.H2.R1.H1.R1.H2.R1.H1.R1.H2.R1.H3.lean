import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s41698 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 891813887597920312) (lf 90117)) (node (lf 127005875298467) (lf 138550008840236) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551833775) (lf 7674485122781442850828) (lf 140200551833775) (lf 140200551833775)) (node (lf 12986944728738600517712) (lf 7305658333195195957270) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1646737) (lf 3359067) (lf 972891874896052304) (lf 1646737)) (node (lf 130303739076749) (lf 112162400469046) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107521091) (lf 720654007852498958) (lf 6107521091) (lf 6107521091)) (node (lf 909411) (lf 7674566195271317061658) (lf 909411) (lf 909411))) (node (node (lf 10403111059) (lf 11543814188) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 138552827412566) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 936826793993306126) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 6936804522011184791584) (lf 2023669) (lf 2023669))) (node (node (lf 2214813711) (lf 15435874309) (lf 2214813711) (lf 2214813711)) (node (lf 66524279119897) (lf 1144031961552912470) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426865689) (lf 1044936275599491092) (lf 66526426865689) (lf 66526426865689)) (node (lf 14020088513050675216444) (lf 1153018272770555942) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1138823) (lf 3424565) (lf 882808887232200764) (lf 1138823)) (node (lf 7046832169) (lf 117659421818926) (lf 7046832169) (lf 7046832169)) (node (lf 97926090784102505085681668) (lf 6936651388628737638412) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811075) (lf 6936804516513626652694) (lf 811075) (lf 811075))) (node (node (lf 11476885643) (lf 3408231) (lf 140753058463836) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 981884781841825846) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132458639373) (lf 7969669057857863204878) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056363) (lf 1153018271965249562) (lf 2056363) (lf 2056363))) (node (node (lf 118207768879251) (lf 819754097153851444) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996995749) (lf 139653412798566) (lf 103915996995749) (lf 103915996995749)) (node (lf 51133264076883) (lf 828744798566531092) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389566517) (lf 7674701306558673305632) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375530511) (lf 17046683655) (lf 6375530511) (lf 6375530511)) (node (lf 94905178124558541550665754) (lf 17181925396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008925627771322520) (lf 972891874627551252) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304358953199) (lf 1044926379995152422) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1155205) (lf 3277117) (lf 1153049060572987452) (lf 1155205)) (node (lf 3959808043) (lf 116560312827956) (lf 3959808043) (lf 3959808043)) (node (lf 12027664485213765386246) (lf 8560027917512914272268) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214782563847118798918) (lf 1153024868766679062) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9961448974183116652550) (lf 3424627) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 12483231802) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062963875027697804) (lf 6936696425724523053070) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1957999) (lf 140747823874074) (lf 1957999) (lf 1957999))) (node (node (lf 3825475609) (lf 12214902838) (lf 3825475609) (lf 3825475609)) (node (lf 30239992635415) (lf 9298140910026889052236) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154714497220) (lf 828750296124751892) (lf 134154714497220) (lf 134154714497220)) (node (lf 7986798679) (lf 1153035864554209312) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013838499) (lf 116556286296071) (lf 12013838499) (lf 12013838499)) (node (lf 1548349) (lf 882806688678707256) (lf 1548349) (lf 1548349)) (node (lf 53332555817037) (lf 6493947550754970746902) (lf 53332555817037) (lf 53332555817037)) (node (lf 3293443) (lf 882802290162434096) (lf 3293443) (lf 3293443)))) (node (node (node (lf 204817) (lf 3342673) (lf 8560226106682844512324) (lf 204817)) (node (lf 33538124849165) (lf 954862084565925940) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028805) (lf 1153025967607234572) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642343) (lf 936831192174034966) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219409) (lf 3473789) (lf 5436219409) (lf 5436219409)) (node (lf 97318457376912) (lf 13691191372) (lf 97318457376912) (lf 97318457376912)) (node (lf 1712209) (lf 792711605917188110) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 7231871362397781671968) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14698111123) (lf 13690830855) (lf 14698111123) (lf 14698111123)) (node (lf 100617327796375) (lf 981901274516242516) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 1044926379994693652) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643491687329514818043960) (lf 1153018272636338212) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12148056227) (lf 138546787581957) (lf 12148056227) (lf 12148056227)) (node (lf 16980091053) (lf 1130531063778312272) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 7231844335302459260950) (lf 8523620447) (lf 8523620447)) (node (lf 3162383) (lf 1044931877553291312) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 1153035866164822072) (lf 155655)) (node (lf 8486322021408760414342) (lf 918828889500385324) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139650796044462) (lf 1152999579327774732) (lf 139650796044462) (lf 139650796044462)) (node (lf 12986944727638820388896) (lf 1153012774138593302) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 7379454317793767374980) (lf 3490139) (lf 114355518275664) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 123157516910646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698520779) (lf 972855590743343118) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 1153009475872096282) (lf 811083) (lf 811083))) (node (node (lf 14161240211) (lf 963864887183458348) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286643) (lf 14630649946) (lf 33538930286643) (lf 33538930286643)) (node (lf 5839151123) (lf 972855591012335630) (lf 5839151123) (lf 5839151123)) (node (lf 2056439) (lf 7969822190140798730272) (lf 2056439) (lf 2056439))) (node (node (lf 4228128791) (lf 1089648) (lf 4228128791) (lf 4228128791)) (node (lf 11511308765289616048152) (lf 9371954915616207143002) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297449857048) (lf 972880879511109652) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 141304224653501) (lf 1153022670817132582) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1204363) (lf 3424567) (lf 7969930291925018607676) (lf 1204363)) (node (lf 12416524455) (lf 11677859886) (lf 12416524455) (lf 12416524455)) (node (lf 117111478853827) (lf 1153003977374351372) (lf 117111478853827) (lf 117111478853827)) (node (lf 16443580613) (lf 828744800982728726) (lf 16443580613) (lf 16443580613))) (node (node (lf 9887652990688889487364) (lf 3342697) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 1035927977370370102) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939107644646129676) (lf 1153003977508569102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389533805) (lf 8560117997202043240474) (lf 8389533805) (lf 8389533805))) (node (node (lf 963853893275631750) (lf 12080021511) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424759972) (lf 16912449656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 82469680496660) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549813) (lf 7674728328156437577760) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551960982613441822734) (lf 112159112429644) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 105016045559987) (lf 82470016614422) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232909905947) (lf 140751447654420) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881521099734106302) (lf 7674674293757002055728) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 188423) (lf 3227973) (lf 972881979291402302) (lf 188423)) (node (lf 11611234443) (lf 126455917625396) (lf 11611234443) (lf 11611234443)) (node (lf 14430036163) (lf 7674638245168773726220) (lf 14430036163) (lf 14430036163)) (node (lf 131407277777063) (lf 855766398881218582) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11745222795) (lf 3375481) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688721) (lf 954865383637680186) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027415695) (lf 7969714093854136991758) (lf 14027415695) (lf 14027415695)) (node (lf 8523735143) (lf 6125057710773940551712) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 100064484524086) (lf 12416393367) (lf 12416393367)) (node (lf 93696104703966975552176150) (lf 9298167931624653324364) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106587159) (lf 936836688792256532) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783959) (lf 1153040262600785952) (lf 17114783959) (lf 17114783959))) (node (node (lf 801734203301724323) (lf 1008923973201428566) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 68723570810925) (lf 101163324899384) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605901) (lf 7231817313704694988822) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178761) (lf 7674737344151785357360) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598057) (lf 3490133) (lf 1153049061109858372) (lf 598057)) (node (lf 103915728511147) (lf 963869283820683316) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490512069) (lf 7969930265536739541004) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642313) (lf 972859989193064470) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14026940559) (lf 3383707) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 119860995244116) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192777) (lf 828740402936217614) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312604388730732592) (lf 1153012774809681952) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 981886983751221386) (lf 14228185172) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 7010591510958326464662) (lf 9298194957620464107604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270019068102) (lf 891809487940616212) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1040507) (lf 1153024869706203172) (lf 1040507) (lf 1040507))) (node (node (lf 12148121765) (lf 95669054717996) (lf 12148121765) (lf 12148121765)) (node (lf 4228341815) (lf 118753900347480) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 720658409925640214) (lf 8523604055) (lf 8523604055)) (node (lf 3277077) (lf 8560136028093227171896) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3457325) (lf 101161378742328) (lf 286731)) (node (lf 2751782949) (lf 98967723868206) (lf 2751782949) (lf 2751782949)) (node (lf 13356277955) (lf 882782497342128140) (lf 13356277955) (lf 13356277955)) (node (lf 141302345375905) (lf 7231916392896497319958) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1812062219) (lf 3318163) (lf 140751447769168) (lf 1812062219)) (node (lf 1433647) (lf 138550679928886) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 5682272792713718054926) (lf 1663115) (lf 1663115)) (node (lf 1958125) (lf 1153011674895384602) (lf 1958125) (lf 1958125))) (node (node (lf 83418980840614172431630340) (lf 1144008871808172039) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286613) (lf 126458870415456) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916691) (lf 1044913185855602702) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 1153022670414479392) (lf 2056371) (lf 2056371))) (node (node (lf 6375858209) (lf 983047) (lf 6375858209) (lf 6375858209)) (node (lf 101717040857256) (lf 9298194964217533874272) (lf 101717040857256) (lf 101717040857256)) (node (lf 123709622509769) (lf 936853181466918932) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153060609606910140) (lf 1153025969352065062) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1597587) (lf 3309881) (lf 1153035866433257532) (lf 1597587)) (node (lf 15637749925) (lf 918829989012013102) (lf 15637749925) (lf 15637749925)) (node (lf 14295802051) (lf 6789122472035066576908) (lf 14295802051) (lf 14295802051)) (node (lf 16443285669) (lf 7010609507207108591638) (lf 16443285669) (lf 16443285669))) (node (node (lf 112709673787531) (lf 3285391) (lf 112709673787531) (lf 112709673787531)) (node (lf 96218744414351) (lf 1144014369366933558) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 7010456380421731205134) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389500973) (lf 8560145018799807512602) (lf 8389500973) (lf 8389500973))) (node (node (lf 1253401) (lf 954862082686615559) (lf 1253401) (lf 1253401)) (node (lf 1098981675520925860) (lf 8265096220299510841420) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 102762974726246480931749908) (lf 792718200033984532) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 7674737335355692335136) (lf 2023543) (lf 2023543))) (node (node (lf 15100813465) (lf 1144026464464650316) (lf 15100813465) (lf 15100813465)) (node (lf 103916399583387) (lf 87967574753312) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584816600607743361050) (lf 6308986900) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304359002337) (lf 1153022671488221232) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1237127) (lf 3227975) (lf 1044939574134669374) (lf 1237127)) (node (lf 12550758563) (lf 139650057355316) (lf 12550758563) (lf 12550758563)) (node (lf 8486466154191170060422) (lf 8560081960708442816524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 1153029266813255702) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731791) (lf 3473785) (lf 2214731791) (lf 2214731791)) (node (lf 91882494582086001678942224) (lf 1135009369001164858) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13624729743) (lf 1153009475066789902) (lf 13624729743) (lf 13624729743)) (node (lf 1958119) (lf 7231862355198526914592) (lf 1958119) (lf 1958119))) (node (node (lf 14564139161) (lf 12483338298) (lf 14564139161) (lf 14564139161)) (node (lf 105015777091751) (lf 1144026463994773580) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 140748226035732) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577650871) (lf 1044923081460269088) (lf 16577650871) (lf 16577650871))) (node (node (lf 10773132748219717271556) (lf 1144031962157006934) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1423205656064065580) (lf 140754334187576) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 68725718556749) (lf 8559982887014198624278) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293449) (lf 936845485825196080) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384583) (lf 3473751) (lf 8560226107782356140102) (lf 1384583)) (node (lf 103915460059277) (lf 9371927873127721943092) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399365) (lf 1153040261258608652) (lf 14027399365) (lf 14027399365)) (node (lf 15638257865) (lf 1044917583902113814) (lf 15638257865) (lf 15638257865))) (node (node (lf 11879587985) (lf 3506559) (lf 11879587985) (lf 11879587985)) (node (lf 3959840787) (lf 14228062292) (lf 3959840787) (lf 3959840787)) (node (lf 14027432137) (lf 1153024868229808142) (lf 14027432137) (lf 14027432137)) (node (lf 958515) (lf 7231916398394055458848) (lf 958515) (lf 958515))) (node (node (lf 12684894349) (lf 14630469637) (lf 12684894349) (lf 12684894349)) (node (lf 9076653869361651826838) (lf 1135023662652391508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270018969750) (lf 96763331870740) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2089211) (lf 7969930278730879074340) (lf 2089211) (lf 2089211))) (node (node (lf 88858040197222780681601030) (lf 112161729380396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8523341883) (lf 17181925468) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051105) (lf 6493992586751244533782) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211543) (lf 8560145035292481929272) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 140749837156408) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 819750797746552878) (lf 3288670245) (lf 3288670245)) (node (lf 14161600707) (lf 1044912086343385100) (lf 14161600707) (lf 14161600707)) (node (lf 140752589553824) (lf 792716003963699222) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 13624254603) (lf 3473761) (lf 140751984623704) (lf 13624254603)) (node (lf 26941189316623) (lf 954863184077553718) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921869) (lf 6789077437138304417806) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056431) (lf 7969786158045244817434) (lf 2056431) (lf 2056431))) (node (node (lf 3691192343) (lf 11678048302) (lf 3691192343) (lf 3691192343)) (node (lf 93091568025198314593337364) (lf 139653010145376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569923) (lf 1153049057485979662) (lf 14698569923) (lf 14698569923)) (node (lf 8389599349) (lf 846764697050382368) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228079631) (lf 16912449543) (lf 4228079631) (lf 4228079631)) (node (lf 101716906541208) (lf 1044912086344032268) (lf 101716906541208) (lf 101716906541208)) (node (lf 1008925627905638600) (lf 936857579513495572) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 14093884496544902529086) (lf 8560226090190170095654) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 106501) (lf 3440955) (lf 1153040264479834172) (lf 106501)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 14295867589) (lf 8560009903114404757516) (lf 14295867589) (lf 14295867589)) (node (lf 134155989450916) (lf 7969840199041750106134) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 13758505101) (lf 3457393) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651750) (lf 119859250413626) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 693632414249074702) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941677) (lf 8560226083593100328986) (lf 1941677) (lf 1941677))) (node (node (lf 5972893719) (lf 98964099989511) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930791) (lf 8265123241897275113548) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098997070630109380) (lf 140747823333396) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147447) (lf 7969930276531855818784) (lf 8121147447) (lf 8121147447))) (node (node (lf 2617548835) (lf 1008922871206674439) (lf 2617548835) (lf 2617548835)) (node (lf 9224227824150620029082) (lf 140754334040102) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 137453651968154) (lf 17180639252) (lf 137453651968154) (lf 137453651968154)) (node (lf 141304291885280) (lf 7969849220534656024624) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 139271) (lf 3178833) (lf 1153049060707205182) (lf 139271)) (node (lf 26941055131661) (lf 918833287546896436) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286983) (lf 1153022669072302092) (lf 5973286983) (lf 5973286983)) (node (lf 1071984270166769830) (lf 8560181045397803286550) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 3288473613) (lf 3375485) (lf 3288473613) (lf 3288473613)) (node (lf 797232803100295312) (lf 119860458373196) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071971074081079438) (lf 6789194530728616263694) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958063) (lf 8560027928508030550048) (lf 1958063) (lf 1958063))) (node (node (lf 6107127819) (lf 963872583764852794) (lf 6107127819) (lf 6107127819)) (node (lf 135802102669479) (lf 963886876543598676) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 1044925280483049492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66527500640313) (lf 1153012775078117412) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99517145063587) (lf 1144037459715145824) (lf 99517145063587) (lf 99517145063587)) (node (lf 12685107373) (lf 140754334236734) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701915) (lf 6493974572352735019030) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 972874282844225584) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384581) (lf 3227993) (lf 108857960136774) (lf 1384581)) (node (lf 130304812916909) (lf 1135006070466281524) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638077641) (lf 140746884366348) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 1153049058022850582) (lf 893027) (lf 893027))) (node (node (lf 1204243) (lf 117656670355463) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 123159664394326) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 8560172033800502018062) (lf 123709085556937) (lf 123709085556937)) (node (lf 811091) (lf 792721501521838112) (lf 811091) (lf 811091))) (node (node (lf 103364831690892) (lf 15033171973) (lf 103364831690892) (lf 103364831690892)) (node (lf 66524279136309) (lf 9371927891819419615318) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 936849882931986452) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329235005) (lf 140748494979108) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 100617059377319) (lf 123156845821996) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341871) (lf 639588114242846732) (lf 8523341871) (lf 8523341871)) (node (lf 53332555800657) (lf 8560027923010472411158) (lf 53332555800657) (lf 53332555800657)) (node (lf 3490079) (lf 882806688343162936) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 7969930289725995352120) (lf 155653)) (node (lf 127005875364007) (lf 139649520484396) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015844192430) (lf 639588119074684940) (lf 105015844192430) (lf 105015844192430)) (node (lf 12986944728738600517664) (lf 7674593214670058078230) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1384601) (lf 3391835) (lf 972891875030270032) (lf 1384601)) (node (lf 130304812884109) (lf 116560447045686) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107521035) (lf 792711602964168718) (lf 6107521035) (lf 6107521035)) (node (lf 1007727) (lf 720660608948895770) (lf 1007727) (lf 1007727))) (node (node (lf 12013723795) (lf 11543085063) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 139652339056726) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 936826794127523854) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 7231952427191074488352) (lf 2056437) (lf 2056437))) (node (node (lf 4228128795) (lf 15436128358) (lf 4228128795) (lf 4228128795)) (node (lf 11511025036863824265240) (lf 1144031961552978006) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103971162662587912732344344) (lf 140749836845076) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020088513050138345532) (lf 7010591501604692099110) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1204359) (lf 3522869) (lf 882808887366418492) (lf 1204359)) (node (lf 7046897705) (lf 119858445107246) (lf 7046897705) (lf 7046897705)) (node (lf 11953832472922519257092) (lf 7674521151578461880332) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811043) (lf 7305739397988488773654) (lf 811043) (lf 811043))) (node (node (lf 13624369291) (lf 3424615) (lf 140753058463838) (lf 13624369291)) (node (lf 105015240155307) (lf 981884782378696758) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344827939109294114947140) (lf 675618015605342222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1663147) (lf 7674674281662374150170) (lf 1663147) (lf 1663147))) (node (node (lf 118209782161559) (lf 837768495663366196) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447589) (lf 983152) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369429) (lf 846759197344448532) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852433461) (lf 855771896439357472) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375858199) (lf 17046757502) (lf 6375858199) (lf 6375858199)) (node (lf 94905178124558541550600218) (lf 1130506870629826582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 114355383959572) (lf 1794139) (lf 1794139)) (node (lf 141304358953151) (lf 1153049059096592422) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1351813) (lf 3309885) (lf 936853182406590526) (lf 1351813)) (node (lf 11745468587) (lf 117659824472116) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504451858438) (lf 1153011673955860492) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108203214782563847118798886) (lf 7674701301061115166742) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 96216999387275) (lf 3473779) (lf 96216999387275) (lf 96216999387275)) (node (lf 1450033) (lf 138550948364346) (lf 1450033) (lf 1450033)) (node (lf 1062962225558880396) (lf 7010483402019495477262) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211047) (lf 1044919782925385754) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972959257) (lf 12214919222) (lf 5972959257) (lf 5972959257)) (node (lf 34638307581975) (lf 9371927886321861476428) (lf 34638307581975) (lf 34638307581975)) (node (lf 134154915848388) (lf 846764694902669332) (lf 134154915848388) (lf 134154915848388)) (node (lf 7986798647) (lf 972865486616985632) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476983971) (lf 1135023662652096519) (lf 11476983971) (lf 11476983971)) (node (lf 33539064504365) (lf 1130517868027969592) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057755) (lf 6789095455934860443670) (lf 68725987057755) (lf 68725987057755)) (node (lf 3416479) (lf 882802290296651824) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335889) (lf 3375445) (lf 1153035866970128452) (lf 335889)) (node (lf 90673421238059478307651620) (lf 954862085102796852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973352521) (lf 1153029266142167052) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243913) (lf 8560226081394077073430) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9731956877) (lf 3506557) (lf 9731956877) (lf 9731956877)) (node (lf 97318323159184) (lf 138552156323916) (lf 97318323159184) (lf 97318323159184)) (node (lf 62127843418185) (lf 792711606051405838) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 7305658338692754096160) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12550627467) (lf 13691314252) (lf 12550627467) (lf 12550627467)) (node (lf 105015642742935) (lf 9298140914424935563348) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 140748628738068) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543862660726840) (lf 7674674287159932289060) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 99517413531813) (lf 138547391594616) (lf 99517413531813) (lf 99517413531813)) (node (lf 1135011022429913260) (lf 140754334384208) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364451415) (lf 7305631311597431685142) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 140749300285488) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286727) (lf 3162407) (lf 972878680756518968) (lf 286727)) (node (lf 8486322024707362447494) (lf 9298077842039919706156) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 139650796011694) (lf 720652908340871180) (lf 139650796011694) (lf 139650796011694)) (node (lf 141302345441489) (lf 6789194535126662774806) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1138699) (lf 3539291) (lf 1044949469739319376) (lf 1138699)) (node (lf 8707709976289488486540) (lf 126456051843126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 78071633969166) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 6493992588950267789338) (lf 811051) (lf 811051))) (node (node (lf 945853788618670227) (lf 1035922479140667399) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 31339638579221) (lf 14630715482) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430150867) (lf 972855591146553358) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 828750298540867616) (lf 2023635) (lf 2023635))) (node (node (lf 6375612439) (lf 917511) (lf 6375612439) (lf 6375612439)) (node (lf 101717107974313) (lf 1144034160576168026) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509781) (lf 103360267517972) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153060609606975724) (lf 8560136018197622521894) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1335435) (lf 3506487) (lf 936852082760745020) (lf 1335435)) (node (lf 15637749927) (lf 11677925422) (lf 15637749927) (lf 15637749927)) (node (lf 13490495683) (lf 6493947545257412608012) (lf 13490495683) (lf 13490495683)) (node (lf 16443580581) (lf 828744801116946454) (lf 16443580581) (lf 16443580581))) (node (node (lf 9887797105876965343236) (lf 3359083) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155279) (lf 1035927977907241014) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114897932) (lf 5903651735997144842254) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194637) (lf 1153022670011826202) (lf 7584194637) (lf 7584194637))) (node (node (lf 7896026202252887867526) (lf 12080701492) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098981675520925874) (lf 17046683768) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51132995510293) (lf 1044917583901540372) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007253) (lf 882793494203629600) (lf 2007253) (lf 2007253))) (node (node (lf 1318945) (lf 112157702848519) (lf 1318945) (lf 1318945)) (node (lf 105016045559979) (lf 137998776385558) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961290) (lf 118753564753940) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153061709118619838) (lf 7969822198936891752496) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 319495) (lf 3260741) (lf 972881979425620030) (lf 319495)) (node (lf 11745452195) (lf 12080513076) (lf 11745452195) (lf 11745452195)) (node (lf 15503777987) (lf 7969786150348663422988) (lf 15503777987) (lf 15503777987)) (node (lf 135805324288199) (lf 8560145016600784257046) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 783705509597364358) (lf 3408249) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695672361) (lf 8265123232001670463546) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040730823) (lf 720654011879129102) (lf 16040730823) (lf 16040730823)) (node (lf 7449927727) (lf 6493992592248802672672) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877015) (lf 100064618741814) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730988573316399126) (lf 9371954907919625748556) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775721031) (lf 972865486348091412) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783927) (lf 87967239208992) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351717) (lf 1008923970718318599) (lf 1351717) (lf 1351717)) (node (lf 1423171021246464044) (lf 101161714303032) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332555767885) (lf 7674539171474529533974) (lf 53332555767885) (lf 53332555767885)) (node (lf 3211529) (lf 891809489551409200) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869320014184452) (lf 3359063) (lf 7969930297422576746566) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 9371909858729212428340) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399367) (lf 8560226075896518934540) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642281) (lf 8560262110191096102934) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10805715085) (lf 3408255) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 123159530176596) (lf 3557187619) (lf 3557187619)) (node (lf 12396644407632368042000) (lf 828740403070435342) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974965) (lf 6789194540624220913696) (lf 974965) (lf 974965))) (node (node (lf 10805797005) (lf 14362001413) (lf 10805797005) (lf 10805797005)) (node (lf 9076653869361651925158) (lf 116556286525524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 972895731106496662) (lf 936845484885409812) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1007707) (lf 8560145024297365651492) (lf 1007707) (lf 1007707))) (node (node (lf 6641602578041397330052) (lf 98967589650476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705591) (lf 140751984681048) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 720658410059857942) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 1153024871048380472) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548875) (lf 3522861) (lf 1044936275599786040) (lf 548875)) (node (lf 3288670247) (lf 100067235512366) (lf 3288670247) (lf 3288670247)) (node (lf 13624713411) (lf 936825693675880460) (lf 13624713411) (lf 13624713411)) (node (lf 140752589619408) (lf 7305703369191469744150) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 9597722763) (lf 3375457) (lf 1153049061915164752) (lf 9597722763)) (node (lf 26941189349415) (lf 139650191573046) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698504387) (lf 5903633721598635327502) (lf 14698504387) (lf 14698504387)) (node (lf 2056429) (lf 8560036932408750424090) (lf 2056429) (lf 2056429))) (node (node (lf 10182981059645083369476) (lf 819750798618968110) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339638464533) (lf 15033303136) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 140747018567694) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 7231970441589584003104) (lf 1728691) (lf 1728691))) (node (node (lf 1812127759) (lf 1106040) (lf 1812127759) (lf 1812127759)) (node (lf 101717040857240) (lf 1144037459111116896) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622509721) (lf 1044939574134423572) (lf 123709622509721) (lf 123709622509721)) (node (lf 1139548161054703804) (lf 882796792738512934) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597603) (lf 3326265) (lf 972880879779774524) (lf 1597603)) (node (lf 12416589993) (lf 963865985285799982) (lf 12416589993) (lf 12416589993)) (node (lf 117111747322053) (lf 7674566187574735667212) (lf 117111747322053) (lf 117111747322053)) (node (lf 134156258181316) (lf 7231970436092025864214) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 11610988683) (lf 3375473) (lf 11610988683) (lf 11610988683)) (node (lf 105015105904783) (lf 112162668904506) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306155323589) (lf 7231817309306648477710) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 1153029267081691162) (lf 7315497005) (lf 7315497005))) (node (node (lf 1677910037) (lf 954862086109429812) (lf 1677910037) (lf 1677910037)) (node (lf 1499191) (lf 954875278705459276) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 936833390257324052) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523817079) (lf 891800693324169248) (lf 8523817079) (lf 8523817079))) (node (node (lf 15100813457) (lf 963886877416013908) (lf 15100813457) (lf 15100813457)) (node (lf 105015911276699) (lf 1130531060557086752) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 127550328897556) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304291885280) (lf 7010609521500759752752) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1368199) (lf 3260743) (lf 140750239793214) (lf 1368199)) (node (lf 12550758539) (lf 8043699249423435006004) (lf 12550758539) (lf 12550758539)) (node (lf 1646665) (lf 1153018271025725452) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 7674737329858134196246) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473615) (lf 3506553) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914660876304) (lf 1144016568390123578) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16040648847) (lf 8560027918612425900046) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 7305649331493499338784) (lf 16040911023) (lf 16040911023))) (node (node (lf 972878685320454294) (lf 12482723847) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 105015777091735) (lf 1135019264605880396) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 792723697592205332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440295481) (lf 140748226543648) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10773132750418740527108) (lf 119855693889626) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 103916399665325) (lf 972880880249536572) (lf 103916399665325) (lf 103916399665325)) (node (lf 12839366271999406669900) (lf 1153006177068728342) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3326217) (lf 8560226095687728234544) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646727) (lf 3490135) (lf 1153035867104346182) (lf 1646727)) (node (lf 103915728511141) (lf 1008905280094470196) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270277) (lf 1044912086343974924) (lf 14564270277) (lf 14564270277)) (node (lf 15638257833) (lf 140747555438614) (lf 15638257833) (lf 15638257833))) (node (node (lf 14027071633) (lf 3539327) (lf 14027071633) (lf 14027071633)) (node (lf 12282405043) (lf 138552693194836) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 855762000834707470) (lf 15101206733) (lf 15101206733)) (node (lf 974947) (lf 7305703374689027883040) (lf 974947) (lf 974947))) (node (node (lf 103364831690892) (lf 14630821978) (lf 103364831690892) (lf 103364831690892)) (node (lf 9076653868811560468630) (lf 981902374027870294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 1044931877552914452) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056411) (lf 8560226089090658467876) (lf 2056411) (lf 2056411))) (node (node (lf 88859811084653856798556166) (lf 116559775957036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228309039) (lf 17180680286) (lf 4228309039) (lf 4228309039)) (node (lf 53332690018385) (lf 6936714444521079078934) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 1153025970560024632) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1153049060304551992) (lf 1138821)) (node (lf 3825541157) (lf 102266258800686) (lf 3825541157) (lf 3825541157)) (node (lf 14161633475) (lf 140746883760140) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214162190496) (lf 792716004097916950) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 10403045515) (lf 3490145) (lf 140751984640088) (lf 10403045515)) (node (lf 34637904994319) (lf 9298113876334496874550) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132727140421) (lf 6936651389728249266190) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958091) (lf 792718202986954778) (lf 1958091) (lf 1958091))) (node (node (lf 3691175955) (lf 954858787440328750) (lf 3691175955) (lf 3691175955)) (node (lf 93091568007182266614972436) (lf 15435956326) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569875) (lf 693636807732150292) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 846764697184600096) (lf 8121131093) (lf 8121131093))) (node (node (lf 6375563279) (lf 16912539772) (lf 6375563279) (lf 6375563279)) (node (lf 1531963) (lf 140754333827084) (lf 1531963) (lf 1531963)) (node (lf 1008925627905638552) (lf 972886377069330452) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 14093884496544902398014) (lf 1153035864956862502) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 172037) (lf 3473723) (lf 103360401997884) (lf 172037)) (node (lf 3154485291) (lf 819754095744565300) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 1153009474932572172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134156257886372) (lf 846759199492243478) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 13758734477) (lf 3482023) (lf 13758734477) (lf 13758734477)) (node (lf 8781442908838841073806) (lf 123157785346106) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062963875027697860) (lf 1153006176531857422) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980484301) (lf 1153035864151556122) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797333) (lf 1135006071204577332) (lf 2214797333) (lf 2214797333)) (node (lf 34638441930775) (lf 8486484170782192386124) (lf 34638441930775) (lf 34638441930775)) (node (lf 118761551708356) (lf 738678302235164692) (lf 118761551708356) (lf 118761551708356)) (node (lf 8523800679) (lf 936836689597956128) (lf 8523800679) (lf 8523800679))) (node (node (lf 2886000675) (lf 1035944471454072916) (lf 2886000675) (lf 2886000675)) (node (lf 9224227824150619963546) (lf 96763667791920) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126020317460381850) (lf 140753058463764) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249059040) (lf 855780692532379696) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 204807) (lf 3211601) (lf 8560181070686570725444) (lf 204807)) (node (lf 33538393350181) (lf 9298077846437966217268) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028807) (lf 7674692288364302270476) (lf 7047028807) (lf 7047028807)) (node (lf 1108013067185733798) (lf 1153030366324899862) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 5435957261) (lf 3391869) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409704) (lf 123158993305676) (lf 97318457409704) (lf 97318457409704)) (node (lf 130855844003982) (lf 7010555459613533536270) (lf 130855844003982) (lf 130855844003982)) (node (lf 62129856913457) (lf 1153011675298037792) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6107389979) (lf 102262634921991) (lf 6107389979) (lf 6107389979)) (node (lf 135802102669463) (lf 9298122900026426048596) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 140748494503956) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466164312) (lf 6789194542823244169252) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11342749859) (lf 126451891093511) (lf 11342749859) (lf 11342749859)) (node (lf 16980091067) (lf 140754334285892) (lf 16980091067) (lf 16980091067)) (node (lf 6510338139) (lf 6789122477532624715798) (lf 6510338139) (lf 6510338139)) (node (lf 3260685) (lf 1153040263674527792) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646725) (lf 3277145) (lf 1044943972181196870) (lf 1646725)) (node (lf 130304007577741) (lf 1144013269855240244) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638143177) (lf 1153049057351761932) (lf 15638143177) (lf 15638143177)) (node (lf 1007725) (lf 6493974574551758274586) (lf 1007725) (lf 1007725))) (node (node (lf 1543675923) (lf 8926461959) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 126458199326806) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556881) (lf 1153029266276384782) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 792721501656055840) (lf 811059) (lf 811059))) (node (node (lf 12617728140) (lf 15033475168) (lf 12617728140) (lf 12617728140)) (node (lf 66524279136297) (lf 9298167937122211463254) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 972878680487821332) (lf 66526963769431) (lf 66526963769431)) (node (lf 68726792364093) (lf 1153049058962374692) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 127005875314855) (lf 126455380754476) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911309487) (lf 5534662810227242549260) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332555800609) (lf 6494001593950499291158) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211553) (lf 8560172056890246201400) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 936849883871707192) (lf 548869)) (node (lf 6715398561535624495238) (lf 8043699245025388494892) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1144019321196298414) (lf 639588119208902668) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 12986944728738600452128) (lf 747680007824130070) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1646745) (lf 3440987) (lf 8560262142076933308496) (lf 1646745)) (node (lf 6936768500368374268044) (lf 117659958689846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679563) (lf 882783596853755918) (lf 1679563) (lf 1679563)) (node (lf 909387) (lf 720660609083113498) (lf 909387) (lf 909387))) (node (node (lf 14161207443) (lf 11543830572) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 123159932829786) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 8560226076996030562318) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 7305739403486046912544) (lf 2007251) (lf 2007251))) (node (node (lf 6375612443) (lf 15435874311) (lf 6375612443) (lf 6375612443)) (node (lf 94300641405253634983526424) (lf 8486511200076538052698) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048106303450790821912) (lf 882808885621522452) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 114852565098911132447113276) (lf 7674674288259443916838) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335431) (lf 3359031) (lf 1153029269363392572) (lf 1335431)) (node (lf 11342766245) (lf 123156980039726) (lf 11342766245) (lf 11342766245)) (node (lf 11953868501719538221060) (lf 675616916227932172) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906709701) (lf 7674674279463350894614) (lf 15906709701) (lf 15906709701))) (node (node (lf 7453250302387237781643) (lf 3457383) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 9298140897932261146678) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344237589254090412032012) (lf 675618015739559950) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1126030764565676202) (lf 828747000005984282) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 118209782145171) (lf 12080021509) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025317) (lf 16912449648) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133264076869) (lf 936831191234035732) (lf 51133264076869) (lf 51133264076869)) (node (lf 2072821) (lf 8560145022098342395936) (lf 2072821) (lf 2072821))) (node (node (lf 6375858191) (lf 963882479369502796) (lf 6375858191) (lf 6375858191)) (node (lf 94905178115550791936065562) (lf 1130517865746268182) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52233044189259) (lf 114355518177300) (lf 52233044189259) (lf 52233044189259)) (node (lf 141304358887615) (lf 6936804530807277813808) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1613957) (lf 3350935) (lf 8560226103384309628990) (lf 1613957)) (node (lf 11611234467) (lf 119858847760436) (lf 11611234467) (lf 11611234467)) (node (lf 14430052551) (lf 8560036924712169029644) (lf 14430052551) (lf 14430052551)) (node (lf 108203214782563297027211302) (lf 7969849206241004863510) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9731956875) (lf 3539315) (lf 9731956875) (lf 9731956875)) (node (lf 62125695688749) (lf 139650460008506) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062963875027648652) (lf 7231844330904412749838) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523751535) (lf 140747823890458) (lf 8523751535) (lf 8523751535))) (node (node (lf 5973155865) (lf 954863185486839862) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 8486511192379956658252) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 882793492458504212) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 972865486751203360) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013854883) (lf 1144030862511161428) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860085) (lf 972878681226281016) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294605) (lf 6936669408524805292054) (lf 51133398294605) (lf 51133398294605)) (node (lf 3514795) (lf 8560172052492199690288) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598033) (lf 3391829) (lf 140750642446404) (lf 598033)) (node (lf 90673421238059478307651596) (lf 9371900851529957670964) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 8560181039900245147660) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243881) (lf 1153035863883120662) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10805715087) (lf 3539325) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 139651667968076) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 8560081961807954444302) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 7674593220167616217120) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14698111115) (lf 14227767301) (lf 14698111115) (lf 14698111115)) (node (lf 135802505322647) (lf 8486511196778003169364) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 828759092217905172) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496542763149099064) (lf 8560118002699601379364) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11611218085) (lf 138546787581959) (lf 11611218085) (lf 11611218085)) (node (lf 1564735) (lf 118753900331096) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 7674566193072293806102) (lf 6376087639) (lf 6376087639)) (node (lf 3195157) (lf 1153049059767681072) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548871) (lf 3309863) (lf 972878680890736696) (lf 548871)) (node (lf 8486322024707295297670) (lf 1035922480349102124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1597507) (lf 792710503452540940) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 6936768487716607623190) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1006739467) (lf 3244381) (lf 140751447752784) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 12214730806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663171) (lf 1044913185855012878) (lf 1663171) (lf 1663171)) (node (lf 614443) (lf 738675007592628250) (lf 614443) (lf 614443))) (node (node (lf 10182836929063844724740) (lf 94565516541959) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 29140480991253) (lf 138553095848026) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698586323) (lf 1153040261392826382) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 828750298675085344) (lf 2023603) (lf 2023603))) (node (node (lf 4228128783) (lf 1106032) (lf 4228128783) (lf 4228128783)) (node (lf 101717107974297) (lf 1135026961187274842) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441764553) (lf 1044938474622779412) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445872513900345131196) (lf 1153024869840420902) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597579) (lf 3178809) (lf 936852082894962748) (lf 1597579)) (node (lf 11879653541) (lf 138550143057966) (lf 11879653541) (lf 11879653541)) (node (lf 117111747289283) (lf 693631314737446924) (lf 117111747289283) (lf 117111747289283)) (node (lf 15637979301) (lf 8560117995003019984918) (lf 15637979301) (lf 15637979301))) (node (node (lf 9887797121270329483268) (lf 3391851) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131404458762415) (lf 1135007169977909302) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082885) (lf 6493947546356924235790) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194605) (lf 1153024869035114522) (lf 7584194605) (lf 7584194605))) (node (node (lf 963870386017198214) (lf 918833289090400308) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1098979476296319140) (lf 139654889193596) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 102762974726248130400632900) (lf 140747554865172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007221) (lf 8560172043696106668064) (lf 2007221) (lf 2007221))) (node (node (lf 6509830161) (lf 112159112495180) (lf 6509830161) (lf 6509830161)) (node (lf 105016045559963) (lf 140754333909014) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961242) (lf 1044953867785797652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153061709118554302) (lf 828759094768107568) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 581639) (lf 3342661) (lf 1153040264614051902) (lf 581639)) (node (lf 12550791339) (lf 12080578612) (lf 12550791339) (lf 12550791339)) (node (lf 127008023044291) (lf 792710506405560332) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288167) (lf 1153025968278323222) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 981886980865081402) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027382927) (lf 720654012013346830) (lf 14027382927) (lf 14027382927)) (node (lf 8523735087) (lf 6789140497428692369440) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416458905) (lf 100063611633671) (lf 12416458905) (lf 12416458905)) (node (lf 105015777091763) (lf 9298194953222417596492) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775720983) (lf 87967238717460) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 1044923081460252704) (lf 16577781975) (lf 16577781975))) (node (node (lf 88253503491431971867082756) (lf 117656670634070) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1423205656064114740) (lf 1130531062167699512) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 68725987057749) (lf 693636812161368086) (lf 68725987057749) (lf 68725987057749)) (node (lf 3227913) (lf 1153030368069730352) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187975) (lf 3408215) (lf 936857580318883910) (lf 1187975)) (node (lf 103915460059301) (lf 8265123228703135580212) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564270279) (lf 1153035863212032012) (lf 14564270279) (lf 14564270279)) (node (lf 13282160193960348811304) (lf 1153040261929697302) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11879456909) (lf 3441023) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 126458065109076) (lf 3959873587) (lf 3959873587)) (node (lf 12396716465226405969936) (lf 1153022669206519822) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958563) (lf 6936768493214165762080) (lf 958563) (lf 958563))) (node (node (lf 12684894363) (lf 14362386518) (lf 12684894363) (lf 12684894363)) (node (lf 9076653869361651925142) (lf 1135023662652325972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270019068054) (lf 972874282441244692) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1007675) (lf 1153025969217847332) (lf 1007675) (lf 1007675))) (node (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (node (lf 4228341807) (lf 140754334449752) (lf 4228341807) (lf 4228341807)) (node (lf 53332690051161) (lf 8560009908611962896406) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326229) (lf 7969849224932702535736) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3359023) (lf 140749837140024) (lf 286739)) (node (lf 3825541159) (lf 7527091332868290822190) (lf 3825541159) (lf 3825541159)) (node (lf 14161584323) (lf 972854491231715340) (lf 14161584323) (lf 14161584323)) (node (lf 123709555343520) (lf 7674638250666331865110) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 10403029131) (lf 3408225) (lf 118753564786776) (lf 10403029131)) (node (lf 26941189349391) (lf 918834387595395126) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698504331) (lf 6124994650483552600078) (lf 14698504331) (lf 14698504331)) (node (lf 1941707) (lf 6789194537325686030362) (lf 1941707) (lf 1941707))) (node (node (lf 10182981059645284720644) (lf 837765197128482862) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538661720085) (lf 15033368672) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 1044913185855619086) (lf 14430134467) (lf 14430134467)) (node (lf 1126035163149123762) (lf 7674692299359418548256) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 4228079639) (lf 16912449541) (lf 4228079639) (lf 4228079639)) (node (lf 833265998702641304) (lf 9372081019704308629600) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622493385) (lf 140750239547412) (lf 123709622493385) (lf 123709622493385)) (node (lf 2089087) (lf 8560181054193896308774) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 972880879913992252) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 981880383795314734) (lf 15637815465) (lf 15637815465)) (node (lf 13758963909) (lf 7969714092754625363980) (lf 13758963909) (lf 13758963909)) (node (lf 134156258181284) (lf 7305757412386998288406) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 13758472331) (lf 3408241) (lf 13758472331) (lf 13758472331)) (node (lf 105015105872015) (lf 116560715481146) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 7674539167076483022862) (lf 114912724033677) (lf 114912724033677)) (node (lf 2072813) (lf 1153030366593335322) (lf 2072813) (lf 2072813))) (node (node (lf 2214797335) (lf 981883683873701940) (lf 2214797335) (lf 2214797335)) (node (lf 31339772796967) (lf 954875279242330188) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530437) (lf 84668703784980) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147495) (lf 8560181050895361425440) (lf 8121147495) (lf 8121147495))) (node (node (lf 123156108083344) (lf 963886877550231636) (lf 123156108083344) (lf 123156108083344)) (node (lf 105015911211163) (lf 140754333990944) (lf 105015911211163) (lf 105015911211163)) (node (lf 137453652033738) (lf 17180622868) (lf 137453652033738) (lf 137453652033738)) (node (lf 17249059068) (lf 846773493143404592) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1630343) (lf 3342663) (lf 1044939574134685758) (lf 1630343)) (node (lf 6862972516324592599178) (lf 8265060178308352278580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4899528773) (lf 7969822179145682452492) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365787996358) (lf 891795195766030358) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 5435957263) (lf 3187075) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526761) (lf 116561923440716) (lf 97318524526761) (lf 97318524526761)) (node (lf 130855844004038) (lf 1153011674090078222) (lf 130855844004038) (lf 130855844004038)) (node (lf 2089199) (lf 7674584212968361459744) (lf 2089199) (lf 2089199))) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (node (lf 135802505339063) (lf 8486466160781729382484) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 882795691481792532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077753) (lf 1153049058693939232) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10773132750418941878276) (lf 1144034161180262490) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12685107381) (lf 140754334220348) (lf 12685107381) (lf 12685107381)) (node (lf 12839492374438441812044) (lf 6051252714582900473878) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 3178765) (lf 1153035865627951152) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187973) (lf 3178841) (lf 8560262136579375169606) (lf 1187973)) (node (lf 97318390243469) (lf 1035926877858742324) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 140746884349964) (lf 15638012101) (lf 15638012101)) (node (lf 128108541313192) (lf 1044917583902130198) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14027202705) (lf 100064484048903) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 139652204838996) (lf 12550840499) (lf 12550840499)) (node (lf 15101206729) (lf 1153025967741452302) (lf 15101206729) (lf 15101206729)) (node (lf 974931) (lf 7674638256163890004000) (lf 974931) (lf 974931))) (node (node (lf 10738679948) (lf 14630469639) (lf 10738679948) (lf 10738679948)) (node (lf 1515577) (lf 981902374564741206) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 140749299908628) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 1153035864822644772) (lf 2056379) (lf 2056379))) (node (node (lf 88859811120685952419553286) (lf 117659287601196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 69823216672815) (lf 17181925470) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 7674584207470803320854) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162395) (lf 7969876246530466807864) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3260721) (lf 1153025970828460092) (lf 1204357)) (node (lf 7046766629) (lf 112161863598126) (lf 7046766629) (lf 7046766629)) (node (lf 945866985711370435) (lf 5903633720499123699724) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1153045214162190496) (lf 8560081966206000955414) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 11476787339) (lf 3514795) (lf 1153049062452035672) (lf 11476787339)) (node (lf 34637770711055) (lf 8486466144289054965814) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 7010438366023221690382) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958059) (lf 792718203121172506) (lf 1958059) (lf 1958059))) (node (node (lf 5838921751) (lf 981880385204600878) (lf 5838921751) (lf 5838921751)) (node (lf 103916265447603) (lf 15436021862) (lf 103916265447603) (lf 103916265447603)) (node (lf 8043744303020015894674) (lf 720658405899026452) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 8560136014899087638560) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375858203) (lf 17046683653) (lf 6375858203) (lf 6375858203)) (node (lf 34638710399003) (lf 140754333843470) (lf 34638710399003) (lf 34638710399003)) (node (lf 977398781112287384) (lf 1044943972181000212) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 14093884496544365527102) (lf 8560262118987189125158) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 303109) (lf 3506491) (lf 140750105575484) (lf 303109)) (node (lf 3020251171) (lf 102266661453876) (lf 3020251171) (lf 3020251171)) (node (lf 1630279) (lf 6125057699778824273932) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 846759199626461206) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 126456320278586) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 936861435992506508) (lf 6493974567954688507918) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980484269) (lf 8560262112390119358490) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410069) (lf 1144013269854748677) (lf 3825410069) (lf 3825410069)) (node (lf 31339772698647) (lf 981896876469731404) (lf 31339772698647) (lf 31339772698647)) (node (lf 134154915848402) (lf 747685501624123412) (lf 134154915848402) (lf 134154915848402)) (node (lf 8523800663) (lf 936836689732173856) (lf 8523800663) (lf 8523800663))) (node (node (lf 11208532131) (lf 116557158940756) (lf 11208532131) (lf 11208532131)) (node (lf 9224218816401005428890) (lf 140754334122032) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020317460381850) (lf 5903651740395191353366) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249042656) (lf 1153025970023153712) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 335879) (lf 3244369) (lf 936856480807256132) (lf 335879)) (node (lf 26941055082509) (lf 9371864822732938641460) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 1153024868095590412) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365720617126) (lf 7969930271034297679894) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (node (lf 797232803100295312) (lf 126457528238156) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130855843971214) (lf 7674638246268285353998) (lf 130855843971214) (lf 130855843971214)) (node (lf 62129722695729) (lf 6494001599448057430048) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10404369013426299748362) (lf 13690830853) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105015642841255) (lf 8265123246295321624660) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748119) (lf 792724797103849492) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164280) (lf 6936768495413189017636) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99517413499043) (lf 139646903238768) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685058221) (lf 140754334302278) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701911) (lf 6936696430122569564182) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 96763332231216) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1253521) (lf 3293529) (lf 140750776680518) (lf 1253521)) (node (lf 103915460010125) (lf 102266795671606) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 675618010907705358) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 6789122479731647971354) (lf 893003) (lf 893003))) (node (node (lf 1812111379) (lf 783720902088310828) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 14362214486) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229187940496) (lf 1153030365788028942) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 679987) (lf 8560081971703559094304) (lf 679987) (lf 679987))) (node (node (lf 12617777292) (lf 15033171975) (lf 12617777292) (lf 12617777292)) (node (lf 66524279136281) (lf 1035945569556414550) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769429) (lf 101161244229652) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020088513050675347548) (lf 6789194543922755797030) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 100617059360931) (lf 11543642156) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551866551) (lf 5903597691702104670220) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332555735073) (lf 6936723451720333836310) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244321) (lf 1153029269094957112) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 8560226100085774745656) (lf 90119)) (node (lf 8486285992611741450374) (lf 8265060173910305767468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139650796044470) (lf 8559928838321111941132) (lf 139650796044470) (lf 139650796044470)) (node (lf 12986944728738332016672) (lf 8560036930209727168534) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1646761) (lf 3473755) (lf 1153040265822011472) (lf 1646761)) (node (lf 8707709976289488486564) (lf 119858981978166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980291) (lf 936826793187508238) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 8560009910810986151962) (lf 909355) (lf 909355))) (node (node (lf 12013756563) (lf 918828887084204039) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 126458467762266) (lf 1482805) (lf 1482805)) (node (lf 5839151171) (lf 1153035863346249742) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 7674674284960909033504) (lf 2007219) (lf 2007219))) (node (node (lf 2214780943) (lf 15436144742) (lf 2214780943) (lf 2214780943)) (node (lf 11511308765289750265880) (lf 9298167939321234718810) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297584074776) (lf 936852081955274772) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304224719037) (lf 8560118003799113007142) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597575) (lf 3408183) (lf 1153030368875036732) (lf 1597575)) (node (lf 11879653543) (lf 126455514972206) (lf 11879653543) (lf 11879653543)) (node (lf 11953868503918762827780) (lf 8559964867118130970636) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15906709669) (lf 7969822184643240591382) (lf 15906709669) (lf 15906709669))) (node (node (lf 1155085) (lf 3260777) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 9298167919530025418806) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947084) (lf 8559964868217642598414) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 828747000140202010) (lf 1941613) (lf 1941613))) (node (node (lf 819738705199775878) (lf 12080685108) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 846777897163571364) (lf 17046683760) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 51133264076821) (lf 972859988789870612) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980549845) (lf 1153025968949411872) (lf 16980549845) (lf 16980549845))) (node (node (lf 10551960982613844475918) (lf 981896877879017548) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 94905178124557991190806554) (lf 972859989528608790) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52233044189211) (lf 1044949469739221012) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153061709118619886) (lf 7010591507102250238000) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 122887) (lf 3547567) (lf 1153035866567475262) (lf 122887)) (node (lf 12550774955) (lf 123157382692916) (lf 12550774955) (lf 12550774955)) (node (lf 127008023060679) (lf 7231916387398939181068) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777095) (lf 855766398747000854) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11745239183) (lf 3252619) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688745) (lf 954865383100809274) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027415751) (lf 7674566188674247294990) (lf 14027415751) (lf 14027415751)) (node (lf 7584210991) (lf 1153049058291286042) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780631) (lf 963870384875814966) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855638) (lf 1008918474234003532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 891800691847462932) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783975) (lf 8560262115688654241824) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013887651) (lf 981902375571374166) (lf 12013887651) (lf 12013887651)) (node (lf 68723570860077) (lf 101161714286648) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605909) (lf 7010456384819777716246) (lf 68725718605909) (lf 68725718605909)) (node (lf 3383707) (lf 1153029268558086192) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 3424597) (lf 140750642462788) (lf 598041)) (node (lf 90673421238057828838834188) (lf 8043744285419708792884) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047159881) (lf 1153030365653811212) (lf 7047159881) (lf 7047159881)) (node (lf 66527500754985) (lf 972859989058846742) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879456911) (lf 3359103) (lf 11879456911) (lf 11879456911)) (node (lf 3691421747) (lf 117661971955796) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418129) (lf 1153018271159943182) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510795824) (lf 8560036935707285307424) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698373275) (lf 14228168788) (lf 14698373275) (lf 14698373275)) (node (lf 135801968320663) (lf 9298167936022699835476) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 846773490995822612) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 7674692301558441803812) (lf 1024123) (lf 1024123))) (node (node (lf 12148088997) (lf 139646433427463) (lf 12148088997) (lf 12148088997)) (node (lf 34638576148527) (lf 118755510943832) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523604059) (lf 7969714098252183502870) (lf 8523604059) (lf 8523604059)) (node (lf 3227925) (lf 7674692312553558081592) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3375405) (lf 1153040264211398712) (lf 155659)) (node (lf 1384489) (lf 1144008871808729132) (lf 1384489) (lf 1384489)) (node (lf 4765294659) (lf 828739301008375820) (lf 4765294659) (lf 4765294659)) (node (lf 141302345441441) (lf 7010555464011580047382) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1812045835) (lf 3342685) (lf 1044949469739335760) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 12214796342) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794251) (lf 140747017977870) (lf 1794251) (lf 1794251)) (node (lf 109412288176133264657432618) (lf 8560027925209495666714) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182981044251920580612) (lf 94566053412871) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33538930286629) (lf 139652607492186) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916739) (lf 78071634558990) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 8560118000500578123808) (lf 2056403) (lf 2056403))) (node (node (lf 6375612431) (lf 1089656) (lf 6375612431) (lf 6375612431)) (node (lf 833265998702641304) (lf 9372081016405773746266) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441764505) (lf 140750105313300) (lf 119311441764505) (lf 119311441764505)) (node (lf 1153060609606975676) (lf 8560145025396877279270) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1335443) (lf 3227961) (lf 8560226102284798001212) (lf 1335443)) (node (lf 12416524453) (lf 139649654702126) (lf 12416524453) (lf 12416524453)) (node (lf 13758931139) (lf 6493974566855176880140) (lf 13758931139) (lf 13758931139)) (node (lf 15906414757) (lf 1153022669743390742) (lf 15906414757) (lf 15906414757))) (node (node (lf 9731940491) (lf 3457387) (lf 9731940491) (lf 9731940491)) (node (lf 131403519221903) (lf 1135007169977974838) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 6789095451536813932558) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 855768597904474138) (lf 8389501005) (lf 8389501005))) (node (node (lf 963870385950048390) (lf 954862085975212084) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1098981675319574692) (lf 8043735291414593568844) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 102762974726248130400632852) (lf 720660604922314772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443416757) (lf 1153029267484344352) (lf 16443416757) (lf 16443416757))) (node (node (lf 1297089471455625232) (lf 1135019265209892940) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916399648923) (lf 792721501991600160) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 140751984590868) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1148555360443678910) (lf 8560118009296671146032) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1171591) (lf 3162439) (lf 104459913625662) (lf 1171591)) (node (lf 11745452171) (lf 138550545711156) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 792710506539778060) (lf 15503909063) (lf 15503909063)) (node (lf 128108608413863) (lf 882787996645490710) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1140973581) (lf 3449251) (lf 1140973581) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 9298140900131284402234) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040730767) (lf 8560009904213916385294) (lf 16040730767) (lf 16040730767)) (node (lf 17114718439) (lf 6936714450018637217824) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563942553) (lf 12482723845) (lf 14563942553) (lf 14563942553)) (node (lf 101717107957911) (lf 1135019264605814860) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 1044923081459761172) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 140748226527264) (lf 16577781943) (lf 16577781943))) (node (node (lf 10773096719422698307588) (lf 1135024762768031830) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1423205656064114732) (lf 140749837197368) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 68725987057741) (lf 693636812295585814) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260681) (lf 936845485690978352) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253511) (lf 3424599) (lf 936857580453101638) (lf 1253511)) (node (lf 95119232770189) (lf 981883682330198068) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012103) (lf 8560262104693537964044) (lf 15638012103) (lf 15638012103)) (node (lf 13282196222757367775272) (lf 82469681070102) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14026940557) (lf 3473791) (lf 14026940557) (lf 14026940557)) (node (lf 3959840803) (lf 14227996756) (lf 3959840803) (lf 3959840803)) (node (lf 12396716473473078722576) (lf 846754801579950094) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 958547) (lf 7010555469509138186272) (lf 958547) (lf 958547))) (node (node (lf 12684845197) (lf 14362402902) (lf 12684845197) (lf 12684845197)) (node (lf 9076626847213796245654) (lf 1144030862041284692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 96763197653012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 1153030367264423972) (lf 2072827) (lf 2072827))) (node (node (lf 56628540203047) (lf 102266124582956) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216705583) (lf 17180680284) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690051153) (lf 1153009475603660822) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162391) (lf 855785090444673080) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548883) (lf 3457327) (lf 1044936275599802424) (lf 548883)) (node (lf 7046766631) (lf 8043600166933097791534) (lf 7046766631) (lf 7046766631)) (node (lf 13624729795) (lf 76972122341388) (lf 13624729795) (lf 13624729795)) (node (lf 140752589619360) (lf 7969786155846221561878) (lf 140752589619360) (lf 140752589619360))) (node (node (lf 11476770955) (lf 3440993) (lf 1044953867785830488) (lf 11476770955)) (node (lf 34637904994343) (lf 9298077847537477845046) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679437) (lf 6493929531958414721038) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 7674638252865355120666) (lf 1941675) (lf 1941675))) (node (node (lf 1237015) (lf 11678031918) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 138553498501216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 140747018584078) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 7969840204539308245024) (lf 2007157) (lf 2007157))) (node (node (lf 6375563287) (lf 16912523388) (lf 6375563287) (lf 6375563287)) (node (lf 101717040758936) (lf 1144052852273938552) (lf 101717040758936) (lf 101717040758936)) (node (lf 123709622493337) (lf 107758448312340) (lf 123709622493337) (lf 123709622493337)) (node (lf 14093884496544902529118) (lf 936839988267057190) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3391803) (lf 8560262131081817030716) (lf 1089541)) (node (lf 15637881001) (lf 1144009971320356910) (lf 15637881001) (lf 15637881001)) (node (lf 14295834821) (lf 720652912501719052) (lf 14295834821) (lf 14295834821)) (node (lf 129757942939812) (lf 7674692293861860409366) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 11611021453) (lf 3441009) (lf 11611021453) (lf 11611021453)) (node (lf 7010555477762724118670) (lf 117660227125306) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 693632414114856974) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941709) (lf 936833391197290522) (lf 1941709) (lf 1941709))) (node (node (lf 3825410071) (lf 98964972896308) (lf 3825410071) (lf 3825410071)) (node (lf 31339772796951) (lf 9298113888429124780108) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771141) (lf 1044919782924828692) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147479) (lf 1153030366995988512) (lf 8121147479) (lf 8121147479))) (node (node (lf 1335331) (lf 981901275925528660) (lf 1335331) (lf 1335331)) (node (lf 9224227824150620029098) (lf 140754334023716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 137453652033690) (lf 127550328913940) (lf 137453652033690) (lf 137453652033690)) (node (lf 141304291885280) (lf 1153024870511509552) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 57349) (lf 3457357) (lf 140750239809598) (lf 57349)) (node (lf 1417261) (lf 8486421107193269551156) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 8560117989505461846028) (lf 5436416071) (lf 5436416071)) (node (lf 1108016365787996326) (lf 891795195900248086) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 2214731789) (lf 3219847) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526737) (lf 117661435084876) (lf 97318524526737) (lf 97318524526737)) (node (lf 114362766901390) (lf 1153012773601722382) (lf 114362766901390) (lf 114362766901390)) (node (lf 17114718383) (lf 7969732118148251156512) (lf 17114718383) (lf 17114718383))) (node (node (lf 6107127827) (lf 954865384510095418) (lf 6107127827) (lf 6107127827)) (node (lf 101717107859607) (lf 963886876006727764) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 936838887815544852) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66528305946681) (lf 747687704271306788) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 95119098552483) (lf 123153356161031) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021045) (lf 140750239850558) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690034775) (lf 6125039690877872898070) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 972874282710007856) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253509) (lf 3211609) (lf 1153040265150922822) (lf 1253509)) (node (lf 103915728511117) (lf 9371981916323250487348) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564335817) (lf 1044912086343991308) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 140747555454998) (lf 909421) (lf 909421))) (node (node (lf 7674638256168252850316) (lf 116557158711303) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148170915) (lf 119861129461846) (lf 12148170915) (lf 12148170915)) (node (lf 15101206673) (lf 882783598464761870) (lf 15101206673) (lf 15101206673)) (node (lf 974899) (lf 7969786161343779700768) (lf 974899) (lf 974899))) (node (node (lf 12617777306) (lf 14630838362) (lf 12617777306) (lf 12617777306)) (node (lf 31339772813337) (lf 9298140915524447191126) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348821) (lf 882806686598234132) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 972867685774458916) (lf 2072701) (lf 2072701))) (node (node (lf 100616656707747) (lf 119858310889516) (lf 100616656707747) (lf 100616656707747)) (node (lf 8523341879) (lf 140754334580840) (lf 8523341879) (lf 8523341879)) (node (lf 53332689952801) (lf 738672808569372694) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359007) (lf 882806688208945208) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 7969876248729490063420) (lf 1335429)) (node (lf 3825606697) (lf 116559910174766) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 6493929530858903093260) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 1153018271696814102) (lf 843875) (lf 843875))) (node (node (lf 13624270987) (lf 3359079) (lf 17180639324) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 963870383869182006) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132727140365) (lf 7674521152677973508110) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056395) (lf 8560081968405024210970) (lf 2056395) (lf 2056395))) (node (node (lf 84023517546404981246148614) (lf 95665565057031) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 138553901154406) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 792716001010696212) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 1153024869437767712) (lf 8389566549) (lf 8389566549))) (node (node (lf 4228046863) (lf 17046741118) (lf 4228046863) (lf 4228046863)) (node (lf 94905178124558541550665770) (lf 138004279394324) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008925627905540248) (lf 140750776483860) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 115457101795695841518534718) (lf 1044926379995136038) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 565253) (lf 3522875) (lf 140750105591868) (lf 565253)) (node (lf 3959791659) (lf 112162266251316) (lf 3959791659) (lf 3959791659)) (node (lf 56630687883331) (lf 7674584201973245181964) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273252903) (lf 8560136009401529499670) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1171471) (lf 3391859) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 12483166266) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 6789122473134578204686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 84668704325658) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893717) (lf 837769595174993974) (lf 5972893717) (lf 5972893717)) (node (lf 65424767508503) (lf 981896877006602316) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098997070630109380) (lf 792721498568917012) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523800631) (lf 8560226086891635212320) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476967587) (lf 116557159006292) (lf 11476967587) (lf 11476967587)) (node (lf 9224227823600260169882) (lf 855785090914435128) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817045) (lf 6051225692985136201750) (lf 53332555817045) (lf 53332555817045)) (node (lf 3162371) (lf 7674728336952530599984) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598023) (lf 3260753) (lf 936856480941473860) (lf 598023)) (node (lf 33538393350157) (lf 7896161325630509187124) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286981) (lf 8560145011103226118156) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 936831192039817238) (lf 1908841) (lf 1908841))) (node (node (lf 5436088337) (lf 3441021) (lf 5436088337) (lf 5436088337)) (node (lf 97318457409680) (lf 13691125836) (lf 97318457409680) (lf 97318457409680)) (node (lf 130855441318030) (lf 7969786151448175050766) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722499121) (lf 6789149504627947126816) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12550627475) (lf 13691297868) (lf 12550627475) (lf 12550627475)) (node (lf 105015642841239) (lf 8486484175180238897236) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415303) (lf 936839987327189012) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466033208) (lf 7674638258362913259556) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11611185315) (lf 139647037456496) (lf 11611185315) (lf 11611185315)) (node (lf 16980091061) (lf 114355853819984) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 7010483406417541988374) (lf 6510338135) (lf 6510338135)) (node (lf 3326221) (lf 140749300269104) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384593) (lf 3342681) (lf 1153049061244076102) (lf 1384593)) (node (lf 130304812884133) (lf 837769594302578742) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107537483) (lf 693632409685622798) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 7010483408616565243930) (lf 892971) (lf 892971))) (node (node (lf 1812127763) (lf 11543085061) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 14362280022) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 7969930266636251168782) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 1153018272367902752) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214813719) (lf 15033491552) (lf 2214813719) (lf 2214813719)) (node (lf 66524279119913) (lf 1135024762163953750) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426865737) (lf 101161378447380) (lf 66526426865737) (lf 66526426865737)) (node (lf 14020088513050675347516) (lf 8560081975002093977638) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 127005338427555) (lf 11543707692) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866543) (lf 6493893502061884063756) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332287299617) (lf 7010510428015306260502) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 7969885253729721565240) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p41698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48062dd86a50a36146412491ff848a00d285ec3d9217947f61818301090d46363b886d7231920fe41f8847111547ee3b887470d9e1ea28fcc76d07d64682872c60511034394440515d8ee645728fbc76f22b947d685291f381e206d2437c8cf10dd47c628685b4a3df1b142f1873d115947b607a8088a3d7211c41f48a5917622928b0c76d07d64582473c76d05da0fa41cf479991ce20d43b487990dee0e7a8f4c8950c05479e87588d8a3cb1b9416182b8a3c714142eb85aaa3c31db40ad85db0b5d477e39d86c90f2d477610182baa2fb226c8be51db885a00d28ecd0a523af08cc1cc51d5890a12ea8c1c475011142b6244850d0b7542ae3ba90ab077a42b418083032305474e1ed87750e4e1eec3c750e18eea1e3c3c8870721c11fd646a87f4a3a3454403550ab8eea1a8c12882532155473e3fe882f918e20ba8e6c2310ce9472e43e8831912220c28e4c5050aa946d62c591b4a38f1dd41ff87aca38b1b148d448af8d8a1e5a347c8af0d1d470e08e8e76a3831d243d34a638eea298c2db51bf8eea059c2dc85b70d46298e38983be91b71c7c53147c38f86236a8bac76b08fe1abc8ba47c78f8e23643bf51bd849a1a928ddc4870d4946e63ba824d07fe1b5c3d7870d077d46de21c84baa3531dac44d91a922f946668cc886ea36b142c2b651b38e0e1c4c29e51b18eea09341ff86d7076e1c343d751ab8d7e46aa8d7c5750a7946b612383d9235702ec14551a991021e5c3e386eb11b21df28d3c8e9110145f63b585af0b5a1a148be479d8ed21e728d2c44f2151468e393878ea3431cfc3cd489b8ece239c47587c70f86236444191a08f8b1f1444d51a18b5e16b433e86ef0ef9467e080812ea33b1c9c29e459b8aee15522ccc599010a166a16fc50f0a2200d216dc2df00fe0b6a6ffc11d07e607bc6ff45718ea20dca2b5c5710e1615aa8cdc6cd0ed21cfc1fa8798a333233c47651978922123401a51958ed21df48b59190a327113c3a6865d09be135415a80e9019546463b4873b0d921e62322c61f0c89463e368844f0e9a1972898c485226146361ff87a8a31710043d451898456089431a516f810e08ac112916e915b22b43cb48ab8f8e22ac34748898f8a22228c3c5970111461646e8882a30712542498034890f122c2438034a3031e5c871d0e31105106e051841b021200d28bfc8a311d945f637a879690af22ec42b517b8dca45e646d88dd116945a685888b2902b1ab48b486e5102a23a445951318d7e44c28bbc5030b8a16aa8bac8eb0f86220c47387c711b217243be86ef0b5545ce36291718ed21e628b7c695090a123431a86370e5610ea8b6c7250d6a18d28b5d15711cd228e46788a2a2d308ec162829e87270e4c347516781da0b828b2c68f110e22ec457516381760a328b0c2ed073d457e12082ed074d1e5e3b48796a2bb1c9c3c5515b82a20e628acc88122af23a446c48179176205a8aac2050da608228a9c053040a1b4c881515191621f3a8a7c2ff0e2a04141b64331808a026425880bc864f0c9c3838330a29b014c11382a70409452e3f288d70ff5452617a83b6a28f049c3a88128a1531d3c85451458e1a1c4c2b45143a2863bac1118efca287087c1108f0ea28314dc2ce513fa27e3d1c2328f38a27f119c2318f3ea27b193c2379114a2771cb41955139878e20da89bd1310d4a1dcc0b45135a2663cb422e8f3ea26711942308f28a2631dd412386a4a25f1b44896c4850d49000600980010a561082764c21304323b22895d12b1dce084476c512b842e0874764512984260884773511580a64452893c221043a3b2a892c05304520222891c4030dae101a890c21f0705447e0b78d42a23b090c35f911b89121a9288cc8d71031445e040807f00da4456104803308a1444e02a846f011144467aa910f8dc23d02886c7710e8e1c52885c16d065d44260b8832ea20f11e433a480391ae200a880c0532201440e1129102a20b05340da510380a606f41044f65844a08ac7b251018412007c044484f91aa213a27cc4f9011143fe3b390fd0b5e0e8444086f10f8e23643c250fd8ece20d441e87c70f8a236444485ad0b5e1bbc33e87848f1b1dbc35a87250f1943ee3b4873f07ee1e7a87cc479011143de87a878511b21f1c41a88bd073e1a2c37f50f58cf219fc37f839f21e723044678838a1e31434867c773219d43be28085770aa543b636c84dea1d723a441a50e98ed20bb439f83a721961e62873d0d50c0143964748892a1c71f0c47550e18d2e0eda86fc2f5065d43762bb8600a1b71d4438a50d98ee612242dd50d782b60e9a86ad0b11125434e2178034a1a31dcc28990cf891e16d22dec7730b79433621c863aa18f1c8435883c90efd430e3b490cc906f1da486387c711b2430c41b87c311d643363cd879d0dd619dc3bf50c387421bc486150cb91d6432646e8836a18f1da441a88e707421bdc3cd50c585d20e7a861c3a30cfe1dfa860c4750ce942fe3b4888111061f1c3e188d911d61df433b8796a17b091c1dd50bb82b609042d686fd074d42e617d840a8b7b123c28985bc915b1a3c475839391ba22b21c8c39301060e4285bc7190d5e1dfa85ac76b0a06171c2d550b38ed6056c1d150b191d2239a857c7270f2542b62dd8713077942ae2dd85190a3600d2854c6d304061972853c74b0f5d429603e808305c5) (q (ReplayFast.packedGroup 6 0x220430152878b9e4a16357877ca5071adc3959281887218ca93fd1e122b21e0293ec6b523ed49ee38c92798d5e172492e91590ef949de36a91c0a4eb15f42df8600a1bb173486e52718d761e2a92ec5050b9248fe23f85aaa47b33440c48ca8a463040409352278e3615f43ad520b88fe16ba904c56b0ad2145c09352078a2616d2902c57b0eb5480612083a6a3df08d433a51e38daa1e9a26bc69b09ad46862088450a32715e43ad48a788fe229a8c5c6d1232545de01c923ca2c71dcc900515f8eda481a88fc76923dd42ee1f690baa1ef1d9c87b5119809e49c287ac021244d43a69289204a1af1d9c9044815858a205233dc67b21e943163b690d691d30fac87448dd8c3e497246ac7712315233e3ba923e919b1db486248c78c3e48c2462c2332231230e3b6920a917b1dac8f14543807a150a45dc6bf22c522e61f3915e91631da48d048a78ed645da44fc16b223d0e8e3b683a2821b00ec08646418c3e19020e9c03d03a5073e01e81ce83a300f40e841cd807a0732211c03f0845108601f8420884b00fc21240a9807202a2055c039015502b601c80ac823f012408f411180760442060c047018107ce02581f283e3012c0f8411580760452213c03f084d075601e81d483eb012c0fa41138076044a087c03b021d1106026844088870134221479b8ed21e6a321c61f0c85219646e88648fa323a43e8489d91d2227a435c8e910d5209647488248fef23a43fb484b9162212a403c8b1100d1f6e45887da90bf22c4453481d91622072429c8b110bd214645888529093231c42447e7918e1f9a423c8c710a1208e42388229027211c4094873913a21ca434c89d10d11fe644e87f88d1f22ec34748a9917622e2447c8cf11992086467882090cf233c4334845908a223a426c8451099224642288a890ff211443f4861908a218242ac84510a9210e4488842903f224440f480d91222032404c89110111efe46a87be9017235440546ff918a1bfa3e9c8c30dfd1f4645e86fe80d71f4c03547cb8fa201aa3e4c7cb00d51f063e4806a80331f0400c48838bce0fc40ad83a10dfa1da41d1868d0dee1a1c3cf88eb11ba220c2d9439f8eda0e7a1d3c76d074d0e863b683a0874b1db41d2477d8ece1df23c2c7670f091e0e3b38782a16f1d9c85b479f8ed21e7a2d7c76b0b5d16ce3b585b28b571dac2d545ad8ed616b22d8c76b0b6148a60289228a35b1afc8d650bd8eea42f28e3c6d7238d47063b891c0a28f01448a35153844a454a8aac05322a9468e3b791a2a2df01e48b7519f80a2467a8a4c775229144f6115913c9ecb08a47b2420580a60812103c053040d08260298208841b014c106445180aa11423d5c7710f551ea63b887a88f5b1dc43d647a78ee21e9a3d7c7710f5d429e3b890a68417014c10545b98ee616e22dbc7730b6d0efe3ba83be8b6b1dcc2da45bb8ee616ea8f8c77323e11e3e3b7878e82530144094412b80a204aa097c051025d04b6028812c8197013c06540bd808202f2093c051024d07ae02181ea8877011421d43b78eea0eda1dcc77507710eee3ba83ba877b1dd41de50c78ece431a3c9c76f0f251e463b787908f171dbc3c54b8f8ece2e3a856c7732159310e12f825b18851efe3df8018a4e703740708f06a4e3032c04e926f813e1a92936c06b021a1f943e5526b8eb2421a7cdcfa30dc23e6a934cfe51fb61d647d85267964a28b41628a00a4cb114420c8714a4c7094c128871524c3145428b8034a4bf05f40bb8095017949763648642a4b7013c02982baa4b317842f38b86971f1dac3b48b8ea4af01542b54f9199ea0a647c85227805a1244913525582a20e3a929c48509b54946028805306e5493e7418de90326332a3e3c7670f8d493630f86cb0e864932925c3ef249549360f78642a4971b343ccc7670f311dfe3b3877e902322ec40852499ed2363c1898fea9f0707bc7c147818ece1e02862c2412189491e1d68174a2af09a435247998efe455c3cc48358bc61e5a3e3c7c7106949163b6824107ce0e7a921c04305ea0f5419748c1919e13fc460524188c648b2879d0f30dfd48b6916806aa47f0a9415583bea47b01ac91680aca47701142a052398a1a15025cdcbbd176e09745cd523782960dba91ac7710eea0aac204523387ee29f2918c6c90c811f3646387cd00d54846908806aa42701ac90981cca437052404447ef91aa1fba88cc14d243522fe46e88bf0dfd2d2e5a589ef078a27aa5a5c3c7079228f23e7c7cf00d5235e43b87e591ae1f923ebc5c916950b4e3eb911905a548be03580a9245b487c3e5522b8ffa06ba5b3c5c316cd2d765ae85d116712d9e2e485c716612d8e58c8b050bc62be25a4cb050b8e2baa59bcb63166e2d242e28b66966f16fc2e08b3696c72e1c5a085cb16c548a60a58126a44f114426f522591da20a64678828a447233c460c8c10dfd1f8646a87e0a443216c90fc8d70fad48760a7921b81e202225eecbf7177218fc5ee521981e6022290bc41f0a59485603581cf2427200c3e547cf8f9e043c45887e8a2a301ac8a8887aa42348443e6487990f24846463885c900b231c402520f81d20222906c1510111482e11f83c70745482685a871f0cfa1df2857c76f215d481e1d1883f0b6548161b9836b0202052409445438432073229dc53b0e0a150a901c7730daa123c3d7870b0b69) (ReplayFast.packedGroup 6 0xa1a257c7290f250dc625784b70d490da61b8870d06d1519e09f80fb0a9e047a1c2c7590709519629a85370e29518e24284c0a8c30bfc17c8394a8bf0bdc17e8394a8bb202c0f9545b81c65092a2cc1070e29515e07d810ea8ab019c0328069039a20243f587dd28a7043400780a8a89f019c0328011002a513a1a7c35b069e1c52a28c3610e29513e054944da7be043aa25c0fd021d512600780aaa88f019c03481d128860452a22c80b1001510e40487eaa88302f4a1fc6b90d4a09bc31a543d96322b942e78b2ca8772c5457085cf165150e617c8034a86f0234060543580ca01a412f82cea8671bcc37d9431a2e250be865839ea2f745ec3be53f1a32e4fc2a16c5c30bb24daaa15c71f0b9a1e02a14c1b903a1460e0229182802f474403587f310aa047c00b8440a84f2d2c5278a0107862b0aa12c0930179508e063840896cb12149804b5f963e508c5b285c316bd508e2e685c717095086447875ca83f27fc1e38ac0a83b19dc8b8541ba1e62332a0cc7d11191505e17690f6a82b1bdc1cf541381a6034477a541181be035465e4d55807600fc01e8d54990b00ec01f8c84a81f149c087523581ce0aac91a9118a81b20243e5540b86a604b2a04c35302920e5aa03c6b10e3e1dfaa02c71b0e3a2992a01d2c30f015006930856c918f1cec8c8917f118d4ffe0428396a34311a48d053fd911e23b29fdc1b903994fe607382d8a1ab1e7486a8604a6431dd41269320a1b71dd417d90daa7b70bec9ed53f78a0214ba9fac14702594fce36882010cb91fc608687e50fe14fc636886a4a7df1b343cf53ed8326330a9f5c69707794fa617d836ca7cf09349c953e5843a47428c6c3ff049a463438683bea7c71c643c053778a024dda953c71f254d4f8605493df8fb61fa29eec07d05c14f6e1fd93d9849a0efa9ebc7330f354f563578782a7a7040409453d18dea4f3e34285aaa79b0b9c1a353cb848e0f641db53c991e2238c3ce879b0cee1bac3be53c7823a0d1a9e2c74b07fa1ea29e1c69d077d4f0612090b2a77f0fc455f53bd85f61c529ddc73327114ee63978714a763222c44491eb11e24ec29dbc6d10e9a113c32a53b587ee22c29d9c68d074d4ec61f8879d0f361a1c37b83a6a75b0fe49d653af878a23329d6c6cd0f394eae38f878091ab1d2c36b88d4a7531cd491153a787da090486253a587da090444591eb21894e8e121828aa7431cb438a539f84861a929cec0d701594e6e0ad83a494131abc50453998a0616b29cbc6d707fe1eba9cac1e9065d4e4e1ea9148a6db0f549b6539185ea498c8a4538f875e1c529c6c47f23c14e2e87185aea5571cb495553898efa45ac3cd5387a4c60ef29c2c74d0e294e0e2799381890a4c263689308a6ff1cb4319537d8d1216aa9b8c7210d624dc25a3c6af168d4dee358877ca6f307a41935377823a4dd62bc8554a6e707a431a4a098d6228229b8c3c90f094dbe30f874324454db617a83b8a6d7226c3cd536984a60eea9b3c65f0cad4d9611f83c711cd4d8e097919f02060ee25b5c7190e3e2daa9b0c7d111b14d7e37c868ea6bb020c2d0535b823a1d142cdc5010b354d6638c9286a6af04748e453558d460a2a9a9c11d0e8a47229a8c2ed07414d3e87e83a0a69b052c096534b8cbe18d29a4c14f0b424d1e04081b4a68b1cbc29e53438e5614f29a0c68d0b654cfe285853ca67b1cbc195533b829a0e5a99cc07d09f94cde17a832aa5770f6495d53359cd2061c685533384fe1a92998c147024d4b4e28092d2a65f1f943e4532d83d24cae35c863aa65301f42d053278cfa1df2855c16721554c962449300a6471af41f08792a6431b64352531f8e7a15dc3cd90d50c054c762a0814f08e6167a98dc67f074d4c6617a8714a4230ef4126840a8617219c44792230a5e0c2c3af44ed88ca088c90884eca62f2224478879aa62b1ccc38c90bea62723ac3e1877ca623091c8a4530f84a24c3612982dea5eb140c97a530b891216d2984c44f09a94c1e38f873d0aee4bec301515da3e21a548ae5305882a10ea981c7470d9e1e9a980c6bf0176130285fd0bf0b5619f4342877d22d61e5a97fc72324454bd638f85c721ae42fc2d588eb25e946668cc8554a5fb211c42e52fb912a224c3e190b125f31df433b8796a5ef42c42d592f58d0a1e5a979c65f087a1952978c8890b594b9632a865b0d221b4c8c492e504094bbe32f92ed8aea1d6a975d16b0efd4ba63698654a5cf07040f5486990d2238a972c1bd0c694b8e17483c525c1476e17b91db0a814b863bf91e707414b7e367874708da4b7623d8654a5b7142c29c52d98456081296bc8e30ef9451e0809146a5ab46142d552d38af2154a968c6b50e4a1e2a967c75b259b227446452cb8f8621b2964c6b7086a18ca963c8bf11d54a7e35a929ea58b026c06552c38f86232a960c149024d4afe0a8859ea57b05442d052bb848e0ef295cc2370ce947a686b91e8a56f0f541de52b5857a0afc1258208a567207c3e552b1849a0eda957c2e907414a0635b9280a55b13cc30c52ab83d20ca2954d1590f094a9e3588784a1af46143e190d6a54b0f6c20152a3823e1fbc3e052a18e5618ca94fc7250c654a7621c929b8a16162c3958538a53313cc94bc485252b1adc8db529389e6121426a52918b8211fc45e528f8dae4702946c5c1247d4a2e36b87aca513))) (q (ReplayFast.packedGroup 6 0xe16223872f0096335c0268cfd173a26441c281490296272c6768d0d0c9e1d6468c438593220e14223872f0096335c0268cfd00a22e7447d836306ce0d841ab914f24ca33b4327865103f6080468c87591a1a167c19680430112465c27b84da91ef111c28f805b00be051c0a58cd11a1a55042c44585888e147c0268cfd00b6017c2a285610b0a34321c2c04d19fa11bc68c846d1a1a11a404284470e5e0c1c28f804b19ae002402d805d191e14fc088850b0a221fac095883106660d5c1c28cec888f111c396804d19fa23dc4dc8d0c91ef323c0258cd711ee0d5c6768447126214a44e18cfa926324c41898cd50c5634643ac89c09387323c4e1844691ef111c0268cfd13ae15846868c8f11ee33ec39689c38c52514468c48f7991e55140268cfd13ae15846868d170a8a111c0258cd70a5223dc4e189312a8601442fa85f319a2341c0a380f3011244941128ced062633524e1c5290a8a0034004805b00be0c1c394811113861fa43f6884b10fe10842c185cf1a2555160268cfd13ae15846868d170a8a11ac2348d0719f617ccaa185251a25550e006805b00be160c212884b10f5275e4eb8d0d009a33f40258cd7227a34642238c8f0e5a5146223804b19ae526c6768759138224e4294831319f618c466a49d7809a33f40a5891e888f013467e84471373052c2b0891f88da167247dc12b006252d43298450888f012c66b8447045208ac67689b91a19111e5ce804d19fa012c66b891f19a223ec2238ced0096335c1ab8147072d23ee0a3836328a204b2223c375123e33440a3804b19ae013467e8b9d088e020407988fb13ae51462b39117a96a049a4ebc12b222e194ca5a48fb80a20d9c1b0914f0aca1c5493284190a3a194447cc48f09b5111e48f8cd1028e34340258cd7009a33f40288b9d088e0d842b289d7011223e447d857911ed275e686804d19fa11bc4dcc9d71a31111e0258cd7009a33f45ce8447041200bc0e285650255111e686804b19ae013467e8051173a193c3298d19296a1d6409588fb088e02222b2c5650ace1c5248fcd0d0096335c0268cfd173a247c2b285670e2a0d840e289b9041208ac1148d1919da275e3ac8990937301342278cfc923f3434aa081ab0096335c0268cfd1372275c32786531a3251441b18357040633d48fd8ced0eb2247c1fc89e6a8a32e7488ad4b5025d275e0258cd7009a33f45ce91a113ae440c89e863893af01441b3836124ca11ac30d49cb810a020c228911508320d9ca2849b99a1a272c4dc857913ad55062fa8d16aa7f06f40f5553d8e4e49c2a9dc227046a196aa9cc30104a20eda96cc65d25b21952a9bc63b046218caa9ac6b7085e18eaa99c6bf051954c607680f5097d54be07292c4aa5b12242dc552b8a0a16caa94c3fd214d549e08e8e6eaa4b1cfc8b854c5a98a2322a91c74d277147a62e1857d23d14ee628593b8aa4323243af551f8e7a1414a8d551da5d61e5aa8dc5c3217d54660a38128aa2f45642d855158efa4b0c3ad551385ce1d143e855118e964ef2a87c44f276e54042b9865d245208ac01782049003087440054f5a9ea1b8aa86c43d09c21352a85c1490259542644e88d8aa0f2384a82c8a90dc5540e03e8126aa03113c3a68568906b1cf441a522b8f9a48aa145c6b905154ef63ba93bca9ff23b4447875aa87309141249438a9fb47ac4799170a19b1cac866481981b20b3c054921f103153ee17c832ea9f345c4343839e8a47208444792230632148c3af54f78eba53d644788b6a9e70bec1db47d38d1e1f4aa78d3fd22e153be982843b082215a2a76c2e70fa153ae20f84a2a9d322244718782a9cf225c30054e58ee21d2ca71c2f30e29538636286ab29bf139437154dd847e0e7aa6dc65f05861b92a6cc65f2505447e23f911ea9af06f4102530d8e2652bc98683bca9ab13cc8ea54d383d21ae41435421a84223b2940c439250214ec2a0847b29a3142c2cf54cf829e533607981b4a99742c48b854c985f20caaa63c50d268953168588796a9871c841e2877ea15b059c85654c1887215029b9c6b926e54e463ba9390a97f1734a5ec71f0ef950061af9228824300bc0148121280152ee14e81f0a9730c4c0e654b7a25e1142a5ac10502061c52a59c4850db251daa58c02f005603940a380cb03fa049a262c14b0ac204a225ec4c50d2a12f2a57c30104a20ef2a56c10d29570e0ca54c8310fd5529e22a840f021e51d421041f38c7e07caa52c02b017a1caca51c1df29431ae431a549f81be2174275549d81ae00e409d81150fd21f6c8e880070155526e0a4822906ae0e52896c43b0d6e44b2a4cc80b03e20a4406554978c96157c228549581ae00e402480fb0f9d524e11b815128bd524634b86a30981523e0a680e52305523623c84fca91711ec33a44dd8e5a18ea26bc4d709b9395e02680491cad207e36787ae85a31f2c40f82d0a42b17fc84d4801809606e490a81f3101620040e7545da8ba2002426c421109a1f7aa44c675290f020c2cf53ff810e4ffaa42c0f509f9520e03e859ea7bb020c9ee5481a8ea043aa3fc5f30bde4262a3ec48923e1494e36a9252a8f71c04385853ca8f31a4434d84c0a8ef1afc9cf5475909a1fb2a39c14f0b3d51c637090a2a42b00f43319214a2f71aa48bd546f88b61f32a36c08705c151ae3a786d30406195aa34c6950d46) (q (ReplayFast.packedGroup 6 0x114c71b84631c721044a418e3b097212c42328e3f0c52525c12a8df300aa01145d185fd2c0a156c38a957b06263884428815128be518488980b1006955ee71e8e3708ca38fc03380691746581cb04942903a237f40db9189040e082436c82ff2af6136ab04c0671746201c3f4810d031e03e4abd8c9aac0f01545d1864f0c8e37f404c86a52852071c40380350fd203e4086560588ca38fc2318e3904aa37cc03380652b6e4684710864f062637f4a1488032b3955ee02a84d30d4a071c04e8034a90710442298ba328f210e4a41544185ee00d29f0c25d28a9095612a96051c6d095620882550c5a38fc2338e391c7a114cabd863100aa01145d184cb099a44b464d81bf27c2582401a53e197465164b0342558872104471e9441184201540228ba32b6a147c3178d23099613342638c9b0d4a02349f082552c130284b03c19b1b894f86033806504ae09149f095feac0303cc0be425580aa019c0328ba30996133426386a5193606fc04695ff0fc61f840608291034a066c12a8e31076a3712a20c41117465804b028e3701de12d4316872b0c5e132c26380992881581623296038c5a38fab00c453087618b425a8e3f08ca38daaffd44b021e371407c80a1006957de357847f0b92128a90cc14724314c663ba9318a90757dc21d42bf8102520a15bc2bf0d3a0ada150c6c7054157f630f86c3115519be35a866eabf71c1c3c955f9a2921ca434b8792abef524489655f583be0722af9c6b7098157c617d92b0abdf19ec97055ed8d52530aaf5c7192a39561634887aea8af04cca2b4847908e5612af4c14906a6049aaf3c4d7234256d424286d109b5579621d95b508261352af1c4112259578606f922aabbf12d405e55dd8c1a06d2aedd57d08a151660849458abb3127caeac08d2ba9433635b90ccabaf020c03f81b4abab033c05555d384de1a92ae8c1b903e1573e2368088ab9b0ad496255cb90620e22147c47b2b910a161428697051d57260a794248c93192433a55c78c9e0822ae2c151072d570e0a8958eab83103c22055bf88de1142adec54d0b0556ee4a681eaab7311cc2ce55b782a211ec2ce53a185e64e82206c031081a04a42a28440ab6b1044234843aab67036c24e80aaab63036cad7c49f2b5b023c055558b8e922d9a423c85d10b6211c90f958b08ae1102ad5c237011156a628685baab4f053cad2c0e50369568e34a84deab4352d4094559f86be0d9438a559d8ff606baacdc49b084156661aa834d0e29565e1189112ab2b13dc07b55938a1a16daac8c6d50f59563e11b8398ab1b11dc306859eab17004c055546f809a51ba011c01d00460222ac4c1c10609561e00d802101110c96192831f0e29561622b84eaa95304f4188912129520452ac1c4a10155560603e80810b3e142c2d0544990ba216c3f3921f28920432007c06904ba513c0e78805100e1f643f480a9001e043aabfd1a12afb1b4432b557b882210ec2af84f30b31026604b80990d4955e601d81af0ff61ff43f287cd0012043a8e5c58923960e22a9fc2252a7d55de03f8087017a00b421d47cf80761f3aabac03b027e118c3e7557384f20b6aab8c14b27a555be2858572a84b01040758088896f12dca12556d8992133c352556b88ee182c27e4b678daa1eba5aec4d7090a1354a3c8b378db2551a597cb67166e2d742e685cf165d2d9e5b38b36aad3134426986a4855f0a9415786a4aacf03f4ab2c52b294d558e07e831302195586019844b040d557e04180850c9e19d2aaec7cb2ab720c41c15559807a04e4024846727c9555e07e813f0a4e555608788d70b05554e0809228aaa3053c9a3d34728e5553e01580caa8530844a144851846e08bc31a400590a247440028440a1f303d487c5233a4662b141f48a92a4670fc4919554d88ee1682aa5c31527f5552607195478126032aaa2c04300820a32aa1c0d72a83023c054549b865e0e42a29d40d03a9484e0dc9212a6e74dcc3e454518f9a1f243ec87e528a54dce3f28114a567039c912c2ab05c14546347883b0749343603f807d0731279e04280870731276e308878a93af21fc2c449cb8d1a16c24e1c231051127062eb85050b59264623880ef096a13f24add2b3059d24e60a88089046608bc14448fb840e0dba47bc88b23d60e82448c3e50f5d20ce1f0866f8e4a1e4a329c16502c200d22c2c6d5214d111e362873322e10e1e3969372870b028c083816883f701240fd8ca886c345442c141fb973a012c66b804d19fa23ec3298939296a193c1c28447070e3434498836103f651944ad4387870a012c66b949b19da2e740268cfd11f6194c49c94b50c9e346431e805b00be01743ac866f1122217c419887b0b0a23dc0958333070d23ee1c284470096335c0268cfd00a22e7447d836706c22644395856493231cac0268cfd2342012c66b8b9d24ca021c237895b8c7254fc4a6c6b90c6523ee0258cd7009a33f45ce88fb041200bc0e289390aca272c09549398e56111a498c14b0ac204aa47dc04b19ae440c66a804d19fa021c04188fb1a1a15842288031025523ee0258cd7045233b41158d19070a1d6449c86518626323a1c2c4470096335c0268cfd022e2e7439783850ac2159468682e506c2071417a8651041208341158229251e34646768759129a256c4f389db0e7e0fac1a59225232119460268cfd089e) (ReplayFast.packedGroup 6 0xe5c1935617a9360ca2aaac03500aa555220cc0330832555227dc2f5257513e627d84f8ac2b585438985b4ac2b16e42da87050a320ca40ee8652ac271dfc8f388e6ac23091c1435483a842111a8a8c76d22a14f169e2869d29054796369946b0406197c8f2560fa5d650c646c86872861583612394f2a2bf179c0ad879d0f361a1c34286f522bd2d962798b64ac171dfc8b593b4ac13431c8b593acac0f144c98554f7a9ee1b92409c81311c94bae975917096c3179c5b05605a986479c9d754dd85d20f0ca6e560386f21ce43ae5579827655e28e5c14523954e1e3ba9386aa6b1a7ca9a53138d524c4aa30c6a928c1000e22c8002908f036c42355e388d2578a002c04d000952b609e94aca5031cac940531f8bba4c7a931c77524c5499602a9264a1771db485d54fd8e7e53f2a07c3dd281d57ae39995ea824301dc0905495826a5252b00c72d2981522e11b948aa91311eca4454338d0250ca9bbc74526ed20563638814aab70bb4aad55558d9e5552a92c6c52a4938860a58e208843119c210521980a24862ab1c13d2ac519261158648aa970844aa5548f846e523a0f9c21703e552e610d94b8a1af171c86b48338d6e20ca71cc0ed1c7138d60a58e34abff11e48f744af87be12baafcc3d72bf156360a7958c896f038c25b55c78456571aaefc749272d4fee10893faab5f1ad44195401820650029f9c74f27e550de0679436a8270354a09541181c25042a05c149281528263548a0891bb1cec46e48b98eda22e259bc0e3166d535e11294d683f7011c0fd481f8e8e207a996c72d265955ee35d90aea2a706f48a954fd87d653f48b0555b847e0fac1cf55558e8e4b62a9ad459014605a2a4bc187031633aaa41c3fd29e54c4e9899524a8830be4a2051fd890e47f40af83bca8c34baca9251ff827e55528b1c0bb0912458c26186a502c2059421791fea8bf0f843c8544fa3d623943c05431a1d60e7aa07c72d03d222eca9a8249048a53ec01a537f8cee19fca18520d8e9e19728a6c47b0b4143e6119920c9c7308b413a82e29c6b158c0954e33917e209c1a24e2186ae15740954e0d86a245326fec46301c21f026f9c72b0c711e4e23b859c802f1aec3c94003809a153c00b800500061fcc08f4dc5809204e43e64d23a6fe07aa610c1b9039d2e8e34a84da8c5303f409f940e884305143ac8588801b00fc42487cd001a108212ac0e7258902c634e86a309bd019e0338e3308be38e422e8e3704aa18a40588d228c53019c719845f1c72115471a845d1c6e114c2d0814f1bf902c60338e3308aa38d42308e3f08ba38dc5d18043046218a405891129747147c5d18c2100ce38cc22f8e3908ba38dc2298df31b8a0544710831321f2383412e9255a89e515287cd0cd290937160338e3308be38e422a8e3508c238fc229859f1b8a383422791ee9b8b2e8c61080671c66118471f825d289e515418383132b1e38825d1cba31b8a019c71984551c6a117492a8e368c53019c719845d1c6e117c71c814f1bba11543148e349747019c71984551c6a11745d18e3681230acc3524067812238d422b8e3708b238e412a80669c631a4434e828684ab182c720406784aa147c6918e311be610e487c400f80ce019400750f9812238d422b8e3700ce01942298991290a51846104e3b903a1ffa718c0911c6a116cb014255812238d422c8e3904aa38ec3378b2f21a2166212ac0911c6a115c71b84b508b238e42298e308123114c208809104aa147c21d84b51c76348c2938e3909e638c62d0814f02f9326e07795de84ab09546e2809117471334718464b846a43e212ac2551a45131e05180a10d490b7626386a484ab517c61082dd1c7e119c71c864b012209546f98055008a019c03284531746377430684fd092e326c3ec87e7022a0c4c71088c528c12e8e31480908c970244058ce3d01e603a40588ddc85bb517ca418c21012209546f9841100aa01145d184cb0c96189435280a1006a06dc122824b05ba383412e945506263884b008237230605340be42dd81ea08d416e5483898e0242325c4110122132ca2f8c21008a2e8c017864b092e520ca49c4ad09661a92a41c05500ce57fc3f487db193757542668c9a8c97517c61082551be6019c0328453174656d439594590c9647bca30c00f1c19517e048925582d637f66ee8629899a38f4058c18f1935024612a8df3082201540228453174638dc23184651c7238fca4b80b12b6a147ca328d230122041c3148c21012a37f401a4629974638dc2318e390822114c2328e3f292e02c4ada94650122041c691851f04aa37cc02a804500ce01946fe800f006a383404d8235243a326c6ee818f1c79024671b80b12b6a38ec691851f00ce01946e280fd021e1fa43ed80912b5e3082048c2551be638dc2318e3908ca38fc05895b50a3e2e8c2088453292e51946918dc51bfa18943148055008a024401a80931c63326c0cd8e3c9bfb06dca49944706263882048c0671a46371407e810f0fd2201c6f9802f005253ec17f8dfd00fe08d40489469017937f692a95c71c4237f42adc313285102c621c80b081233714691806700d22e8c03f822b046e08d46fe8e211c1a0c4c08887e30fd61f84aad83391c62024464d84d30d4a0acc065409180ca0a6404880c08163348c2298e3708c638e40588ddd029e16843078e408163)))) (q (q (ReplayFast.packedGroup 6 0x45c2bb2d0b1088d5d8e0b3952caec31b1435492eaa997532c46c54f9907253e2bafd4330dfe488c8f594f991da53e2a19c68b28655d761ea8bbaa89f513c466575b99e2063c78f5759a07240942948d8eaeaf1cccbaac5e725e946f63b886d723795d4e3a487aaa8db0204a3657518ee21b5c88e574f8b6a1c2c3d7574d87b61e42ba5d03f19e206847205749907e4e62ba3c2f507aa4ac2ba2c24323555d0e0ad9666ae83072c392934aae7f1b54a9452898b7e4a249cc5217a42e225c304573d813a137ab60c47d2d815cee1ed8bbaae73053c0da52b187fe4ac2a76c73929d95cde179838d06555cd63678654ae671cdca0c9192a73f1af49cf573182b64592b97c7250d6a18eab4ac045008618eaaf8d5f12d295cb698c82f50a2a4e1cb4a816303c24982b95c7490ad1220644088a6ae5355ac23b9328ae4f039488c57258cbe4eda90bc71b10ce223c3b2875f0cbe1bd490b8632ae47279c95e50d98a364362b58c5012d614dd62809374ae43197c8c9571f91be223cb2d571d824a145c08553a98c3e4ea2b8dc5792e33464cb81d7030a59498e3a89262ae2f1f9c42e56ff85da1c7cb7f571589e61852b89c6d10ca95c461ee92aaae1f510438a56ff8a025bfab86c4e10c295c2e0208174ae13171c9cc56518b8e594295bc2f5256d5c1e23287ccae0b1b6426d53c78e8a4f1ab81c65f083e18cab80c1931a1d5bfe3a290f6adfb197ca3556fb80a6015432e56f98d460a22b3bc6c32ced505e39c9416adeb1ce4b7a56f788fe129ab7ac2e70a455bce0b384faa443488427556f187b242aab77d667030a229a321c6c30cc21cd432156ed87aa42aab75c6b90c6d5ba60ff8402adcf059c2de56e589ce035c3738685094d5b6e17396daadc71adc3194531807600fc29856e18cc21cd43ae53c385f60ff49e19528ac870ff4b2156df87ca207a00cc80d0031589617e9624adbb123c2dc56db8e362084447852306321d7c2938bc6adb35064b2d56d78a261c52b6ac033085e58bab69c2ff0069464e38d9192ada354fc3a7957f0cb55b3e36c848f2c42092c35256cd8e9e196ab65c5b12d931a341d1565b8e36596ab63c6d9091e1a92b62c6bb095d5b0e36c84d4a3271cdc8c94fff81da3ffab60c4e109755afea2d8174ad7b20e42d896bb8d12488ab5cd0a52cc54d9e5e495209fef4cb47fb940f048a56d496c429f902e22a414f86e503da4d9ab5bc9b909ad54ce05d8ff52a655ad632f8386a2cb140c36382410eda1aacb3391650de61becb5656b38d9e1d1c32b56b18af214bab57c6d52ce95ab63b688851116488c8f5868b074d148e38d8522ad0b11cc21d566ba022066c67456678b8a59aa7fbd40f2ccd05e605981789feb0f740d896849aef3fd46bb8ff6ad571db40ad91658b8a11fc8b255338d7e1a74a3c95332a8a078c27c56a99ea2333c0d08decad4f1a54351828caceb1214b3a4415882a5a5ab33c6b9265a599cb4b56a5890a0244b3a56a3849607fc0e456a180860104142569f8dae1004853569d8d9e195ab4dc1ed0cad126624c86e6ad2b1374b4a863499b7063c66d5699a65a0e1c9d084152d294dd639b9374ad2f4cb41c3969588ea10eab49c4f328c55a460188168ad1f51640b453958e5a4e52b46c0ed017945968b2966aad173bec73d81971bb15a2611982d89e3707741464cc5998a06846f04cc99bce06846644cc1998237740d08f1aad0f0404af44ff59fee149c2958ff49997332c6f481a11e9533be0c5818719dd525e64c94969aef35dc2928d7aa92f3c346ed81a1197d3266a4b8e2b031e3262b42c0bb02f95a0e73e8f0d032e376ab40cd1d1a9a06846404c37986e2ff40d08c1ca6230f4c988567f9fba3f642928fc2acfb062c0c78c96acf73f740c58e18ac8307bcb20567980fe01f41cb56778cc21b92b3ac4f309b559ce7d68ce32bd2061c70d56718b6e16e438986a30779434e39690d2acdf0efc34e86a30f5e59b638585ba896312c425c86a4a7b30ffc9ec566b8a0611fc2d84825868e20944645669abd20caab33c4130d495996348869b0975598e1198396acc31b1c37250d38d6e18cc8698634abe3078401a4bbb87f657c25d7c8170d5a1b1c11d868f05422ebc0c78bbaacbf104c21d5211a4220ee2b2ec06b10c213aab2dc7370af21d7ab2cc65f039618d2226c055089a00d2b2bc0870b394b762ce891f25b9595627084bc913b227445956538db20ae2805c14b02513ffe11a82e297932f245e387d09c4f403471385511ffd3fde8058d7d0a523fdab28c5030b61593eada863308de591ab26c0f505c5298e53186a30b71592e8c48208ac9345149148572ac8f54dc33a8632ac8b46241035643a9e61a7485356418e6a1b0c3308643259a1d72b1fc4bd098201142434847893e211ab1ecbc5119658ee3b58503117d58e68c496378c6a430431d56358d7209cc31a863b08ea47bab19c397065958c607382e2a1a70784869562f8c7654dc0f5562d9fae35bc2948fc0a5ab20d428285e325aa23aab15c149025158a6101874f28d60dac32f83750eb9589e32f86e4a29309348a45625849607f40e456238d0e45c2a4dd621048a0bdc0ee81c908020a9ca3496150b6a1c14a4d56218a32194c2db85b90a36125401a561f8402072228cc5190927124c2da561d891202ecb0dc6bf09855866021807900ee) (q (ReplayFast.packedGroup 6 0x5e1457c96ff0ba22b6c24497e78b6a5e8e38587a6ae232c1428185c72d794d962dd8baf0f7a2c5cbf18abb0a3e5e142cc8af90af204749b289f916261aa473696f5281604bc52382f92e214d96176876d078e4d94bd18838afcb5b6c41c57e38b762ebc20356c78ee65b1abf0d37f25d5532e28194caa2c3236434390eb22c15f7e9c88b12902b19840f78814a73f1b649cf57dd8e9a4b92be6d7cd0f155f6e17683a6a6af1ce42bc85e526ad5af6176876b02b65ab4b5e89caacdb123cb3691e2afb30f1c9b297d7a3ce1e12bc5c5e52839532e2e38e459c8a19e434094cb0ef92096412965aa6ef4ddc2f4886f2f155bd63b3871b06f20f14a61961311be1a2cb7a57d58d8a5182b4dc6cf0e8e5a6a86cc12f233e4362be9c3c52f915ac638d96b0adb71ce41bc96daafa31aa43be57198af21c6cb8c56d986f22f165e296d8a5cb18ccada92e4af775eec22357cf8912005cbe6c7050b695f261bc83eb05da1ccc3b694f928665bd2be3c23f29f94dde2f49376aeff08ac15b563d8c3e58f2b4ec7bf1bf958f63309732ac77052409555fb8a42488a9c8c6c526253ee688182b89397272c1d34bd7a3f25dac476868124452efe11f83c7280e479c1cf45bb8b762f5c5df8e3387b65df25dfcbbf17ae16ec1ed90e0977f2c143dd8bd70b762ebc28f8bbf0b322be42bc939115120f6c7dc8e32a7232be42bc851f0b322ebc54487390e360b9417a8a4707220de4b1e965a9f734ac41f98a249c672a2471982f52f9938ce58992b1279628944fc82db058a3ee25dfcb13177e2f5c5d78a890b761ad41ed83f3144a57ec9584bbf975e2a242dd897b12fe1d245eb9391148e0b9c1bc83910a061dac39c871b177e58ec71988cb03da580cb70865f2d3a2c425ebc5bb175e2a2439c871b15761db4176977f16320facbe48b13088e2f5c476888f2f8e488abe6ca4707220de47f657cb8e9a113ca8095530ae55f1e35a97c6af935dfc3dd57c78b762ebc54487390e3612bc523839106f21d7c2908feeaf5f179ca0e577f95762ebc544881f1622187c176876d16261984b99958b15f159be0f78642a83b0fa4176876d0a06056cb5685b325eb1a3434490f3218916ee2dd8b19283a4bd4b3785e92dce2be2b37d2f50b762c642f38b04a5eb2c5c5d78a890e7216ec58c92f5160a50743db83f72f72291c1c883791fe5507658b85bb16321edc5d78a890e721c6c55d82ed07d62f5cbd790d1160a171c2818e458ece22fc91188eb11be50722ddd58b15f216ec58285e50b762c14ac58af90af2147c2cc8b17175e2a2439c871b21ae21b446591c92f8e412a2ddc5bb15765dfc38681672cdd16eeac58af90a022c5c3b38baf15121c6c17685bb160a171cbbf881f0e1a2c449b788df280e1e044fc83c1078a4e5452345bb975e562c57c85790a3e1664bbf870b15f22a2408e83e91c8a123c8cf85baaf8f0cec3af56ad87d20bb40ad96acaf8b198432057c38e6622ba871d0e310694e4639483d727215efe3628834aed71dac3cb88ed2ed623aab99c71b0a025ccab89c74f2e255c6e280971aae331f4443188c92e315e9e1f894dca5e7488c44285aa975f2ebc3ca92f32e7b1eec9684baf96324bcc38d858507ca1004bd38a250eda0904b9e8af90a021cdcbdf8b0516265f0452382e92dba05541d3883b1072488c344866f2b5e05b44fc82db058a2ebabe0c3df0cdd5efe39b85010e36056c2f297bd05d2291cb628adb22ca2c4abdec15b0eda4e9cb5688392d7616cab9ec58508022894bd392f32e7a4344582573d8eda0f944bf876f0e36140c0ad8b1322ca2b6c36a96c5090a1aec52382e9274e20e49d48b11089e462cb9e912eaef35de434d9206af7723ac86494dcaf5b0f1cbc092a6af4f0ff455d560f82b6171c859883d23d6222447287850cfa5942979cb1725e65e9cbd683e52c1e0bec1fd8b19144a1ccc366917111d61f0cbdc8a47218e5e3c4fc57b992fe25ecb76560fa5e65ee458c87330e362aecb078a46af734bcc58c851f2f7215142bc85e90b321edc84d57b9af4e1dcc57c85132f6f1d449d057b583fa0daaa0ed41d0ef95ebe28f85990f6e5ecc57c57adaf5e5eb4bd397b505f6059cbc78af926da4f6c4fc85e9148e582451257b5af5e5eb4979851f0b322aec3db8af907e25ece2bc904caf631c6c2c083810ebd5ebe86897a6af5b4bcc58c57ab844652b2bd3d2f32f4d5ea63648644af4f2c1428185c71632179c98a524b878e08fc358924aa64f46143e193272ca1583e1f883c505d24dfcb0794c2af4b1aa458952f38e961ef48f145538e6e15e4280886f111e154c9799192af471c6c28085790e6e2f4c9115407878e501aa27c3c5289d5e863de9276af3f0ba49b094c2af3b056c87e93c0af374564b845799a1d64e6abcbc7bd23f55e560bb817d012a05a2bc9c3ed2c095e4636786a4a7830fb49e0578f82ce4aeabc6c5d125095b4e17e96d2af1723b445857898e4a18d2bc3c7490e295e16ba9912323815e0e11f9612af03479c46155f1ad2a57c2bbfc7bd0f555df60b39670901f42c4407577b80860cbabbcc7490f5d4b66227874d0da24b62bbbc3bf0e1a1ebabbac8e325095dce3dd878ea3034604453577182b6179c9d885acaedf2224453576d9b6a42642949064aed7488c9bed18526f95d7e3b4975eaed3178c97a57678d9a) (ReplayFast.packedGroup 6 0x1b041f5848b23f2111c5b085a90d820fac24591f9088e2c4c2ec8b0894c31c9cbb946c189160fac39c91710d0e298438d86c094c3122c1f5844721e22bba474c40705711b06b6e848f02aa23a22d4c5eb07d6122c8c891f9088e43c4537448b8916298433744938e0a433a245c8eb0f8629841f5873905da0e6cb0187192fea601c2458b4b092627cca65978d13ee27c4b03937713e9124e38c88ed111e124c4fb962313e210e494192ef0a75124e3978901120a1c6447587c311da223c28694c70a7215042ba847313e210c43af928706ea27e4193859703ce07840448653036605da245c48b2c0616a438c88eb0f8623b444783eb0e720bb439686b9070e5a5432f875d06ea124c3609623299625a4a078ad489272984249477b95b615f456a46c18e5a1ae4b4a8ae912ee5e34a078ad889274aac389849326165a5a2d4c48b2c065fd41e2871911d61f0c47788a914c20fac39c82ed124e24ac52094cb2f1a291451f877309124c9435f8e4509c2458c3bd869d0d8246acb0382c30dce2dfa245d6032fea0f1438c88ed111e29841f5873905da1cac35c96950b520dd49bc892b3036588c51f90cd087202ec29c81df0986122c16f581b94c20bb439c83eb2fea0f142d4837526f260668788a448b531cac38c88ed111e1d7c3ae85750cbe0e1c9418a3f0d5e16a452298158a1a14f2b01d603302a23ac1f582ed160214142f1815b276743248c293b2b02f1cac4a65603ac06605439c8af30e365ebab01c5450a3e605cb018b173002293ab01c8eb219223b4447882910420fac39c82ed06f21c74a6e9603068e0d143af8467042e04e42c1887d10ee1f94a2b81cf0635605ec0a87950bd61edc2ec83eb07360ccc2039056b02b2c34c0a90f116024ddc5795815a1a22c32c09c1550b79604627286ab0dcd603e36286e294171aac505580d84be20628d7c88f235d602e2e185cf140939161f582ed1c89602639684392502150429d81510e260caa722ce4509fe16d2976c5cd213114e639592830872197c9768538a30f1cac2a0853d086e461aa6dc38729b6534a9d9d3b30b65588e35785a98b924e249428e450b52236485890eb2c45601e1e397f48e531ca43c758058e3a580ac01c76d047e1ab43474bd785da1db42df85d90a062f5a474c3eb05da1db41d388e90b6a20e434088c0a73f1dbc9cf57fd88e61502bfdd45b2d1a124426d54f98b16184a8afc243050d29861e08a612fea457ca7c97c9affa293aaadc2bf0661457e1e0915f2ab647ac47985e123f153e61e083eb05da1ce4a7c888f10522084be483790e3a580c18c8317068e0d1410b81cf0fd6515a0e7c1b9039d5fce2bd8600a2bf0f04bf98a612fea2c5a441c8832196457abf9d7f330065fec87883c12fea29841cd82572ab60f8c8f588f323f2600458685e31601600e1e097f514c25ff2bf9c3c12fea5fcc5308a4eb003142c2c59344afff47ac479883d111214142f1879f0d0a16cabfec3dd14015fee53097c907822bccbfac7392fe904469978110afeb1c648b057f38e3a5fcaa2ec5d92519298653097f50e3a5ff2530c3c12ab647ac47991f90bc20f04aad91eb11e647e411f94fd0d921b14bfa871d2f920f7c5304a73837251740e84a6f96362c4c58485e32ff22bf2530ca6114ea29cc8788a6f0bc629a4bfcc50b2ffd5fd61e083eb05da1ce4a7c888f2ebe13fcbfa87272ff20de48d757f9affa5fd41e0873907d60bb4baf823f2ff653f436286c92ff213fc58d8b090a0a2bf4bffc58b2a015ff61ef83e113d55fee1e0955b23d623ccbfd91f90bc20f041f5915f16095fee1e097f98e720fac17697f7afe25d7abfac3eb0f2a0e6c19997f5060e0de4bf983910bd61eec2038ff2839f20240e757f587be5f2452051afa35e1d7abf9c3c10e720fac176975f29f2223c41488212f920de4b0183190ebe0d1c07d84670a9247fabf6c6f90b615f26be483c10e365fb439c82ed07d65d7c2818b0d2fe313fc86757c987be1c6c1e083eb0e720bb4baf97c90a06140452290d114855fbe2278572af7308fcbdc57ed8e724582bf5c0e10f91458617683eb26fe1dfc8b097e0afcb090c15d57d3adb6054430b57b98d8a53f2bd2c07f00fa0e52b6dc6170f261862b11d623074d2dfe1f582ed0ed21ce438d96db14f22dfc1bc85012cb6232c46488bf21621a048b856db87d65f4cb6d537787ee4ddab86c75b0dc615d4b86571b8d420af29e6c6b7090e4f3401a48258e720de417388248517091c14556dba6ee29a29e6c42f09752ebe5d785bb15114d9638d971a8b774d942dd97eb07b61e329abc379279916eeb6d8b192f4a0f0458b871b0b762c142e393570f0116ee9b285bb2f4a0eb4b6d8b192fd659b2b6dcb170e725b6cbaa8b04adb74d942dd97a5075a0f94b6d88b10b7a17a457c56dbaf4a0f0458b876726ca2ebc47697b9148e0e44b6d57df848e0b62bd2d7df16322c5c38d97e5160a171c9ab97a50ef94d5ebf588df10de4d5c93b8af8afbf2c5c9b2897f12f616ec38d97df21562c12befc3e50b8e5f7abf5d3652fd20f6c3de57e98cde1ef2733c579023a399abf2d36512fe25ec85557e38e5a57c29b2d3650b762aec3b683e5175e19bc1e083e107be27e4523971187225f94a6e5365962e2aec39c85bb07ca1c6cb889365078216ec5d791230f7a2c5cbf18abb07ca))) (q (ReplayFast.packedGroup 6 0x169438d873905da2f1ca96930b02aa13fc5ef83c107d257ba5efc71b0b4a2ea49b082ed06f62f1ca9684890a3205940b093790eda0e6c199961907d22efca6f963d17be009448289872ea255525efd6192a5a05840b284892c422f7ca6d89faa9bf54b40b08165091226344fe8bdf2c41536e3678bb1103d4de60aa82ed15fa25b44b786a9006a0fa45df92e113ea0f045ef4bc78b8e1db44b9897715ee2c24b1e8b07281e2f1c4fb5361a6c21ca45d485a516020bb43b69303163e58f459253619752169438d851f0e720bb43b6839b06662d443d8899713362c94b1e8b1f0d9e1cb4bc58b0d2c42207c28c802b005e0bdc0f08bb12be21a5cb7481c897631dc424486b70d4a092c2014ba997620dec2d2848b23f217445d4839b06662c0c572840721b20fa408e8e4ca3f32ec439491f897bf54cc35f8245226d2ec6be087b49753122c1bd8b0f0b8e171459696c515c90dee1bd85010a061694bf88af696ff070c1064b518f622c0253dc7b116490dee5d485a50a3e0dec2cc8be50e362dfc39c876d05da488c53d437b8e362dfc1bd8a7b91be2d421bdc71b16fe2ea453d87390eda0bb49b085a510ce21bc447922326de14c4296875f0eb611841be837b0cbe4de4a6f8bef0bd62f94305860f17be57845d8537994862bec1c394db13e93fde06e96e497531c6c5bf82ed0e7216949b08579175219e43be88e111521a0430f87710a3e0ccc57e896d12de2bec367874729b627d47fb839126f2290a7fbc3dd1fed536e1768bc7adbe2efa5d4c76d2446237c942878126f60f144b6896f14862b5ca0789f496ff580c2d2851f05da1db4b118b7f0b7616645d48b250f7a58f45f596b5163d2ea65f2873905da1db4a7a4b7fac064d8438d873905da0ccca6d8ba907222dfc5274ba9a6c2580ca6d876d05da2c94b11963d163e26644ca85a50a3e2ea457196b50bd62f945f7860b0c1e4b7c5ef8bb10b3a139c271813102a248ac1bd8bc6ad6b4d843a3871b0e720bb43b688bf2e6621b432f9735087a04742ab4ba9a6c2580ca6d876d05da1ce4592872d2c4658f458f85a50a3e1adcb8c8be525be16740a5811d17511ca61ef8728ac47580c9b085a50a3e1ce4176876d16021c9435a94db0b7616645f29162ac0715f45d7857926c21694a6d8b00a9eb1c9435a91638afa1c6c45f9162a9bf01340248556a82f219c4479364a6c3122c3b682ed0e721c6c2d28b030a02505c59687b516a22fbc9b054178916169458185010e720bb43b683330e4a1ad4b8c84af072229449bcc379178d4ca62e68ae2a6371ad4b4a52ef81024ca28a2c6c30cc24bba2d2d0d10b49391644a860093bb479c4ef48339c8a22122d2c9dd106645142e68baf0ba216943a482ed07360ccc4bb8b0915b21aa498d8a2307ce58145df8a4513ee0f74a9984030f5d4c6e8a289dd0b4a20cc2e88ad90b9a2ebc3a482ed0dae1ebc1f28bbf16ca27da8a2c83313ba169438d8739161a45142dd857d0b962b64b628a4506f21d7c46590c92d8a29141f494dd2b5e27da8a2d37913b9445e39c86612cde4b34913483393ba1694584941729be5e842dd84ff13ba169439c83330e4a20cc58386c30cc2489c46888a50c8210f43b887490e2a15cc8a288978296445a419c57d13ba16943a4851f0e720ccc36788330cbe489c447889710720ccc3a486cf1066197c176881f07ca580c300860929ea061498d560389c213949c08ad8a9eb22dc44b88390c021b8c3048687030a0e9a419c6b50e4a5e2432b97dd044a06f4b62883303d5537ea0b84ff13ba1694584871b0e72536c5868b5111c2237c452888f29be2c1c36186610c821d6c21e85752e55537e4ee85a50e720bb438d881f07ca2efc4fb94df14f61d6cb5a8a44a9bf13fc2ba9500a9b71ec4968541793ba1694584873905da505c2dd94db0d16187c33c8681160e5e844ee85a50e721d2428f83330e4a1ad47228839116e537c4734e458d6a1c942be871b10ce223c72254df8782005c9728ad90cbe537aa6dc76d0e3615f491187d111be218c4648b510a5a489c586941d883e197c94f541793ba1694584897312ee1d243b8871b0a3e1ce4176876d06664de458686a916a2238446f88a924464dbc3408b070d9e207c1f28bbf282e27dc1e083c5148a3fdea6d82431fed169638d87390a061694a01c5c7141d2d463be8781250a4dec35483c50fa726344c48a4b13fa503c56f45a596a216fc5d785c50a061c6c39c82ed0eda4de45928ae3283a16949c18b65163e280430f86c3047e1ab43e953798e920e6c19987b1251e100c3d55367943a0b144f852efa9ea489a955ca4b14220b144f5524586f228425a8c7390e36140c5074a7b8e720de41e294030ebd27762458b0f16c22772507c3e92d79277e176924493bb122c50789dd09162cb41e085030e361ce4176876d13be1e024eec48b141e27743da903c93bb122c4ee8a0f8b8e2cb24eec5030e36122c39c82ed0eda27748fc89df0efa4a143548b5093bb140c38d848b0e720bb43b691f9078a0f1c4ee86a90efa277e46f92230f6a2fba4eec9df13ba29eca078a0ea3f3122c59651638fa2232c4318e45ae06489a5bfc37926cd2d861f486c10cde122c3b6833307c20f7c528971114051b061e0866e8b5309041cf448b8b521c6c360848b07d61ce422397af161129be3a697ee8b53) (q (ReplayFast.packedGroup 6 0x5b7ebe184e521cd5b6636a84d4adab1b142f4873d0f2d5b1e26a968f88da1142a16c4c72d1d4b5e07882e291374f7ca2b4677913645f4a16879d11121bac33b92d6ad7b097c63a56b5820258f604d8168ab5711e4ad556239a2e061c73b561f8bba580e39e88aeabe3092cb6355e18f3a435c47555bfa2d6523aa8fc14f011250e6236847709ad4de6227964ea6cb1234adf5337a32649e69fe8834a4270844909524d832e38a2088c13f01fa04428fcc0ed05c546de281852c96c32d8459681cf158a46be1ed866ea15b1afc12383d9117602ec21c81df23fa130a5b0cb61039e2b147d98b0f0b922b9435b8b61039e2b148568fb3161e171c57a85c915ca13cc24291b6a15b1ddc58c943d0b86173458790ad15e93ece0b396dc9f4f102c9e54b618e32073c56287391f4e2b9494288df11b2223c5938b6107aa3ecc1ba8fed8e5a4cda7d9cb270e321d743af96e10cbe15d459093b7160615e457a94c7161e2f262f2927896c31c6439c833307222d84528875d0ebe5b84173865f16423ecc2bc8af521e22c3c2828bc89f674edc581472f87aa1cbc99b4fa78e323ecc46f888f10ce3e9c32f8b2729b2198435b8af516424edc58193652cb61cb45b04fb38efa1aa45934fa78e321ce447088df114a223c3ad85750d6e073c56284852642601452881cf158a1dd44d1899f066628bc9268b21225e094496c8b0323262bd4987934493bf2224bba49dd887214ea37fc8a9107514e61ef91a2839f122c0e786ff0e3228bc29c8fa714061ac41e389dd0efd14e61f3837b09162bd438c82ed0e7257bc52889df2c0a20e433d86af111e13fc29c8ae49f4f0dec2458af5133e268c146c3dd265a0a349ca843128712f3e07d87ce8dff122c1bd8af5165a1af450181cf145e0f9c199839b080a2c9c16d82c50dfe3ecc1ef839116c23e9a37fc48b0d822cb22a4d0f1161d142623f868e839f122c176837b0eda0e6c39c833326f21bfc3bb87190f6a3fb41c88b612bde2f3c7f583e304ae29445818b272bda237c4108829111e488c18b8319300a1d7c2848549027e043c3358349039e1faa7f6c6ff0e32122c59386a92a3e280c473c23f078e584a37fc48b05da1db439c91f916c23fb4af08a0314a22cb41e1823f0e3a1c9c35a91af09fe1c2c37f861f16421b4c411865f11ce1d72411d16d2a7e195a37fc71d0dfe22fc41188cb2be1239e46590c911cd46be393871d047e0f0c39c91af1072239aaf0cfed09161af4596537989160e6c19993790eee1ed47f695e107222d84af78feb07c6122caf78b610e320bb439c8a51164e57b439586b911be208444795f1862e59643ae55ef878a2942af0d3791fda1cbcc00951f2bc20f0428587190916150420f8a0316322c9c35884390efe2b9486888e109ca2c3c42b95f6abc360043bb87b52bc2125c3bb848b140650f41e3903cabc3122cc048ae4aa3f3fb42458243133e268c146488387e2220a539c21114e544763b9911ca9eb1adcb6a54df8bb2547a090c06f0241536e39d97a8a91f1c7cbc6545f85fa587a710c1051c415066027948e97bf1ec45ef5403a226022402784d686171c7418551db8e0e476a9bcc48b26f22cb2146c6b907ba4cb40f4828d272a10c40599440a6f34b447f6850b0e4e1eec2c5853c8dd31aac272885711524d8412f86e8a6c311fc2e084a68d7b0f8435e90ae9fdb0dec2458af48ec3208444783172e821d825efcbdf0f165f34380869b0f4d2f7e34886952fcd2f1638585b497631a448e04ba98ba25bfa59ec5c70ba22cf25b0c37914a12d4635e945e9117140ca0148858e8e5cd2412c8851116488c8f5868b074916ee11883268b4b1ac4bec437b96c216942808b510b762ea41bd871b0e720bb43b683330722209451f85d1149d2d862dd92d096a31694280871b0e720bb43b68bb116a20dec5d885c716c216ec5d48a4526161c2c8f14bb18b4a14042dd8ba90e361ce4176876d06662ec41bc965b119622fc1c88bce976316ec5d492d1149d16965d485a526f216ec2d292d116012d461bc965b11961f0c45f8679298520961bc965b179e50622ddc82517520dec2d2871b0a3e1ce4176876d06660e445b08b510a0215e45d885bb0b32172cb6c8a3e976316941bd882516c22d445d494df0ba228fc9b08ade96a32b5c2e585d116a22eba412c37b0b4a147c19988250b7616642be85bf178a43645d8857d17bd2ec65b085a50a3e20942cc85bb0afa0dec2df8bc517520ccc1c8839b12da25bc521837907d23fb43d28bb12c412f165d483330722169438d873905da1db45228af706f214045e2482596c21dc45d482ed0eda53d424494db2bc20fa44128bbf1256249c52589eb2c4258f435f82452f222922af0d4db175216949bccafd26f2290aa7acba906f61694a6f85c7148a2bdc9b08b08a9bf2d84a6dc7b1175216945a88825149d4de635496f4a6c30de4b8f95ec904b0fa408e882496c32ea42d2871b09161ce4176876d1606294428083792cb6232c3e188bf0cf2530c5b08b2c97530dec5d485bb0b9a172c9b097c115c54d861bd8ba90b7617342df857d0b4a147c2cc83332d8a2c0458690d917bf177c08e8e68978f1e9c89187aa97530dec9b085d10b8e2ea42d2851f05da1db45e3895f12c62b6456b8adf2c4258f40198add2d2e207c4f883e5177d2f1e5d4837b26c2) (ReplayFast.packedGroup 6 0x381448682032d3e134c02686bf122245fc485498b89a6011c652825704be309435b945a921b011c652804b1c0a0aa470d829100ae016402d805f1316440c6fb890d04ae44f471e81cd839a0c54694513d921a134c1418c2504ae243e0238ca5009638141548e1b0522001c02e8818921b012c702898b220637dc0238ca5056a39241548e1b121a097412d8c251c7a63440b88dcf030637aa486c98b008e32940258e05056a134c3488e5712162434c6989110f5e1d24487913d0cc239d2c69c04b009a45fa4c5ce57009638143278e75008e32941548e1b13161b845d5c4cd1cc1134e0238ca509a6031c0238ca51cae2eacab48047194a134c07380e91cc201fc0258e051cae070c103864f31aa39d2269c047194a395c5d598d309a6446237cc6f90dc2386ac6ace1b0dc2262ac69c047194a012c7028e5717560ac4ab454b985520b8237cc04b1c0a011c65282a9044e1be2a21d4b92886558ac68c25b02de38f2c67ca2f319b0fc450d58cb82ea05dc14180bcb1931d2c8f158c7a76e2af2c62c45b2939630e06e81aeb1834f7cad658bf88ae4742c5ec45b23a1567608a87e52b39624e0739892b17703f43e758b9846e460ac5bc54f0b0562d624b949eb167118c27588790b0538ee0d78e3b059d62c62a78360b15f61a457558ad893e2b6ac55c093013605eac54c7db0151629e0a780f32bb92f3e0998bceb14b051c0da58a3878e1e12c50c14727a515be02880550add2e165c28b450b922e42c4fc0870b3d627631f8abcb137160cc038586b133023c06c80a8b12f0aec201589591961d6ac28c7fb10061f9409e821b06266144086589385564b12c48c25b2a95623e24f80acb10f03f4c4357eb88c65faac46c04b042e1f22c45c14f23e5622600880a8a4db03ec93655478556551ac43c13b0219621610a833d03e1620e0278053058145e637291793069620608a804d08b64cbac3fc08f10314d3e0ad85db0b864d3ac3ed871164d61ee11795c491af235c2c4587984665932c3bd6ff165561d65968b95abde2b123ebc7d717292e2615d84088faf2e242e187d697132e242e78b42b0e70374bf75871945e0b14501586f8da2113c906586d8a16162c8ce50db8a161cac86d568981e25a22907c477241d45fe8ef917f29b561ae76d8c3b04ba3bfac34cbaf1629619e51182c513ed61967a7908d0bee427ac31cfd51eea097463658618d222e8ac2fc5fb210d617623a95e4aa431ccc2ec85bf0e36601c97b9520b0b7601c3af45af8bb616bac2cc6af0e321984a839284b09f1c04382984eab471a44ad155158e3254523cfc48f0f3d615e36a848509bd39162e18e45251b46143e1928d0dde5ffac2ac6cf0e8e5beac29c46d08ee1352acbc0432b2d614600a81d0b09f014402a8572b09b0b9c1bc8522ac931c34b24584b89e612f2c24c75105fa1c52c23cfb3157d61160b385bd15f95f2e2a5854f1ced259e4b389690111573e02a95cead93059c85e50218a265f2a6c5d0211b1614a481950ffad9243fac21c4f30c255ffe2e49284a6d3032c962936899e70604679479f8daa137a1d3c5e30a0a5ffc9d983a711d61a1c3cf5841890a5c12c1fd19122fe2372c1ec73d0bd21e7ab87c6f10efd12563968773092a5c3ac1dc5010e7a5d7ac1cc73b0f3d556eaad817491cf1ac447352ff8d9e43de100920c8f8f140c97f46f981ce0b82379c7c7074912ae37c86ed0de61bec87b44a5895619f425256f78d5e1724b7b51cfa39e06baa17c3df2ee51e663cc98390de250bac1cd1710dd61e62c1bc3eb2a4960d6354877eb06717243c258318d6a1ef2c17c72d29ae08141148328b05b0c0412883be86571cb4197832b045e4ceab6bce41030e33c2a18c4310a814d2e3c4934b0dc942fe28285e30e7a42fa7c1c3f31f054c5e98b85aea6ff1dccb6b4b93a6fe5f84a18877e9707601c5c98577170560ae396804306595bfe5b08a92ac671cb403c804300ee58ca8c5c4852315407eb7f8a8a8b53479c2d44d899b1214ac80f521399da38bc0c38f1095a32b445464aad955a2ada568c37b157d2ab61bd8a8490372ab41bd8ad0900b2b0c1bd8a90839b0864167881b100a1f3400581cc9e57012c9094cc5998a3caac14c40116cd609e0ad939b0dfa16b2c12c50502b616ca902c7372409608e1e38a02b0431b2c32052d38e6e4b4ac0fc3ef07ea29f2c0ec3f7150d606e13380d904c56026c04860b0c1a3d4ac04d0910c1e3cf297bd1a725ed601e2be8baeafeb112426a57f18aea138430e57ef828206bc8e78382afcf0b34165955cafbb413c0c68d0eafb345ac3ce53f78aee4fda8b0c3c722c15f3611f83f107455ebe537844f26124fcc0929196a82b1e743cd868728295ea6040808503695e36280978caf372024a1457918e0a1c042b947f181f604cc3f8578d8aee14b2bc5c2c909ce1b9a5ebc73f17ad5da639e9768af131b143ce42a184760b14150525d8bca4972a5fd79b297d5e0639f9160a177469c87590baaeeb178445757518d5252faa87c6d12a1d5d06b339735a2b2523ab8fd781280d4c9e2e393268a6700ec01f8532ae3352fc2ed979aae2311242b957038d3a1eba961d2c3291d4b3e39a92cf11b95bfe1bd8abcaa2b1cd435486612a29542635486432a121df2b7ac43d0cc2231ab74c3f714fd508639994212f855b9653d85c71611))))) (q (q (q (ReplayFast.packedGroup 6 0x26fa03bc95f0a7e01dc03a807900f6259c4c486c50e3e174498989409293173c272908c8a7f381402080453096011429f872b13121b1402189ad0e32269432f8df2926f0f0400d8075008201e40bd82e102ce5a845a5453f8e562624362853f12f624da4a2c73d0bba547249bc96d134e25ca3ccc3c70f3124be00d898f122e2544399924b07de2404bb388eb21924ebc49383dd096d248e00d891692431cb49214907ae6a229a47ac8af11bb45acbe846578d8a0fdc98945238e7e45821cac043008a1adc31d43498d8a1b9218cc8a92caa1b9a02bc7c320bd00de0248bce803700dc49088d92162237c447882911ba015c00d89af131e1c644838043008a23d431c86370e021c143488349124e248446f888f00ae006c4d7898f0e321ccc18c89a90ebd0c664d789e30792015c03c8077006e0e5449088df0036263c38c87330ed201144a0882106f20b9c29183190a522f021a4c733128a26ec49789bd0cae0de417397c303da1d7c1a48575022e15342b689b291eb248446f888f135e263c38c801b0e66197c3ae80571352249c01bc92111be223c47088a900ae26bc4f186b10036263c38c8733120e010c022807900f60c1c39691370c72197c33a875d0eb60dd42ba982b0e2600dc4ab85792a02256201bc145006e122c4a288f5129215fc36297e70dc924864d789e30d62263c38c89d491bb015c4d789e30d62006c4c787190e66241c3b480430c3e24dc47788ed11d6229444787c3218e1df43bf83c1124623743ae875b06ea0c9c490892f066a57ea49bc9af13c61ac44c78719126e27563bf83c113aa26bc4f1905fa18e249a49bc01b135e263c02b89e30e66241c3b488df1246237c44788e1114a006c4d7898f2322015c38c87330eba237419c89409247187c02180450cbe198431c872d129226f449b83c93099015e49188d92162015a491c9af13c61ac44c787190efe0f045dd84b71245015e03c807700ea01ec02b801b131e5f0c4c449e392022624121801b135e263c38c80410086011436286a90d720a24aa282c3078260d447088a90dca197c31b49d38d8a1aa4a8e49af89a6265a4d4c3791281262e305905e920f3814483898b135d248e863877f078e248a4c5c4d3003626a44c5896d0bc649ec4cb453f808a142c2c5853e935f43c44b949a99316381400d8045120e2734269872b13c61504591850d0d8a274c4d3c47f0b924b524c5ce05008201144c5984b1359262e702801b008601144c584d31be61cac4d7865f13521c6436289a58e66011429d89070a8215d44d2850d0eb649e44d3431786f20b9c18b513785ea58ca880d3db05f64694101874f21d1439637a88ae9c0b1cac7024f0189ca541a766d0d113a5395ea6885409c0b01dc022807b1c0a48ea485c4850985006e485801b133d38162858e049c7b15ec39b875e9c0b167c29d49c9a1ca4a424bdc045247100763548782803701dc03a8041003a006c0228e0512f617ac4cb81b50e4e05d40be854107b62716286816892f738144e280450a76007400d897b132e2f7c4e481691c7a5c2a702c9c5008a14ec020801d003638144bd89c91c7a05d4727d0f102d138f6307969f178d38162f58777008a14ec03b807b1392167cb4f87bd2f0937de8f0868d304d2eae0cd81931bd5276666681971925275625b961893a33b3418a8f00939f1c4c2a049c9a72e271602289b18e0226ae3858540921b39fc9f68dde9217267c4c7890b121a25441bd969f128124463bb87bc921f1cd43309226921b01ec03b807900ea259a485c90d133e0f64485807900ee0ffc126807500f6207c88082e32ca524368d8899e92171d2c17d8bbb07fe01dc00e807907aa0e641b695df025124269619192839b0ba439185d10d5e243a02fc7510e5a0bcc9bf405780be123c903890d00be008cac380570112242c48481cc921b015c044805f121a262cb4f89b10bd224444d2498b80820114c2549098bd2123c36c85b91f6605544ac83f1131624244d584d3139d26ae2e897ac9317090c35c91369223434402f490d921a0732487c3c52fae0e82486c5e90bc243444e4490bad3e015c044805f091e43c44e285e9240e26ca483c04525351be6354919489a71c9498d44b987e20ba41e297e0896f1cb4179977a839b5a7c4cf405f80ae0224b4f89730bce267a02bd69f00a2013c02a90a900ae43b424784850d2a27542f285db13a227642b587510ae6613c2c593052c8d017602980510e261c2c1b9405b80a6013c351869b0581015e02a90a9009e0144876848f090a1a5402b87510ae6142c982984f2c8d015e2f485e7138d002626986b7008e329472b8bab001239d437c805c8013016c02b8c250012134c0238ca50096381411586250c4e393c6fb849d120e09749fc8e1a80bb015c61289ab093e39ba02dc6b909a5015e0238ca52a920026004805f1849002602d825700ae24341998047194a012c70282a91c36002402e825d1bee54fc18383231c5652b4694405f80b6095c02b8047194a134c02c805f00ba516c25b8171097239847378deb1a52393c2fe852b2af1016e02b84d3008e32944878c2501c6024c141890b0179015e0258e05008e32941548e1b0522001c02e8e3d1316015c40c8c2480af012c7028047194a0aa470d898b0522134c02b805900b6017c485945b050207346fb490b8096) (q (ReplayFast.packedGroup 6 0x5a9c9804f33aa463ccc2fc8f30aa4717ec2ff906c9edf12d405a93cc894b00e401f84a489531abc2544f599ef63dbc31f8f588a631c7c2e3853110d25f42a90cc2918e2153c633551f845e0e3a24ac5190929204e4098266a33317a408e91990bd243ea254c039007e11fc2e484a8894b139425245318a0614c2a8dcab3078a28faa87c22f281154269169898aa07552c18a88070fd20432907c213067a0c44a56401b8036483a24ac01b092953ee00d95cea9ef006cbd754ed8036547a856c01b21590a3600d828ca30f006c8c354038036500a9e6c01b2799539600d96d2a4c7006c93154cb80365cb2a64c01b2de1529e00d96ec889b006c22650d38036434a27cc01b09f1526e00d96cea907006ca4d546180365552a27c01b2c41510e00d9614a433006c90c51fd803647f2a07c01b281d510600d9440a1f3006c87c50ab803642aa329c01b0ca5192e00d864a9273006c49c530f80364c3a986c01b26194fc600d93f0a70f006c9c35261803649828edc01b23b5497e00d925e8837006c20d48c5803623128cbc01b232d121e00d848685bf006c16f512580364492889c01b222500d600d80348113006c0444fc1827262c2623cc4700ee3f3c24e8fc080ef128403b4c47989a312424d8c469f0b084c10f8f84a7f3097479553ed98ba09747b453e5b00a417e82f88c8a75f1dc4bc35353857e55aa99bc70b0e1e1c1488a49bf87a64c4417a87750e5a26fc39780750a7a1c5411783552b894c9ebec9834a6371b5c3678206a3db006c23b91eca47b48f40cf818d1bdd4c6625a81e52aed4c4e09c854f31654c1e2f595209fef1aac7fb49e3809a278a3e3c76b0f8d25ce0a68972874f1cf41d352d58e265922795c03d1e554b0e362933691171c7c4454941809a2502449c5c111254aa61fc98cca5371ac4c5152798bca4d4a925c7192a11490e38f93269a031774680510b8e5a442a086c133021926960c889a4a4771154ae040a589220292022c46d008944061fd9100a4730844ae842ff85fe5c72917c72d2e6d48763969318a4371cb4a6451bb8e5a5392194c72d06510cbe396832e80130124004519b87da5ef28bfc72d2cd1458636c96a4a28b1cd48a2513d8e3e583a89bc74d2a1d44263969108a1bf1c84a27505f8e3a53b282dc3dd064d3efe1ee95329d9b1ccca4140038272000a702c5d92a3534062e69306979f006c23d82352439043607d810c97830d5c96049e381be62fa4eac9d51e4e3d4c0d28cd093ab275482b818d1a2d27560c8818f19e927363e190c905d2530c33f839e937f006c27d83d30e5a058c86f81dd05bd26f61b9836b020a58aa4ddc6bb225d26be4d78174936f39cc68981871e9d26ce73981931a2526be036802107c202f226cc6910d2a13624d6c52b01f604cca5349a9828605043af49a79a02061c72f49a5809e01440c681891949267e2fc8f3c932f13cc94984d7166e51e24c7d75122d6587a4c4c35f0e29260e0809503258925ee0dc944287cf006c02a919707cd0cb6396832c92e734340da496d86a60e424b3c0e52209257e00d914f23752546179895092b3097cc4c4957803656aa4a8c7512771250622d8900884b103c22a8424927f103c295959a926f00e406787c092631dd417a9522925f020403f8674924f006c852864a924706c40ba48db8e321c8446d492188ba119482d491d829615742cf491b807600e46054917ab160ad48764915911e20a439c8379300a0d1432f969a922711c429d489389ca4a442eb91a711265fca480c03d27c916c639694fa89bb05b40a38101024e6284a97809b177643440b440a5849e032405244d3907a47ac44488e50b6219f43c144bf849a0ae21f3d5db08a2191c26d40578036014490d40458ac224c4018845080871c7c2e392a92ca1006e02b895100360114996804312010c668f390b68087010c4d783c7124626bc00d872d131e1c644c4877f0d8e0b1418c88e08087006c02180450d4e137202bc9210035010635184be803f1c84be8401b80ae267c00d8917003e262416282c3124e134c0208043132e240435482852f260f644a8407b8d525e4a03cc6a907ce581200fc989135e01ec493801b131e245c35483e50e42006c00f80790d8e58144a883fd040a25041bc87392c8253dc4c1865f2d6501ee021804500f201ec5b387010e8e19d431c48fd8bca49ea29fc5050b61148e046922e896f3edc62982611ec10e5634887a680af134c02b43199152010c02296950c721a9cb134077893e3efa03ac72d21bd015e4cb892306320e5402b83d5096d015e03b89890d8a01d416286a90082011425e84e10dce015c45a407580ee0e5403a8900872b0c6403b8395125d0c6603b8395131224dc29f852324960b1418c893e8a4714fc49b8077072a006c48a8523122514fe49b853f00ee0e5400d804512ae246c48a891311fa0bb439f83eb2996587448e4957928201dc1ca89890d8a010402183f50632518416183c1050a240249bc07700ea24dc48043958e2e0e5249bc98912460b144a0831980ee262435486c5008201148cd831911dd01d600d80750082010c03c86bf048e0b84144407792460fe429f89890d521b144ab807712be25644df8733088e4bac47583c10f8612dcbff8937136d25664af8989291e236485884472f1245cc39e89cd0bce3b324abc7190e3e) (ReplayFast.packedGroup 6 0x635ac6ec14731b6049c1ef921ab1b7051c09698012f41636672598b120b1635e3968bcd1fe238b40a398d131ab101c09681270e9252d2c68c72d12a20d94bec58bf85863df4183851f07ca52ac71698bf31a2634e3a582f306d563460a398a3203563363ec87e7022562fe80d98b18f6a1eec1ef980124365462a55c13d29560452c51c72d024e04b417c851130024ebc3dd58899a9e00dc6f6556788da15840a5859e8f6f1dc43b787b6a8ff126cab34fafa8fe426c2fc909e9eff09d4b464ee3809a012c7714f7d9efe3df411082131f0d3df67bf8f7d042e3eba7bfc2150446087c7bf4f899f12084c7d85883854e4f7276fc21704463b7ac37cee7042a3c3ab1dc3532c75213622e808d1099616e1b880bca8eb51d4212584d829653eab83c2232e0d4ba6a7d847b25d1498e17d9262b0973eb480286e1202d466639e9198b07715ec93c53078a064c1a9c5c30325a928561fc83f714294bc628192f0939b17649c589cc86fb0df41a381390ebd60e630f866127c94fb62188034994b371c73f818719612436486819903060654649490d921a06040bf8c9c931315744c44bab93b22eac0bf8185194927669f68bab13b14fb66558dbd03423a1267bc135026634fa24ec49f093a33da832c4e513e1226e44d80a898eb04f43e74c63a7da419463a849b18c5419624e849f20c94fb68318c6d09424232728c21b043e3d82621ce730a56394225bc4b718864fb2c15cc8f1a72064c69657498b7e5d229c6c5c1271922ae12088aaaed74bccbb5442d885a00d2c13c4310c715c3e23884fc86330c641d2541d878e08fc358970f073d4d060ad91a721d64d048594a0f8e8a14142e48a0e89471aac454885709465074371581f958622e454854e38e5a1d3ca7153cf8c2e184c4abc14d01e6255a9d5c5050bca16b2953c24322fb1ae4352479d8bce45f42e3850321ae4eac47588d90f3a469c9e7517d8bce140c2e3931507ee0fc41fc97552ed24eac39d88d9234e45f40aa8a2b151e4f6c55e91a5156d45662e3970922b24a9a3ccc23f0f315ff636294fd847e0f1ca7e57f387a62eea42ec04f0035216eb4f87ba909308b413982e283a704343f487db100e07540e980633111000624d845d01b613ac42e885b1092487c0009582afdb09bcbf3c1bf03d55f8609f8143028a3502bedc02901950af604d80a1057945560a5822906ae53ec10491551c6a1952a28c03b28a158ae080962aafb352d4a8c579f8ece5e7a5d5c18117555f5e6568e7b030e3702873c5772c3e177487357818bc6229a927c02b2f0132de08b924f02fe061c65b57bd827a050468e4e8d9d4e34d41898e8c8b13118c2c457af81ce02225bccb79182603646b54b7981b603846064b6396f22d8abc3c05100a60da2bc0c02906095d262ed815b2e924e6abbdc05304560222bb7c23f2fb55d9e27b84f501115cde34a8691009e015426f5215a42a42428e7c2230282473c1c4573585da08fc862572d9d423aec3708ec696f317842ef85db16f15c7634b869131050d1639f8344ae1704f40a28daaade3373c0c38cb8addb0acc26486a4ada71c841e29780ad9f1784bc4467787e217840ad8676ad4b39949fa8f40ad4339dca059018a61b1cb41eb97728c834c349a245478e6e228c44793a90c82151c3ad569b8e36616a944d80725112206440927491571b1c45543938d5a1dac11d86c7058a1b9c45a91852fda0e4ab4ac5cb2dbd59a639182e930754ce60429338acc308c411b832ca9d31abca74929091bb2374b0f565589ca2b62986c3d526195926bfe853cac83590457496458b922b52b20c5c70ba22b62b19c32303d557d612295f4ac4f1d443a791a0850b08cc1178284ac4312d421d561d807203648e85619827211642a7989a89331aac45484990d1d408606d95ac939b1ccc2ec879693530f144e645138a2616f42b4902089db037c3af875b135213b2979c6850d024bcaad9d81f14260fac50d484dab661274426561595be0b1450e560f80a606f4a2752f19162176497855fb91621764bb753d18bb222c43cd879d11124f42ae0c2f306514fbe1f793ee9163176447893d72b822c743ce86cd0f361cf44588a2b151e469457f46fd8dfa0e82ae0c6c9307156aeafd95c10bb656ac3a58b1f0f62478aafdc5db2b562c42ae0c5db2b562c743a591e30e3217943bb85db2b561ef4ae095fb15f65a7cb9f87770f7a2af458d8a270d520fb4b029801149157ee2ed95ab15d95706b4f85c71636289cbe886d511b254a48d390eb157a5d0c9e08add078e2d944fd55abab561794ae055cf828a5572ae0d5c130aa4c0c40f95cf07ca1b3ca94969f14422adc57e8aff02b61aa438c9605148646ec27f951715ae1214b3a954909e657caa8bc47f2ffe1724a8b55d18362054aae7d86f089e15a428b820106c615ac8cb860b26115706b4f95c0ab574c0cb4f85e52b561ec4ae0d4f715f156ae98186cf103e0f94a94969f145a2c5c5618b0114f6056c2b4850b27062ca45798ae30e364592acdc375227555deb228368aaab026405e54f78e9e1b44b7d986f089e4edc10085690e1e4984248930909be03a488c86b7291915a69db986f04560804227874f0da25beca7b856914de04940a591970036137a00cc04b003248e2aa2c3d305ea4e52326c64d220554ce16296608a131dac28455238176))) (q (ReplayFast.packedGroup 6 0x4dc10f82cf07ba0f7c106872f060e147c2f5882d06ce353ca55945706660cec19b87e30fd63c943f08831071220bc7438403056a064c667482f86660f040aa816f187220bca6b92671c0e3b62417cf2505220ad4a1b8cce86cf147c183820d122217ac4168137043e0b3c1ee83df0e5e0374c6197ef0ff61ff4199833b066e1f9441781150712364c62f8d3708060ad41b34c5f9b260f040aa816f1832317ca6b92671ab2381e354871904ba4b844f74c5f856a2e7e0c38c8c9223087c16783df041a0c1c28f8911173e52ac19987bd1eaa0f7c3de8e7918be3b1c0c290a298bf554c8cf8c578a164d125cfc20d059e24441ef87bd1b752e6607784fc922317ac10f83070a3e244409e94ab022a0ccc3f287fb318637b4460d80111812446c0085eb043e0c1c6958d4f01ba5fbc19988c1a66e4d349a2436783023232167c20d267a486c38982f3059e3c3c1908e2d0316405a167d33d041a0c1c28f82cf06ce20b42f588c0905b04dc10f882d2956515c19e87e51dce1fecc6148c1826e087c389872d060e147c0be8541044a2644460803b2956515c19e87e91dce3e544f18f989183353c6d38db30bfa20b610f8d611a9e0cf4c394367841a0d9c0bb4383867252aa1b3c20d02fa0c1c10f820d06ce04f428f81150fca1fec3f4803b267a0bcc389872d268a1504112955307050f363de87bb2b0a42ba1c1cded1cb203744f181af1cc617ac4c8422580aa08921b3d33d05e61c4c90d8d2b064348a49a242cf841a4cf4179870d064e014c8a991030caa08960be81770e261cb404a854108225102106c3070a3e0b3c029820d1b0208940b8816d18ae3aa480980d901fa023c08987e90fb65504ad6958304ba125c24f8ffb1eca401c0798471011206c427e42259b02014c28f933d064e3fa4386871305e6454c11291030706207432a8e2d18ae097c06c889b0116112ca20420d860e147c106832106660bcc99e816d043e52ac19fcd37032e36da190c51f041a1cbc1678b9f07be05c40b6830706ce0f34a2b87eb10621fa43ed83e507ba0f0409b821f29560e2419f8337064227bcbe4876d0d521c64970877f3132237c5cc88c110590c86183820d0a3e1cbc1678b9f07be05c40b683670e5a244440c882d04ba3dec8818321221a101a488c0530e260cb40de94d7014a0b7a416c17107be31ec40cd1210f790f3610f8c191a6e0f3412e8d5929ae0ad40c98c8c879b023cc5f881886cf0d9ca2b87eb10621fa43ed8137043e52ac1c4833b12223ac462f83cd20a2036412e95ad1ed6127c8819045105a18448fd4b9f859e4cf419380530e26089440e91530e1a440c32a817b0e261c44029872d0a821044a20862f098d20b6a5583892f2e244240ec72d2c9220b21b3d8851b25083610f82cf060e147c106833329560d9a1e6cc5f31323ac21b3c72d173e34ac4a883672fb10836167872f041a0f3440e4bcd984e62646e843cd82da05c41ef851f0e5a0f3409e8307022a1fa43ed8bcd080e636c73c481d8a3e1cb439783cd027a0c1c08a87e9103a00ec10f8053267a0c9c1c18713044a535c71f8291056a329c02380d323a2114ca1a8c27105b57249a243cd973e34ac0a398d4841b087c167882d0a3e04f418381150fd6210c41887e90fb652ac1c483cd07be05c40b68911179a47ec881832d0e1a0bdc3d486d704192f363de9801036218440968e63184e3744ad88e7092235bfc3da83f720b10f36183933d064e0e0c38991031c7e0f348fd91212fd10f360e783cd0eee1ed473c482d9a56364cbf58c8d070605b40cc8d368707051c90d8126859f0b0c7038383059e2f3408b82f312a20dbc99e870b02da4d14754958d032e612a167ce0707063e1c28f8d8105863df44168ff120361cbc20182910a3e3604a2b87e9103a405c167816d032e3aa2167d33d1fd21c4c89082cf036a053c9a242cf819a03ac167825f18ad20b6c068fe9032a05b475443839c0e0e0c07d82c31efa1cbc18394ad06660cec19e8f8f105a3e8c7038e931f150f4648883d09d273e840b681971d253e2e3d2851f1c0e515c3f588430e5e0b0c183933d1f161c4c20191210f7a1ddcb6286bd215e0f4434b825f0576516c62251218c1e4d12416c333080d0e0e4168d611c0e0b0c7be830722420e0c6c9482d9c0e045c179836f267a1d2c1ef87b51b750e0e19e8137060e0e0c416880b0fde1cbcc688dbb316236dac68c01503e262fe1488402b16304dc08f85df0a9a2a243078daca24344846c6816d310b065469b580da8ae1f8c4058343052e07c40ca80111d5205ac62b825f01b2226a890c137067a4484416880b052e621400881951a6e05acc068c189c0f1cbc7038d811a5662fc7038d2b173e6344c6998b11b7562fe0a38d61173e0b0cbf58c8d053262fc6c9812d024e637c20358bf87ca0ce415b8a129c0f62fc199872f0586381c7168f8731ae0a5c1f297eb056e0fa450d57eb828e03940da98010259381ec5f833300760b0c7be872f060e147c09e81150fd61f9442198d931c2637472584031cf2381c02582c3060e1e94bf587bd0eee5b1435e83df215e38fc34b83d10576097ca2d8c26afd7183c3088e6b2fd6398ac70c77106660ce47038147025a049cc6fc74905f24ee2c6cc3330e5e637c19c840731b1637e7d198b11c0d62fe1618f7d0e5e0c1c28f98bf2956) (q (ReplayFast.packedGroup 6 0x2c401851f1b060c1c7889015071217c480c482b8bf60e22401c2cf10050e2609d81152296630a167c72d0016083437082c330020b3c8048bc307124484389870b30964cf4bec816d1c4a065c7514389841a1b840058d790bd60c1c28f8f0724e61fe2167d8010bd61cb4005820d0a3e0b3c308860d17a2360ca3d900f20325f642338e2f01f615348ff42cf8bd6002c183851f071220ac1678f111b061fe609d959c859f002c106838910560b3c1ef85eb060e147c30594c70ff1001e09f8467022a51443f48007315120ae06e80d918611fe611087f9106220ac09d813f1e1120ae01c81150fd21f943ed87fb035e3c24785846723a2001c4cc882b12e920c601c82211afa35ec6a097e108ce630c91587fb000e26644ba921f1057172405547f9981e30c462a84672af10e2616783dd02de0d9c7888eab030233b4279945a86cf0f741ef860b268a1c3c389897906590b3e415817c83a31b841618c6d20622564b96400b859e1fe400583670a3e074409e8307022a1fac41887e90fb6083411086e1071219a448197c10f7a423463680d92c3a001c4be89990b9e02aa481c14f11ff03ac0da42cf8ff2002c28f81d1027a0c1c08a87eb1062083411086e1193a0b3a3fcc00b06ce03cc60a800b06ce03cc481400b86ce147c0e8813d060e04543f6887f0fd21f6c005820d0dc20b0c2f59801036206cc21088ff17da31c48468c6d210e03642ca98090ff205b4b9695932a82169cc31897703ce02223fcc13d04421b84183851f267a0bcc3fc96a498e3147c09e8307022a1fb443f85eb0842600411086e10e5a4484307870f0e1631a4bec80d90ff239725f6c20d03a20d9c47f81b130021b84161817102d64cf490d871305e604ac890972d1cca065c84848ff8a3e04f418381150fda21fc2f5842130021cb411086110c1a2fb4a3d93452fb21c4c736933d02e231c406c87f886cf002c10688ff06ce36026c9c7ff02f936068878d378ffe5fa264ed3450e261ef41ef933c86cf23fc0e8800b041a0d9c1ef8c9d02ea34dc06c87bd187534de183813d0a3e04543f588311a6e147c18382210f7a04f4a5587f90666554c6f74d3784421ef47a48759071132764c880ef0a76305623b8985a50613f247fc51f03a204f418381150fda211443f87e90fb6002c10682210dc217acc00842111fe3ce48878f3b0b2e602460a83df18be1ed40ba8c3301b2261429a91331e5258740039582930b036428f813d060e088437091bb1302261260ac6e10a3e4cf490d81771e2a3054179812b295203340698de506760cf46638f212b9a3b9262fc3dd02de3a042d385d3092e516c0cd8cc6982b04f411086e1060e147c99e921b05e604ac4c2c7f91bc923fe28f81d1027a0c1c08a87ed10fe08342f584213002002c11086e111fe05d44c29345186a036409e94ab0ff20ccc99b8de6930b147c11085970c1630ec06c813d29561fe41998def1303040409548ff8bd6147c18381150fda2114110882b07be0f740b788ff0e1e1c4c19689791e9e3d24744853501fa602479785a708c2174c24b945b03f6334406987ce92f303bc305853b096a18bc3da89118daa555247fc72d268a150430584b51ea63a24a2d819b19a120ae396933d02ee1c4c04a854110270e1c64d41d183a2083437088ff07be204c3de8da89027204c0e880f31056142cac689038a764a0cb8748ff9026074410686e1105a5fa46d4482da67a1c4c415d4cf2689204e0e8800b041a35443708d4910070d9c3ffc3df0f79195617c872d0a8212cc26391da86cf4cf4389882e83a3002c10686e1060e147c2f581d1035306a46a58daf0c2236820e8c22108ce1d648e541a9835218343078da8835335243058d508017083411086dd0e5e0c1c28f80dd028206a41e083df07ba002c01d811529561fac3f2883107121d5433487c912a62664bc18902801706a4183820d04420374397800b06ce0f7c3de8db50be236e2005c3dd07be0f040a080dd0356088436e83070a3e17ac8e798c30eaa19a43fd87fd0ffe55e4401865502ea029c409890100160742409c82b0f9a254c4cc8813120520ae4a7899511fe204e3bf823f102519560a085eb31861fec90f87ff01ba473c334875904425fbc1e086e102aa05bc1a5961d1222001c4a9899904b202ac17683188697306c609860b182906a60a080dd041a0884183851f267a0c9c0d48049069619543fcc115006e1fac33495ca8cab1b84416434b85e61c340a081ab060e17ac8e782250cc219a491589810caa454c32d41a9835606a40bb42cfa4d60e220d4d33d05e61c4c38682e52436050406e81ab041a0884370872f060e147c0aa82cf00760454a5587e90fd61f9441887fb071206bc33087390cd262348e8804d008e0c844bc83e5069620ac3fc81a90be2089472a4979808e254c4c281cf07d21b3c32a8c9d099a390a488c0390282037411091cf318619a43fd922b243e001c05442cf841a1b8490d933d0e260bcc167882d81ba0884183882d06cd20be396817d13221502416d33d0e2606ac396817d0a8226446d185f11b490d9e0a0897d239e25e4334922a859f60049a28597025634b43058d24841b083416783671e1e037428f8d8102760c1c08a87e50ff606bc2f583df0f7a406a1b3c911059e0f7c1068367105a1ef47aa482d83161ef485143679222) (ReplayFast.packedGroup 6 0x147c30881a9043a20043f487db0cc60364166952113e9198e1108471224a142cabf865b0a2235ec161872d0a3e0c84331804f01120e2c5e38407099e18d434b81c905720b7c04580a9058a09747ac8a2690030454086813f1cd9198ead18634864330a47038c66843b11c489285110a1635ec183851f0a461fa4403821d01b20b3462093fb1889087628f83070a2211c42858d7b0a461fa43ed803b0e5a17ac892957f043a013c044820f064218d434b81c905be022c054825d1ef50c866138c6f18ca0c846cd421d8a461fa4403821d04320754a14825d1889148e08a810d027e39aa190cc6f08b2319210eccd31bf2064c74741a9843a26140d48d2d1ab6306c6b1813901b24fe210ecd2b1b5a30646ac8d611b3a04e406c825d08b23caa02cc00b041a0c8c1ef82c3060e01643de821d1aa2148c1908def1db630ecc3581d2843b002c02c820d07be08740a884770f7a0c8c183851f01ba0c842918801007604ec08a87e90cc603a442e84cd123a083c401907d0316396a331c51f10020c1c09d81150fd200ec291832101ba002c02c820d07be087423b87bd06460f741618d27044207ec8e886690cc630540a8859f2cf24edc4a88b9b14192476183813b022a1fa43ed84fd092e31ec7bd825d27392006190800b00b208341ef821d02a211dc3de831d07aa1cb461a885d0716167c28593af080e36540c48d2c8a47002c02c821d02a211dc39689911cad0c860058059041a0f7c10e87bd0a460c84400491b91aa4d32190c15108ee21741c5891d02ea0404190480182ea1966b4389d48a4711dc3968991123a150210ec0590016083419183070696196406680e910022e7c10e851f1839087648d8d1d1a76352c6058d4f1902012410e825d08ce04e42914bc39b022eac0c58dd0973f147c5cf8307027604543f4803b1002196407480cd041a01641ef8389178608846388c591942062c6854bc38f7a349a5cfc00b041a0c8c4008059069619640748b9f04422f0c06683df060e1ef460d8daf1ab607ec01c846704ba514a400c0590696200400549138286119c9164801a68a05d4285962a8cb3244c0058059041a0d2c32c94c706460f541ef872d060e147c27e853d28f614ec0ba84b30f7a20045f68bd1022a1fa45fc8f491bde3b6c61d80d92ab12fe661c80d91c592fb638787bd0a22147cb1e8307027604543f480dd00761cb46938bed099650b2400cd51191230d232cc91302921cb402b853d071605d428589808697264429d40598016083419183dd09c20c1c28f980109ee13cc27a80590aea182c0a8912517f2346c1a588011d4613342678d9f0cb2036416689fb13fe198461c48018bd6147c1c4434b89c235441a580dd099a2e7c60d8d2d191e356c6b1813504ba0a644004d1b8c1613cc2f583dd060e05bca2d8d1b1af93a8ec048def1a5306846684c359a5a061c6474bf9859e35ec0ba80290179016627a90f109ee60042f5800b041a0c8c1ea83070a3e4d142888e931d4605d46448bf900760e2460e806300b130765e881150fd2201c7168221183a00dc2338c35001e3b5a60ecc1d1baa09740ea4bf997f2246c69d8d1d1a96302c6a7821d04ba0754024846702720364a064c898a2258f25fccbc301ba17ac5cf82211a5201246128c8917f2322c23380390a9a0d82694cd29031e31f25cfcb9f1a553a8e005980109ee13d49a285111d26083427985eb07ba0c1c28f816f28b631fc68dc38913b131fe63f8bab1a5d31fe68d817f184a31fa68dcc7d0302346a749c1491af5395607d811e9c5b3b646f68c390432097492a80369b3f44ac6cf8f371bde381e22d80369b3f44acc448ed918723b9c0dc93e08697354406e8dbb1b3e34b46ad834b1ac6116c09a93f89bcf00e46cdc0491f810b3e0a482ce9b032eac7614d7d9aa234b40bf8d389af7015c1c5812a9a4f39e40c38d1897db08840fd880323a2119c83b405980ca01645f64c7188ce17d400491d098b3011c0c7818723a2119c7344c55831e061c73a4c31a88200d40de832e984b063c0c38d28981f02340c7818718492fb65e881150fd24744b0e80d317f92f4609f81331bcd2f0e09a81431a4d2616233845b1b3525e68948f471e6a1164c44420d80160834079910500160834417817b08c203cc0a698010c1a6284a3d93450a761c4c238832f224a08bcabf80890cb6013c4bc897d930e19844c94979a14639e40d08d18905f03cc0a6882f08ee18344c2482fa68a14ec3898471065e08bc1c38813ab0e326a230c0f30e5a184423089792e1d1186308853b0a8211dc2859472841b05f4077808f08ee2614005820d011e05440be80ef08ee05dc04a851f0bd66004167882f12fa08840a880ef08ee449418383891e3e3ba46f794570fd2201c230803701a60b34668954b10ba08bc76d446188c2204c797497d860e147c1c48f54905f002c0bb817d01de023c23b815130020b3c1068d511b72062c69642cf80ae0e2c4c0420d811e054423b860b29a220ba047c17d02ee02549a2853b0e264e5464d400b8016083437082cf011e40243ff808f0016083437082cf2fd24022401c04d3179023e167800b060e147c40180f312fa360c80a882d02e205b462c8eab01b203f404781130fd21f6c0559583092e5c3c7fe497d900603cc1678c9d2ad625e6b6287bc906327e41628a249007)))) (q (q (ReplayFast.packedGroup 6 0x51ec29d90850a161f7c01b82131f32218621b91248fbf114c22c91252afe41c2331c049029a0b2c12d91d11ee6114c1179425009e064c682442981d610a430798a4885305349a280ad8a22142c09440618016047c0a680590a3e05b40b58061015a1b841108da918da2f8c81880d904be022c73280371136114c22d808d20e6003c68380551eea0394117808881176284080808a815b0c1c28f8c7b1b76036484990a120822fdc24f825f015a1f643f3810d022639e407c98a1011725440934061823e05b43ee866308521b8408f800b029a150c0b5816d00b20c1c28f94c7268a51ec29d850f0a22142c045806101a6036416681151802316c3f598ab108605a41cd83ca8117088418387df000e515c01b87e908ce116c3ed8c6920d602a402a957f011630c2003ce5d000e308a3efc2210fbe00dc233902904be31a23efcc2304be38da331c42904421b8408f800b029a150c0b5816d00b20b0c6c38c1304be198c3eec60f2fd1198e0b58c13007234945bc816d0a3e4d14a3d853b1b42143c288850b08ce37143ec80a90116023448e8c872afe26142f589668853047c005814d0a8605ac0b680590a3e1f7421486630c1e1ef4b6286bd0fbe03844158037059641944fc482b89c613a456d47df9c7e39c4613849f04be27c2331c00b00b2047c21487dd029a150c0b5816d060e147c9a285230a1e14443f487db0cc6012407d87df10c231cc63785f910552186070889b015a022c24f84e3123a00dc1098f9e905703ec637846323fe153463b47df81c20b2caba8c6f04be40da331c0e11c7e309c12f8b9e8a876284331850b0ede2062214c7dd02d605b40a6872d060e147c5f08c6b205e422c33180d904be398ca2b889b0fd2022c008808d0fb6201c2a18d05015a3dcc02780e5094208bc044906108a6592421480370a2230c41098f988fbb05ac0b682c3060e2de460c8db31b1a369c12f849f015a1f743ef884310c220ac1e8c60f07a120ae6d98dad08c617e42754663b1422544c51411f80b2047c88883070a3e198c41586e1211a17c4848482ba12617f48504663a222198c37083891b51198e88883891b75047e08f8175023e20ac02c851f0cc626ac5d986e11a923794a2b87ed108a25e428f85eb02ee602462f8f3a976726ac331811f1bda3a1c0cb8f509357198c08f882b0016054402c872d060e147c0bb83df07ba0c743de87b50bd660042ca89ab0dc20e24506cd2502fe34ca4d5c7711786038ca2d9125132e5acc93291a11355198e08f800b02ee0f7c18e87bd0f6a1dc41a743578ee204a43d194b4869f600439688c128160d5c1ad89bd069d047e41580590016147c08f8bb3141a0c1c0be83230cc61b841108c331a92379476a80d9001e00da506c0591056047c5d9851f141a0c1c0be83df0f7a17ac1c486e117a12ece0be83df079a1ef2506c11f10560c1c28f817d07be1ef42f598012ae20e245064b9f984e623c738455fa11e062c731411f82de5fa400580591056047c2af86e102de0544c00859530122e7c6f281a1198e013c071808921e208bc2d880752f292e964b595c4973f55c4415455f82de157c6f697e90a3e353ca2b87e9100e05bc78e81510b2a3d440d08ccf009e038c0449125045e3b9cc488ed892d708bc197455f976605441e6855f12a2554a2afc10113020d6c5fc43cdb00255c2112d5db09ad047e0b7882b0016054402c83070a3e03741e686e1044225ac5e8813b182a04543f187ef173e157c07d803708a6167c2a2818b023e0cccc3d832f044a41ba2afcba51ca60894236859f0abe4ee25e8cd2503163692192c72d02de1e8ca2c83250a1a590cbca496b8dc2037402c800b060e147c5e8813b182a25ac08a95670fca41b483787fb0be206ba5e8d6870dc236940c88d90879b0254415800b060e147c1e68a0d173e1ef43db96c50d7a02f415f89512cf12e7e2f58388941b34ac0c58db6879b02540b7968712d61ef4b6286bd017a0afc2b183cc92d76004b1546638cc638b46a7482b80b20c1c28f896b222220ac6058dba92d725ac0be83df17da1ef24b5c05905860c1c28f896b141a4444b968b9f01ba1b841108da9210e00ec09d988708ce1f94c5d988d03f63e6c0c19549056a411a5cfd1111b760e240c2921490571b846d4908710564232506c96b17da25e63ff817692d70164183851f02de02549a2947b0a76143c288850b123a55fc4b586e112f244446d48c1520e525e64b586e1268a142ca3d853b2afe196c2888bed00b2002c183851f17f22f445068979182a37947728b9f1e71305601d822101ba04ecc4049799e6641aa4b5c059060e147c4b58dbb181644424b5c0590cc64d14285947b0a7655fc2888bed00160c1c28f8bf912f225ac605c389181617f42ff90969817422c2fd908492d7369c6d985fd12d52fe6b1d83cc97db016430a4985930a2de46098da11a4a379c6cc41a9829206a2506c38914192f466af8da11a4a36645cfc54f0c7e2bea506cde51e6244fc79c80fb0a9e47fa4b5cda71a5636b46b08d9d08c6084c2a7896b1b3524760298c308cc703740708f3e83530d5c09540598016016407981a90c1a44120d4c059001606a4106421d92ce615a106c0f3220906a61068059268a142ca3d853b01e6002c0a68471224a55fc2888d7b02da05c40d5831d06460f541ee84e1060e) (q (ReplayFast.packedGroup 6 0x5fa418cc60f02f9018608f800700c20f7c09c847b0f7a1ed4307877102ea0c64389832d2cc219d431381e130aa1b3c26382de863301841ee83df0586001c09c87bd023e183c0ba886124ce05541e0872f001e0cb41729601113627bc4f889e913fe090418c489b858a585450d8a2b047e0c62430c72d07be1ed43b8872f0dae2184389870b0a1a0cb4313942c90c30f7c3da86d70e5a1dc4397800f0a820cb438682f70c4a50b4a2791f10d46496a40ec04f013a06fc16f47df8e264d123eec83124ce1aa43c188e110ae1f7c4f887dd13ed1f7e162961514461f7627295f68b63093c93782ba823f001c396811f046e16c41ef8323063a1ffc3da87710f9211eca4581512b8a61543a386cf221a096c8539465015e0d4431d82df0d2e07223e4c77102e20f7411b853b21821b3c4ee86252aaa03bc30a45b1800e047c161839c8a4701b4057842983c20b7a069c0d3198d0f460579440873b0cfc23d948b02a20e7400781e903c21c2c285859f0c16183c0bb809505be01b4b7d925f0d364a521ced7c10e5a0cbc2d890cd0e1a1c4c17b8541103210c40bb8095006a01b4b7d8e3124bd0cfe9a2853b0e2618b4197411f800e047c02c83df07ba04e423d87ff0f6a60042cb833f0462003c33a825b0a1e14440f09855015e00d219fc72d065a1c4c17c82f70a820cfc03680af27d90cfe17c82f70e1a1384003977b04b601c412e945b017a00b41f384d684bb0be438980b523b5096e33a9855011104e600393450a761c4c09c411f800e01841ef811f065a5984007870f027214ec23d87b50cea1b3c0f0862730aa026416f41398c5a0cb208fc00700c2047c0b8816f060e147c38982f905e64d143ff85eb3002165c095813907123a046f281971e7907467c283891e0e3794772833d295504e65068d48823f01a4389832d0c5a14ec088c60b0ffd01a639693450a82182c4c84061800e016699e83270e26003e396800b8c5a1502003c2c3060e147c005805900c2001cb96800f00d21b846d48c6d01fa036408987e90fb60744aa0832330c501a61838c7b1b76036407e81130fd21f6caa0895904ba3dec1919040801f016403082c3000e5cb4005811f029a0c1c28f817101d601a437082211b5200ec07e81130fd2201c0078e650266044409c822f29f641cc40180d31a0e013c4b385952b9104e68188da90e5a0cbc12d8f74822301a4370800700b236a40078e65009200ec08f817104420184161972d00160534183851f268a14ec843871308ce044419780d3045e0f44683400f860e147c03486e1000e01646d4806105865cb407e81130fd2201c08f8171206203ac0058051001e04e4117950f309a20749b6904720e61c2c710839d1f36196cc4e4139a06236a419785b108523dd2034c11f01d605c402c80610586001cb96800b029a0c1c28f8dbb01fa044c3f48807109601a409c909301c2428473c8523045e53ec83f8457127e00dc834821308e60cfa291d0411b761cb41978f7b04b71c4c12d954b2c920cfe8928f9a827301a4183851f00b2001c6dd806105865cb407e81130fd2212c403811f01d605c4005814d00a204e4850833f0a4608bcae4984d08e641fc49f90688a4741046dd832f0b623dec214c2f704b6552c8aa8f9a867f114c22b845d00ae449483f9069045e0e2c2b0957f0b6238d209cc059000e424a034c3070a3e01640038dbb00c20b0cb9680fd02261fb443f811f01d605c4005814d268a14ec389832f045e198c03490932142427483f8e790bf204fc23198b680d3047c007c33f2689001e2148069023e002c0308059060e147c0bd83df0646206419f87df04421b8400381390a46119c634800f1ee1148ea2b87e9100e04cc02480372c3a0b340ea8c3e8273012411082c316f234cc6098da11aae00e4233813904ba5422003c2211a4a308c6fa80d904ba001a214c11f02e21f7408f800b085203ac0b8806904421b84030814d00b2147c9a2853b0e260cbc11786630a4619bc3e4803b0266515c3f4886120d6200c06983d119fd2186a2b87ed10fe04cc23387bd0bd6160c2a7854d20dd1f2669981971b49148e005811f029a03ac29d8171268a1c4c197822f0cc60884370806100b234946e58e5f1cba394c01d813f08ce18a402687e50f92034c64f83d1809e10dca12406980d20f4408f800b00c20c1c28f817b07be0c8c40c833f0a461f7e30787bc8a4703843ef85230fd21f6c430889b006e08641658e8f3132310244dc46309c631bc8108ebc90c32f34613825d1bf11f7e0708c191b6634ac6ac8dad093e012410c825d0272118c8bb433f8a22142ca8c4069823e05c43ee800b023e01841e8833f085203ac0b880e1029a147c9a2853b0e260cbc11786630fbe226c034821312f221847ce4979a20a03ec2f591ff0a9e153483d489b81f6012401b957508ae41d23efc6630a3e37447388e6b01fa118c2fc91ff1cb2152c73a466380aa11a4044433f88520cfc69543d180c2016400583070a3e3ae46d380fd02261fa43ed83d118d603644ac9541205e09741918f7287a30c1c28f80591b4e018475c80fd02261fb443f811f001610a4731813307a201940698d0512ce17ac30790852b7a423a1e8c0591b4e002c08f80611d7210a4731813302e240bc07583070a3e03f408987eb10861fa401d814d0cc60f446d3851f268a) (ReplayFast.packedGroup 6 0x544be083972376538c3da8bbc823f030c00383070a3e01641ef82db023e1c3c389870b0a1e14442859661065a18b429d847b0cea189c0f0840502da51cc5dcc72d000e183c3eed7d9130910163ee87b51f6235d47e3813d022a1fa442584251f9a015432384048fbb6154367840597c600d208fc0c305b6047c3ee80830e5a59249a2859f00b20f7c3de85410c5a0cb4179872f000e49dc3de84051f7a2836ad998768fbb047c041872d0a8218b419682f305f2030c02c82db0e5e001cc00812b0fba28340b684031c3e3ef40ca8ea0941b1f7439685410c5a0cb417982f9023e020cc00812b0e1a030c16d872f000e478c2028eff1357387c0c48fbc8fbb1cb42a0862d065a047c038871100b20f7c3da88190c4a10c421c94410fba05d436a84c692b33eec777818b1c1d1f761ef87b50e221b544d543838d521c648bc411f8e5a1504316832d05ee0bccb2480c300b20f7c39780070a3e19d4102811f0f7a0cb417982db060e4c0c2028fb11aea3e047de8e510705047e39685412c9210e421886250cea18b419682f705e60be49a280c300b20b6c00398010b2e04ac08f87dd127f05b44c247dd85e60be4c00812b05b6001c3ee81751136510404d88129137013c409cce71dfe061c70f47dd8e221b444d5411f8e5a1504b2484310c4a19d41ef87b51032096ca30889b015e05d2061c72d0fba11ec08f87130e16142c28685352cc219d4be086d312b2204c31d832f065a5a8c866869707820f540a882df072e167c04480af0186080c160976708021ed46318ae51566220c56c48138e16256438996610a1611ec31381e117da0b7c0a7893f28e5047e3ee847b05221cb418385410c5a047c11b92b902a25f0431e83972376538c10187b5177229cc5db411f8e5a15043168327023e204c0b8816d014926167508e1f1217065c7f148138e5a1504316832d023e204c11582350db2242a4a4cce71dfe0604750490b8e221cb42a086250b61204e316832d0e22047c3ee847b0cea1894369898517851f769a2853b0e1e1c4c23a862d2cc219d4196890b0c4a5a8c36982df0a73026426380a487a301844a485c315b1018656d85c91609002e0778812800f001c005823707a21c2c285806108f6522c0a8859f0a6a4cb45fb83d100c214d4003800b265a054423d850b0b3e522c385823705861cb429c8323072e283431d80890d2e517c16f80af02ea026caca453987a2018429a800700164cb40a8847b0a16167c389832f02fa148c94c925e80c30f44286850b0a22143c3858713000e002c11b80610a7214ec19f841f08ea18b486083c107ba27743ee814d28324cec5069183036603cc5e6926717a220c25e6d6a32152080c1f347dd8a76001c0058625067e27741ee83c1046e4304316841f07a2143403085390c2e2f8493388310fba173c5e64be18e265a8c5f64b9baaaa05d21e8c007001608dc1e8814d1816002c1e8814d000e08dc030853905861cb49a28541291618b421c8be1065e44241ee933b24ce2134a7198b90ee62e6c5f881b3301620c21e8c007001608dc1619345291605445fc831d063e4334396854102fa10c41e84bf9800e4d14005815129162fe411b80610a721cb4183851f0a8218b421c832f07ba0e5c93394e30ee62e845da8bb717e204ec10c81150fd2201c0ea82c52c2a172451143d18e1a304c03683d0982711d48c195872df638c405e4c0b85e60e5a5fcc007001608dc9a2847b0e5a15043128be1063a26140be4be1800e002c316948b0da6054423d823705860cbc5f083d512160e5cc5c94e304061a8415d94230571242e02a806f21520e5a324c5c3213d04e648584fc8017002c389933d07ba001cb30850b0e1604e423d86750c92053ca398bf783660224506c959109919260058713065a001cb30813908f607843138675267a0f741e0850b0e161c3c39780610a720c1c28f8bed109a0b7c5fb8175013202bc32486cf011248dc5064bf788f655c426386490d9e0dbc5064bed8e161c3c369895905be2f8e04c8bc3898e05d2007c6930d3e1302005c00f00c214e41ee8bc30e5a003c0058541000e05b40b880a5023d2f863969661221a19d2005c00f00c214e41ee800b17870f04003872f0e5a0c1c28f85410c5a0cb41798bc314192f463ee8949179b5854c054bc38e1a01848f14bb3ac2a27c25cfc2c514552836933987d080a56cc5068ff31b2a1c6410f97d529550af66a48d25030e321a005c007027211ec03082c300160bcc386872f0e5a150408f82bd080e448c3d342bd8e5a150431282bd02ea2614049977e857b026c15e8649056d002e003872d00160cb2506d877165227fc56097fd151d047e316811f065926aeaaa809910c301b4a20411f90c2047c86048618da621824c2c70d0e2219d421886d312b20264a20497984ba516a426c919058a2412207d06720fa345c8488c79081e21324acc6d32df5003e003800f064d248e75d8f4102fe399208fc071023d218638696fb023f10c4a204061800e0b0c396811f00c208dc43083df07aa0c743ff87b5124611eca4581510c1e182c886825b02ea03dc288850d2c79248e396800700c221843ff83df0f6a0f5411b811f298e14eca3d847521821b3c3128959124605d40d9825a92b31dc4a16493f8366561a430c11f10c20cfc003489b8ee21b3c263946090c3))) (q (q (ReplayFast.packedGroup 6 0x8e2cb85950cb225e407b808900a2226c2ca859701ee022402880232b0e0d9c183851f0f6a22e42028051134a05a44ac850d2376100a4bcc597060e147c16d82e3019a22e430c47cf8a3e07ec4bc8def1eaa3d04788813301f6088c23287ce92f307ec01d813b022a484c69387e904464744232896b9a0e061c7324941991e35440c38d2c91730a443da969f2b8a260440080c110c230dca4b8ccb027a04543f487db2bb237940d0980890c300ec65f8cc71926333c09e8049021a088c232932e818304ec08a94970fc61f8406088611282062c6028d0f117234524a0cbfb1946329c45cc49f04461194a4e4861993e062c68140c1981e0302400d6810f6f309463e818b19151ea60a081351a411966305964d072f3bfc673818f1fc5031602c80c52506516a192ceff02fe387a0a9c70f2ad903160038059011e031419291f9072e023c0a9800700b2031419291f902ee19644094153800e016404780c5064a47e41cb8152864b1ffc192461d8c3a3f742fb8fce8c3b17f42f88fd0864b054cae287bd0f6e5b144a882bf24bd03168fc808f000e16542cb85230c3a0c94062839782de2522062c00700b2023c30e83250b2e16540628089069f03bc30c43258b2e0e5c17985950a4647e419283df02de1ed43b8834f08e90c962cb839705e616542918177065e1ea43da87710e960c945b347a98c166184857461d811e16542cb8523300247e402c872d000e054c1ef816f1292136626c87b48a47013c071808889b310a423acbab2fad10a63b8812d02520d5c3a5914e82a705dc04a815287cf03446834367a826504466e434b809e25e20a9c72d267a1c4c2a092830862218492f408fa68a1c4c02c8007060e147c04780ad07be047c0a987bd1dfe3f6c6ba8fdf027617ec08a8b150fd249a440383230452030e0618f6082a7185c9a28713011e02b41ea83df0a22531c3da815302ea58f404793450e2602b41ef87b502a605d408f83d50a22531c0b480a1067e08a41c5834b0f4a625a1a5d3450e26023c05683df0f6a51ec5b3433f83ce0cb20d4cd6f1ad6303424f833e82a714ec0a98093193618520a9d3450e2602b408f83d528f614ec30a8c9b06ce025c114838b16ce1b54c4b411f845a08cc19640ad92d64cf2047d3450a16144402c8007060e147c0a9808f0696047c0568eff1fb635d47ef813b0bf6045458a87e924d2201c19183971ec250a47c081a906a226aa056c34b02a60164047811f07aa4d14285870f28f614eca63872d05b6593417180e701da05d41f380ad1f5e6194c2f8f4087cf1b5c3d4942d054e55fc26c40ad962a142ca63851f015a2d8c8518db91cee31e47a9866b0cd252521a5c1530c2d023e0a993450a22531c02c8007060e147c047817d02ea0f548528eff1fb63f7c2fd963d02623f6c6ba8fe51026119c08a81490fda49a44eb408f8a7601640038307011e05bc85283e706963a8477f8fdb1aea3f947ea8949310e119c2ff945b0fce62d21f3c61d1936024c4a4408f80fa4d143898059000e0c1c28f808f267a0cbc92f81491c72125c77f8fdb1aea3f947ea84670bfe20043f3949e82a7016429d93450a22047c3ff815307ce05d41ea94c702d218540109766881f1c6456043e78c2a002e238800a859f04544a087e882a7016408f83df0f6a0f549a2851128f6531c003872d214a0b3c0ba815306ea0c8c0a486350d2205a404d87af07ce101665e8dd903423bea1f3d67d2ce50cfe6b68d6b16f2347c9898d6882a7016408f82cf02ea01bc1ef87b5268a142c288850f0e261c3ca3d853b065a054c31781e1006a131c98d87a521d204ba167d0a50ffe0f7c3da93450a2251ec02c80070e5a05bc16783750646052419f945b0c6a1a443d789d92fae0614b39433f8a7612d430a42cf86ce185208fd3450e2605f40bb832f012a10a4062c06d2506497a061d4291f0101760d881b30111016602e83dd067e01640a8823718164e5202ec007060e147c061811f05b6101428580c5029a0b3c02e8d751fbe0f9c29d833f1fb611d4316941902e204fc7b08ce718a604543f487eb0fb65e6caec8f811faa03cc89243e788f6167a02ec11f018a08dc99d814d080a142c385870f01860b6c0d983e707aa05b45dc853b08ea62e412d840900b90f9e08f80c5029a08dc0d99113080a1c4c387834f059e142c38580c305b6001c28f833f0a6a56345dc816b2a5e339c70f81a1081d0b3e11b814d1a6e06cc307853b067e11d41ef825b0f690316202850b0a22030c16d811f000e0c1c1678323018a148c1f387c988f64afa1f3c3e70a3e3bfc6ba8fdf1ec23f6c09d81150bf61fa43f6880710fe50a47c0864f03523f34b0c8e1e8a47031408f82cf06460f9c20280c305b6001c183851f0c2e14d477f8d751ec204ec08a87e9100e212c7e39429084a3e043278fcc818b0b3c08f83e7018a1ffa1f3c2372916430429d40c5859e0f7c3da811f0646101428585110a1e1c2c11b872d30aa1b3c291847b02a214d4ae2860b011218ec853869706a2517c9068035018a0f9a291c2cf07be1ed436783d5080a1434385870f023e1cb429d87c902ea1894a16439d951e2ca45708ac1161628ac45c85c909a50b3e202850b0e26030c16d811f046e001c19f832f02fa05dc23d8151073a148c167889b0111101606182db023e08dc00393452916) (ReplayFast.packedGroup 6 0x6a43e787e90fb6047c3888cad19ba338424f84948e231c4474b81931c290b3e00d808f02224b5c16747cfa8ae045409f8e168e231fa43ed95d909b338640c98e9a859f05b41ef8007059e016400383070a3e1ffc26c42cf8f7a314a088c01b00fe020c08882cf015a1c4caee9344859f006c0478111014a1cb4003816d059e6004308860d268a51ec38787dc83cf34c468f81971ae1047e6158c4f032e307a052c07f00e2021c16d811f03ce1c4c17c816d268a183427e80a523b50446047801b000e0444056870d0e260bd417993452bae0c64388840703ce3ef47f181a519cd079e1168233064d0446107808f003601643968007060e147c1ef83d502da04449a2947b0e1e1c4c285811f2fb20f340f384d9ae5a35d407e81130fd21f6c32c41e7823e1cb43da81e70c6a0cb4348869704520e2cc4b87ae879b0f346064111803605b40478059000e0c1c28f82cf3002183c08884d88cb319646734711a3762f1a32ccfd5064357647ef4111841e1cb4183851f05b608b41198227023e0a44388870d0e265f642a0957f30560c8408880fd02261f8c3f09437195219560cb8d16864331b46048c7b01aa0c8226cd72d1aea3f546738c531fbe03f4c6695d8859f020c03f81b5003504467488eab1d6a3b1c08882ce892b57548108cdc879b2ffc6288c49183e035443042cf827a0b3a088c0cf01b632d2047c01b02e2016404780c3905e20b499e860d0fbd023e011801b01d6016406181b10222023c29d4111803606c496b80eb02d6001c062c60f0b2a022402889848187006c07581712e724d1438991052679023e21b8069ab0e4a0c05e4023803605ac0b88059000e0c1c28f80ad0e2619bc0f38327045208cc40c972d1aea03f408987e9100e030a00dc059000e0c1c28f808f0036083c011817d02ea01a404d849501820314088860b079a133432c803b027604543f484d901ae19540c58e1d1006384a32acfe110063f2a26ccc1f0316313a1e6c0071dfd04460be820f00fe021c02c8007060e147c27e8497099a1ffc7e68c531dfe35d4c628fe4818b016400d802302fa01a40ba809b0182023c24a820f000e147c0958111018a35d2088c12b02fa05d424a83df0a3e1ed444d81110f46275c4ac83978322062470d412b8256035c06f8c48825730bc06d8ef482231dc445c40c180e21cb4116811f304e5102034c02302ea006c047800700d20444060812b0c160e5a095c01b004605d40be806902221364060c10101060b6c08f82f3018260040954111804605d4047806902220f340be84d9800e1ffc1cb4111804605d403481010036020c047811f05e604acc008bcc80d3008c047800700d20444409801b004601a40ba807100b21cb416d8227023e1c3438982f905ee150406098012afe07668cb90ec81831c4403f8071010e13f436c80c0822304440be40c18e261952034c02302fa006c02c800701822504022820f060e147c03480c5934a275a034c04504661f3a022c045018a01a2060c01b041e0164003851f018208cc1b381d911350306400801b041e0164003851f01820d9c0ecc97913ad0306011808f03b20164183851f05b60a440608045018a0d2ec048de50342331a0ecc0231b25031606d80d517f901a661980cf198d011606b80df01a23002011c01b010601fc03880870e5a01a4049834b018a008c64d85410a22142c16f8d7b03b20cb2011c0c5003601a41a5811f28b6125c011816f011e016400383070a3e0114b968d7501fa044c3f38eff1fbe3f947ea85fd08ca527a022c02307be020c03f80870e5a1ffcc0087b50ee20d5c40f84d907163a4c0228511296a15043d0833109a9136639680830851097677c8e7b1df6169c2e940c5803601a41a5945b0126008c0b7807f00e21cb406281d9065a08a40e486970d421a741259118818b0b7c2a0810b085901a600d802302de01a4062800712920f7c041872d0ffe600426c838b11810316034801b004605bc003847480d3006c396807f00e2047c3868069044e097405e809705b6016411686350d220b0401182f307aa0312480ce8919a2064c6f740c58f4e101a034c0590036047c3898069045a1cb4038825d0c6a1a44bfd402380fe01c4056825d24bd006e0478059000e147c062817d02ea008c4808d9300361254b188d75060e3f5477f8e1f01be260408644958136013c1ea81012ae2158c24a401b809e006cb26814b1dfe2ee670f818b1fc52ede7e988031f91240601180c502fa023c02c800717722f0c5e8830710260b8c06682bf128224047a08c3b1bde3d3c668810d27be5762480c03b03f60c1c28f813b022a1fa44b58d2708ca4744480822324265ae41918bb712a12f465e18023011e2f36ab384d697872ee4b268007072d2ee601180c51b25275e77a8efd1bb221862328036818303044308c371996525c09e81150fd21f6caec89ab9bca068479e497992f2061c0c58ce292f3325c0c78e1a804703140be83d507be05d40478059000e60044bc8022934b0c1c09d811513031fa409d8fd51fca314c70f84650092525448082231ec20c8c7d849798b2a165c027808901ce033442e980102ea55c42f58307113625e477c8c2f1dea3bf46ec849f08ca33dca2484ea92f30c1c28f87f89173026c02783d50e5a516424ac1690a1a12542da489b9a7e19666b8818b1a3d)) (q (ReplayFast.packedGroup 6 0x10c440094e502ee0ecca2c8305036e07140e38ec90576499c5a5889f1bba3b3c01b833f288d20be3b88910905b0e44686874b277a0f8c92f47e1a8b6034c161851f22861f8403f882d103e46842ea482d8ee2000c3d287a30e2a4b9c5d1863490031ec41d483e28fc31ec400180bd24be025c04a83e307521f7636a977687531dc43d183a90e29175612e8f311bca35247038f3e83cf079c3de86bd0a6a175415f892f0e92463c32785728bab1dc405e925f0f121b5404c41e78f7a1af429b85350006175435e94a524be079c3c4916d10a258ca2eac07f057e0cc69d792e722d9097637087e083cf1dc405e925f066200a404b83db0f1245b4352953f0f421e941b495890e29034e07080d280c711cc001851f03ce083c12e85970c160e6401180b701da018c775862d04363b2a011c20f04b6008a12ec5370a6a264410787710a3e1ef43ee86bd00c618b48608ecb08621894c2a86cf221a086c04c955529ca5e94775406380c63bf4062953f224d079e29b84730006147c12e85d50b16165c30587b103ce34fc6ec8ef513ae515c01b862d2b1e1fa422b8ecb1dd6201c77983132342193ca148edc83cf03b471c81e71002207611a825a900303b440e42cf826e00dc69d82cf1e5634f22eac25d1322147c3de87770fba34fc77c8dd91dea515c01b84e909c61fb442285d48fbb1ef435e8fff1001097623980030a3e0334ab5825d0c5a1f742cb825b2ef6563c11a8edd1dd634fc6ec83671d960cf40dc9457012652643f147dd819a55ac3de86bd28b63ffc1b3425d819a55ac29b80030a3e1f742f587b1105a34fc77c8dd906ce3bd4a2b84e70fda211412e85d502de3bb4a8d91b12a9120b606680031c72079c40ed25f04f618d240ccde51a923c5476a95031dc91f76066956b0f7a200435e87dc90031ef471c916c80c3018458b47e1b112115c79a47df89c2036c4eb47dda8b60d9a3edc45d24551f3e69f86e11a9d1c4627098890dc2275a10ece3902fa08740ba4659a49e05a22c4c40106d10be60b1803483cf0be40f34543926e1f84a1b4495a26a00dc6f24461809a012c70044338096011c64a400d88ba037c24d800d08ba17f424d949e87cf062c0c38c04879b014c1138088867f274418883131d9d0be63b8816f04ee0b6ca2d83e30dae0a949ec84b1139d0b3e44f8d41061e34ea10ec22d04e607ac16d83e32a7e092c36b83ad0581023e6ea8ddb061e3772011c20f0046023a0f3c27705b647e41f186d7044e09341ff82c083530394c52411f97fe307c0c98c2a822748f467a8f27030e3932088c0370222011c649411180764dca062cd3f1dba3bf410b89d6818736440c48d248183037c1f340a5827a04ec0998dda811f3b7cc374069809e5eba02cd5870179008e029808880372434652818d03123242001c059070e000a003c04f289e5e52001c0230036000c02780590e5a001c034808f268a14eca3d870f0e26142c238846101820174bec80a5127e02b2060c08f0036000c072802308c24d14285853b08e21444389870f000e5c3c259956d103a442c19698791d262612047c0230036000c07280c480d305c406140238036000c02c8007011e0304011861301ca3f547ef8fdb0bf22c5488292688047030429d808f0036000c072804f022606c40118069086e0222034c72d268a1c3ca3d850b2fb21c4c29d8059000e0c1c28f820f015a05b408f81e70f9e1fa43ed833f045208bcabf8111035256b410e80691c2906a67458e9f1b82556474c4069843a127c70c4023818214ec00d800301ca0164a2d8023086601a2089c0c10036000c4b38c9c8223036c0d48e968183006c00180e5009e053c06080890b2a06d2060c08f0006013c00d8007004603043078c53022262ac0bd80ad28820be417a851902d104460038059011e35d400d83070a3e05b4b9680fd02261fa43ed8110843b00ec099803709c62eda0d4c0db1c2a065c7e84091a246024420141119faa56c47ef40c18036053cad28002811f006c00180e500b20b6c17180c90181022e045909308b641ca045c46508ae41fa001c08f0036044496b808b0006486423884770a75000e0798059000e0c1c28f98a7298e4d1429d851108e208740d481b10c220174331958700a60b3c99d8333079a35b468f8d73190635a46ae80cf042e000a1e6c7cf0fc61fbc7ed8e1f28ce3f32167c0070e5e05a44c241a98a7611c40798007060e147c27e84970352339c6ba95d527be1f3a10ec007043a1844629421d8a7611c4079800709fa314c0d4d6c50a7632743dc814d0cc60872062c14f2bb9022e00d811125ae023c02c8007060e147c062817b01164d1428598a10352196424a87cf0fd21fb43ed887f079a0b3c70a81a11fa1125632c8d6d1ad635bc64184630bf2127c91095d8879b337c66e8ce519c2325c231813f0bf200dc3358588835330346288c4d1892312c1e687cf08ca17e409f866b11ad022e04780c502f6006c08892d7000e147c0459801063262846ba849518a5022e00d814f011e03140bd811125ae001c0d48543177a022a32cc0cf01b633720d4c0070036023c08892d7018a06a469b8d750a3e125632c87d90fce515c70f42cfabb238640d08fdc83535fa462940c58036044496b808f0e5a001c183851f02da0b3c2f59801036206cc06293450a7651ec38786632fb2) (ReplayFast.packedGroup 6 0x2d63d885950b2e162c3d187a507ca1cac003877100060c640ba8155075a51641f1932b0d7210c4a328635098e02d4a72807130aa430205ac72b00060f8c35c86350cbe0b9412b83c1219a0c141228289058658d440e82d721e20b3c363833b07062a44be480b5303d0cee57f8b0b0a0a0e72167ca2d1456286c354871925c10abe39582af306218ea157c7a30f4a001c3b8946502ea0ecc08387bd0d6a131c72741b79fa2062c70a40b5922a20e2057ce251bea380c1898a72811f115c490401b805e05a2006c9ab198d001e0038003001a279c0a88d0d224a0e44ae196b300361ef42c5860b06ce008eb4f95488037054439387b11cad0036006801b02de55ec94c87bc8037006c94c800c8037006c00680070ee21ef435d89b10daa12145b386a50566552200dc08f0036182c07f89d88037023c006800700061ef439380170d760f6c2a080230a161dc400d80ff0f4a11dc1b8859f01065fb486640238176142c011851f016a11ec23b80af086502d62858713136202d43b8859f00de0b7c8ea86d516ce0dc412581c306de100a047c00d000e276404785eb036e037c28f9497175611d463f825d043e1174abc41b789c202ecc2082da811f13843de86bb23a9008e8fc90a5313d0036003851f0046024c071945b2ad6095c35e87bd0bd6165c2ca8523041e023c0db816f00c626c48788b6731264b1415a8291236205a407c800d03a20d2c70a41d183163f446d2902d1f2e483c802400d80c607441a5967b001a38420e8c18b03a23fe4006901083a3012413b8d971f86408c9078f9281ff0abc0bf81851cc1023e011945b0d7a1ef42ca85970a46083c2f5825701c655ac00380030a3e03fc0db816f03a210ccbbd82311032023c19d82cf08ba3c4c6a28ed12a063b8219dcf031a82117401b41d18baa3bd46f28f071e2a35241648311295228440e8833b056a3c822eac0e109ce3bb47758d3f062228fa0dbc02328b61af43de8007036d023e6f08de9011e126c51f44619bb21b846f641e79df21b847a641b78b2a165c29180e30126632c3959536822326c45b340ff8046516c35e87bd0b2a165c29182d52a91008ea1c851f036e079c2f5860b0baa05bc08880ff00c6525c4bc821f0f6e06bc3fd87e528ae008c08a41118baa05bc0f3860b0b1617ac0db80070006147c0578433292e3304b408311014a135c1b3864f080a087c0e8811109c628fa219c46101a50e26024843284bb32cc0c38dc883ab525c5d5847518fe09740ea83888bab079c30585eb036e147c4ec80ff00c62eac63f81af0ff61f94a2b8dcf092b063c6484461a26a450c388849483cf001c3de87270d7a079c0b785412b02497a0f3c7bd0e4e2e6400381e7103e1dc42a087130e16142c93284d683cf1ef400387710f4a1af439385410a160afcaaa878902ed06de076956b036e207c0f386bd0f7a162c1b3c6d509b6135c246845083cf47e416d968d044e1b5c04b82c0836f03b4ab587a50f4606dc35e87bd0b16165c1e6881d03ce136a157ceb70316372a13bc03f01be1f6a112c04908c1079e2468224836f1e94076956b2ff503fe06e836681a71f3c6a440c5855e0b6a05bc0b916b9001e21c8006815f034c1b340678baa0312011c31100ce55e2003c02303ce162c003881f234214d423985370c1603fc2cb80af0daa135426b946903ca148a057c81f1c7209ec8f786348047079c003853508e614dc011858b0c1603fc05b859702de09f41418271038a02bc0278b37036e5dec3b887af0d4a1c340e4810b232d071e6e081851c3507160bf818903163aba003c53508e614dc01181e70b16182c07f80b3016e165c2f587710006147c3d287a30e2a07140bb9459076609dc0e380070f521f8602a84d6838f0704a5281c70c4a0a1a3d4c3b3289e05a213bce3904f6207431a41c5816602dc12b84730ee209dc0b7827d050609c41ec81b70d4a5dec12d95c3082601c4107806329ca100c148825d069607121aece2b030a370a1a5c0dd1c7509760bf818b1d1a3a741c48d3483ab0c4c6df41c59b82382c68f8df112f637ea07fd45b01fe207c8d084d681ff000c3b887a310021c540bb81070766025472740af921a32940c68c9080c704ec3d440238a6e11cc29a80030a3e018c16181e70b16165c30580af04ae02dc0e2862d2b86096cbbd802303aa207c8d0834b01fe05bc718946909a903fe12e80e101fd0d2e6ed8d1d1bbe37546eb8339062652aa0eac0b708e6165cbbd80b30b160b0c29b85350ee2147c3d287a30e2a07540bb9469076651648f8816883ab095c305877102de0a0c13886a50ce64d9412e80e101fe376c68e8dd51bc6375cbde831308ae3caa07fcee303aa35046a38d3b1a7a3534697813708ae154401e833d01fe4a8a0eac03728ae115c3f48f051da6201c18981d484bb3794c0481971d01071629a853700c6079c2c585970c1602bc1618771000607141c883992b32429c11781b71c61071629a84730a6e018c0f3858b0b2e182c05780b70a3e008c0e2881f234206dc2ea80e124e637946a48f211e2a0ceca5441c58a6a14dc03181e70b16182c05780b7294a1dc4001851f0f461c540db817707665164003830501a60d74abf825d069506de13e82830c6902be3d882c30ee2000c28f945b01a620b43f0862d0c4a20bc03680af125e1d1c367910d103e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43b201fc28302de262401f86bf2d2500fe0038989139e0a0c0aa8a0b0f62183c30585eb0782023c32f847b2b6e275c12d863d103e04c40a583e5075a028c0db82c304e626acc41989326560a441c480450e2e525c0f3826d015e00fc10d8215187a127c7ab40af8c1e182c15e89a7015e0f9c0c584a1131500fe271803e84db2b8c354983511c2236445490eb0dca1a1c1d18ab2807f00fc2f5922a83cf332c61b9681001a000466241b793120a0c003808f13ae207c1d68a0b0d721b3c3a389290c161dc44d281b708520a24121911909b506de315826d03be194ca9a40a3934a10ea047c007011e09cc4d582790ee209a436b86a514e65baa047c989000e0f641418a0b0c16023c4d280a30d9e5acc40f95cd09b5028e36a98530fbd023e1ee80071252282c34a86a3011e279c49c408f850626241ee83d90c1e182c0958413007e55c42f5825701a6023c442881f09a20f94051890d18aa344467c8c0700023412051c60f00c6182c09587b10bd6028ca4b897904461b741ab86690f6d028e30780630bd6525c4bc82230695023e4c4860b0c1e104c141800707ba0f642149571139e095c247812b01a6018c05186a30d2a17ac3b88169070a00bcadd870116ce079c88184031efa0a4440c9569044a06dc031803f0bd6023c91541e7ad3e23ea069c0d303ce10cc2958f2d1de21b847944a7388e6597a4e8c18b1a29273e04389d0925301cc037859c88272624305800708250a0e4e780bb14e6273c138828304fa0f64003847b0b3a052c3b889d70d9e1a94b2f932b0e0a1c1c085881f30aa465cb51892894e7273c05d89cf050609f44c480070c1618dc209c4732b6a10ec20996d89417020403e859c93af11ec33a89d1810616724e7c9890c1e05d24c0c981135527160a896572b8911b665b8dcc81ff11b407f81c6935751b49ee859c934b14643274989800e16620e3c989038d1f3e27184e90f9d26260c5817f1d39260615382ab2d660d9a09cc139097925ee13c915683cf079c79d4911829624424acc087290d252635c9646928346844d8493f86c6576a49bc23500d124a6a2f8402822305440884921890a586a488c77102524d343a594b4921b36dc0c78c8c91af34348dd967891831a549aa482f85be20ba052c71d117e6252031c063014909b613693329173207c36b969f1f711d9635f84c08ec71d8c3758764913f08fc8a8489b93fe27b40e789ee90c32e7c4ff48518e5650c2417c72b286200d2416c72b294120761e489f090331b5c15d44059eba3e941898d6686631b5c95a4007880a001c307814f000606d403f88190a1629bc3de892f0e4e1af41984819800e053c30793469003170458647fd94b6294c2e18a548e230ff49f4455f950213945444535890e4c02263ca39079227b223ac2812ba510a634a96f8880b001c0a7860f2ace06d407980e509ad0ea67d68e9503363362088c9e70b3d001e0018111000e0e443a5835316cd0d5e5948a4d2f262b0213fc5c30b9e2cfa088c11104fe001c1d48111000e052c2c5872b06ad0ea60a584050a160ea42a0440586ae0ea639387bc867f0cfc69d8d41061e350a033c40500ce361c1898f668223044413fc007029611cc13f83a90f62562c2cf440580ce0c441878d568753001c29b814b0852162c3de439d9ad63ea41898f5e85831aa43568a0a855f1aa4a8380b484ff14dc0a587710f460d5ca5a89892451070657184e5162d02d6390983480cf3d8c6bc83151fcd001e00180b5000e05441178398803700ac00d400780ce001c08840c388f64732003c7a500ce02d400387710006030c2ca87b1063205d41d683e304fe131c0e0403f807600fc01c8c1083831cacb2381df0a82615416f40c380ce1e8c3d280070ee205f40ba83ad0f7a1c9c3c4854128b2131c4e24067873a207cac591a1000602d4003817d058205d4316851f087207043a591031efa0c14095806700c60ea42f581af055e157c23a80c2855f0abc20243a9800e02d4001817d05820e7440f958b02ea07043a591030f4211cc1d4859f01060afc0ba80030f7a1af40f581bf05724b121d4c39d2b16207c8d0843909ae0c16305935280cf04ac03341c18c5e207c29b87710f5e5194a2c86d703820ebcabb8304873b02d4003817d02ea14dc3b887a30a6a0ea43d2862f219e50b2160c771109209cc11680e72a7e07ac16d92e704961b5ca3287a3058104ae0958710814b029468e81371a810abe1ce86e1055d1fee073806905aa032c016809f0fbf1144b6c47dba32e13523e7c34b156628fcb028ae28f6f0d2c9158953125258144cc41b7869606da095c0dd02551c4609580e101b230ca1cec39d0322062473a464f805a5a42236c46d02fe061473a446d9ba2062c76140ff8dc203fa09cc47702710d9e26b846d06cd0e5e6778e36816b02d439583970c7626c4ac24397800e193c0ba83190b2a182c2c580b5103e1cac3b8853523421c440af83b1075e1c543d083970c4a19d4b1c86a500e207248cb43978c161cac31a869509a90abe1cb82ae880b10144ac47118f62207c395800307c61ae4b1a82890d3a1a8c26a464f816a207cac587bd291245b223ac7fb0fca1ff401d945728de394a202c33b073a1b84821818b1c850e7682a818b1c950cee79286e11e410abe8a180d31dea1f7c61740b5816a0aba167c9790809) (q (ReplayFast.packedGroup 6 0x3f40b48dd283b70d2c1c287cf01160cfc29586e120d1074eac6800d2606076c0bd81d32b22624c1b341d383b655440bd9571000600348d185950a3e563498191e32b221b548788367319226c4027952f056a0e448d0805d238e1354107963d118203e4112808b018612dc36f8e4118ba363c92481d31ed1022e1cb8385011616c43efc0d901b63f522d8c03718ea38ba1e8ce151fa2068466e41db801a4b440a781db23e616540069303000605b4ac683d10ff60d9a0edc16d2b1a0034981877103b611ec33a892f04561cac48891e30daa0d9c386870b1362042c8d0862509aa44642d886a30c6d076e0b6958d001a4c0c8f186d506ce1c04386870b1362013cad38911021659248d0805d09aa1a548cb81db0c69050609d81411b051f3e63190091b5242348399063027a55923dbcdd303163b120e3c1c72d151ea64e180888e2f11dc25e46df9696280224ec49d18051016b6b8f1e83cf079c20246ddafce1a92104c82d03be20ba103c20911aa081a31cc72b0d7250b231bc47b0cea275c061807104560724417459f81fe349c40986e10b3d189e06880d71811147620c851c8bab2004571459f92d63d022c4cd191eaa061c73c4331a3f6235419844d995e6170c57444b183860812187c133027a38ba0f3c1e71aca0c3c6a9446d9cf2387c3708e6483731b8482c401983720062230c343067a3fca19cce4d1c120ce4717427f93f20f2452340a384fe028c5a98661169909fe58a86611689028e13f85c3014510ce6838ebb0326399220dc5052335104e26c8ce087cf26cc760425b81fe5cb40bf892304b61b8473c43d185b646341f1439798a631ec3708c6c870b0e146ba4389a672167a1c2cdbb0dc236a21abd64115e62b8c2e28b0c869742347ef86e121410cfe7ef8d750a563f1a15ec901057a32ec0c38dd2865b11dc27e432584624b9a15ec18102fe32a212dc3251d4107561e881c081ff444477f409f9d7e05fc737400d801a182c4c4400d800e282c15e809f0daa00343b887bd1252273c30782e303aa269419f809b258a5a7c4e2834b0f460acc196925f04b603fa196d2932d1e1adc89740ff867e026c4d2925f07c6510419680ff03c2513a07fd63d021203fa1a5d69f134a1b5440f92032d1e05a426a802f0d460824b29433f8daa1dc447c84db24a60d9c34a874724be0c1612d942c83ab00340038a0b013e273c17186d50ee254a40ea92c5272e0ffc8d8824d2ca622e4380874713ae08240b7803305065a1431c41d5801a001c505809f057a1ef43078367103e1d1c9cb83ad258a494c92f40ff8ee21c5204fc007013e182c1a5409f800e282c04f814b02524d34b4f97db2d6d027e0038a0b0daa00343b889890c1e273c171809f2b6e275c40f81d52cea0a0c35b91612a91027e04f800d000e282c4c489cf05c6183c36a8771067e1214b3a8283004603fc18286b701210cfe00689890c1e5afc0068007141626243078356813f00340038a0b1312273c171860f0daa1dc4a9491b92b8a027c0ea96752a920a0a0ead6bf0daa075204fc09f24a60d5a04fd1b90daa54a419f80cb0f4600b4015809f040a614caed84d486af1b543b884db0d2a2e6a1a5c2bd0f790cfe3b891b92eee1a5c88c433b8b8653a218cc5cd0b7e2c32182c3051e4237940ca8e80860b118418286e10676065474343059dde065473d42bd8f621662141c4bd29221214239912d0822135213bca3d148228e41bd8a4c84df1adc31a96e32fda12c212ecc5513a2329a12dc72d07c507560ba85eb0ee255543138625175631fc23689d903aa14ac12e40d3812a02f2020c6970081028e3308b3a801b028c05d800c80cf20145794063a88244ea01fd01f15d9003600385990f62183c18289cf1252282c051803f0daa018c006847b13ae500caf28747103e1ae40a5932d07ca05dc1ab81552656355438290cf070a019c912915f2589019e09886d50f6217ac26d84d728d2557c8b38589071246c41cb949700ce0cfc1bc837f01be2a04271922a80c705444e2891f0046135a006c6d5000e16643d8860f0bd60c144e789291416028c01f87710d720e1c12d82bd07ca1e8c0bb815500c64b7c44296b325ba5794c268131129a18dc38b826f03be11d4b079569232e057c13b82912d3e0f9ca4b800d01a6450c10f8978801b095c18c866b001a0d2c4bc4277882609dc141949706fe034e069800d18aa3412069c2572822034c4bc8c550dbe1f3c64287b6882728fc51e8a11148245945224283a92e0c64141800c86331b844bc80d284ef2ca4560807b1455018e00385990c1e00fc0518a0b0ee21b5435c817704b60f9415e83870f6217ac182892904ae0d9c01192c52ae20a4412191b1056a526c03180912ad23df41128a7307ce0c6413b8f3f06963f4a13bc06304ae034c1a582771f89034e2ea80d287cf0e5c5264319863219845768b1f157a2c1c4458a8a872f2ca457f8af115c22b045478ba916520f145604357812a1dc4315847503be516420d8356870b28fc5278a412e8229121abc7a90e290c6639b87390e6a2a7215ece3904d65bac539917c85070af4188839684db1cdc39a8afa84b71dc43d78701036e25320f3c405062a0c447ad40af815e2b6c9948ad4836f29cca1f40af815e2c5c2e88aea815f172c2e78af2814700fc18c8988811f0a9c17040458556) (ReplayFast.packedGroup 6 0x3f7c80a804901f6087c4158c7483ab02641c290d103a90e161c28f4088c304e423d859708660264977914d010619d41828175015e3d3c73989b703124b148c782b520a510ce2309349029e4a02187c34b061e10ca230c09901460744182c16f01f9074635b94628273028c04c846d01fe062c1ca40a3813211dca67813926720cb42d0807f2b0203a4001915b0146054e537892e814726dc93b90d107824edc2c492d10146204c91e92130d561b6ca1d943d0ea619843aa92eb163d04e623081d10d6e167c0b7859708ee026497785a10272020c860918f060a4b14158815314dd07460e884618a160d3a0e8c59f02de4bbc0e886b70271074623b85a102a201bc9db8485013249dc86892ef0b2e0f042ba84b3060a133c266809b258a4c8400d92610ae61c0438487310ea216c4a3b964b03a20ce684f8f4f031639ca0e8cb5f30ee07443e7862f0672118403386610e324b3a182d27721a21e3c08983ad080e10243a886d929660c122cfc09901f9165e04c92d084df03fcb96818507290266868859726921b7c2cb87bb0ffe1e942cf87bd0f121dc41f092ef0e920f6ca1681752aaa0264137847b229a020c037918b0ce909be1f092ef07b650b40ba955525924d7413749bd8d8a4c9a4d9c7131379246e2b49136844f4a3c48d408f844e023a4d5c5bf25e1269e0aa8baa934b0bec9c546778b8619da4c5c3e92e692626356953290a304cc72a450f8a1e2142388c74b0e212606238962092f30844610496b828e47ca4afd78712bd0a7e363829e8ec31ad43b0494987aa532a4a0c725269524a61ee94429247176c6fb44b98e4212e248fc6c330b124463b9949a921b1a8c8fe4901a13e3b040ce905291f73ef4750819d1fc5222e4458ccb0322062c72348b98316063c651488bafba3d2a0dcc1b9208d22160c7909e900b633c95483ed158920067dd8cdb1ddd1fee1f0945a8f9f2a0c2df8a868d3f1a6434f84de8f6f4c14ada85728f5311ccaf2478f976a2eb40c38b9c8f0f2d2458b46dfab161eea2cfc7870f79165e00387ba872f1dd49c74385a122062c7324283a8c651e43498282861f0e14b968397061e512c24f849181b663021cad09128e23f8a1b3c055006a0b7c2088540869f1caca6042d7a2e645a41a442d58ce6468215ecf511df61b8479e427183ca20b207bc0f70f51097616b82d50111096e6b88db70dc23692112c3b3080d076e138945a83a32c644fc8abb2f722a2204fc1d1013e06140c58dcc83a33a0c6f481971e95042e07492c481fb03f43db817f030a39da07ece891bde065c7a9408b8f1e1e443808394801b022c00698c9269903b623d91ee8117022c07e80ed0216003498181d10dbe478a0e8c08b01fa03b4085800d2606478c36a81d10e02186423b95ff03b609d4a5041dba8b643d405e41d1844a076a0dbc18f031632a207ec08b001a03f48f18491001a1b54ac880fd0116042c1a78771036e16c435c945a836f03f4112800d23c61c2c38086d508ee022c085834f26061dc487a80bd03a205bc0db89d70186165ca34825d09bd06de10e897d129252840f29187036d0746006810b057903f6006808b02160d3c98186190b322564a44825b0b3e0d2c07f8385012a552401191e32b2243c48e382b502de0d9c07e95c5234607540e88e648dbf0d9c248c4b509e626c42cc43678c3212445ae410b8216022c0759739029e003498191e304ba265a085c08b01d65ce4306800d0216076e98181db2b21042e0a7800d2606478c085825da34226c448f410b811600348f1870d0e1603ac0b5810b2e721834981836728b6564412e82b505661b5492d84d52bea465a248c9410b310d3e1a782be83a7035c055408b83a6003404592ad03a6003404587710b320afca9e86d50f5a12440ba817d00064b141d694b307c5124600693030b32022c36a87a713624684c2b4389897a4684949425d8daa56341b380e5019600b424896c6843b0974b5442079bde34a47a9408b8116074c00693030aea478cac886d50e021c3438587310e96076caff90cf040e05f40ba83ad134a5a3c26f86950f161b7c3808003043a18d2103d893055648d4201957327d5076e1b382ab05b651b49ee87fa8117074c0ed808b044a074c00693030aea478cac8870b0e621d2c8678207071205f40ba83ad25a21b7e1ab862f00ce18dea8a803e8c5f2bc45478b291616222c56043898ee2564436a91e309ee16c44d88625071116c6b7691188713478c4d884c90e9656443b8800302fa05d41d692d101220f8c317882c840f00348f1870b219e1d2cac881d326060e244e7817d02ea0eb44d2801b08065a3c10380b110310e2604584770daa003498190f523c61d2c385870d2b22074c4d891a101620e2433a822b0c6e2064085815f08050e2636a84df0d2a02c48f1874b0e025644981863522062064201924702f9089623b8388811716c40e9800d0c320afc045934d20162354bed408b801a074c981861929120e142cc851f12b20afc2d88175258a026c8f1959121e2471c46a82b501fa26c4ae28f7d2342089404545b1801a4c0c1b341dbaae205d20e9c00d260656340e989d703b626ac4c0928a83b7053c0e98a0b0b3a11cc48f800d2606275c4e7958d0ee20e14ac886d506ce6324c29934d2b8a1a54248848f2232471c15a82251efa076c07ec0f901f6))) (q (ReplayFast.packedGroup 6 0xe9e17483a6904b0ba438e876d104923763308382919f1c84bcf48c1849a5f7a45cc7190a0a545a44fc74505da488a1f7c8311625039e1f780e71199222e44488e30039148e9f790cb0a45204e8f588e50039072612883010391150e3898812808f011c2a1459f8d465dda0dcc1b91f7916262c4859f1e4515ce2da8e7f034636f229ac5350bda15ca442c215043e3e02417c5cb0b822ba2415c2df2339204e98783be8fff4ce4a6647e1845e07aa3ebcb01156e0f1452147cf86322bca327cfed0c9e018a3c7c47126091d56238965e8ea74494aed42bbaa7e0aea2c4c59f0b1115ce2b98fdc8e2f40f4b5e8fde8c6b0bcc89d44cf899e4122317c3f11565187607684088bfb17f40c18cf28bfb3abc0c68cb88b3f167c0e28dcf0322371a2fbc6a9168d175607a948c8b6b065c0ce8dde8b6715ec2bb8b348b3f060c0bf8e4883af075c0e44597a0ae062473b45259b16362429285271b09163639082e90de5162674281951bd515ce7ec85fb1df514de1628efa8a6b3f747eb85f51df1148e1f79200885b1afc46091ab09860924122842c8a1f1b6495344d98b9a2372034c0ff00d10aeebf382ba899f34240c68f42896707fc15d44958e324eea236c733298a1d721cbc6c521c616ca1c2c385072d11262248ae70afa2bfa230ca4b075f13942e590e6861f0c3c1d744498af615dc578431993e60f1c55a4305860a0c62219c8eb07c343243e1941c875f40cc78c85ff20550e5e1cb83af0bea17dc84043979e863d2c2f98f3a870b0e5c1c2430f861e17ec2fe9028879b091401a43afa11217fc84a4385870a267c7a243978bda17c42f78f38870b17ec2fe908286333d3c84c85f5213d0c161828318869729141e489f686333d4c2fd909a861f3c5c2fc8f14860b17b42f88f48855329140018b08854b2c5c55d83c5148d0a8e245837b16dd0a6e1418b22852f2c8c546837914950a0e5688aee84f317642df85032ed509be73797011d7d03be077985a84d317542e185cf15b1082630e8ef8840f0c6426c42018d6208fc37941f988e61c5a0edc3ed21bd076655f81cf1519075602787e0836f080401a4187a32e136a0b4c3f1158504e63b4873b258e477a095c155113d044e30187c5116103fe55f83ef1451039e86593ee80d32b4c1f68a36808b2ec43c5400f8b2e03fcac587b9001e622c02281130b1a163c00189d5009e039c03483cd045a04ac04d8255054a09741f1815f075e072409c80a28257003c2c7858d3116562c3dc89d500d208b449b804f000604ac064825d07c6233cc1689a5060604e62248034825720b416d411381fe562c3dc800f31160114089816f050643445978f4f20a6064484f411381fe562c3dc800f311603f42de811301fe562c3dc800f008a158409586d909aa121459789008257622caa481748227011407f800f311604acc20811281ff003cc4580450f7a49dc07f82ab09ae1584049412b801e4f74a3685a08227135c2b090d1165e222a062c6a9238901160078477290a121402280c50d76044cac5812b0f7649c2089c76f027203b615182ad0d490316852939f27b901160078477290a4344a6780c52b16011407a8113099a05a4076928301da1ee407e825506720aa45af85a117ba52cc85241698e9a463ca9d94b88227562c3dc8112818b01140078477290a1ef40628083214a053c9ee92b30f1e52ca0a9cccb117239bc0c38d0e818b003c23b948501ea023c8c7954d01da4a0a022c00f08ee52142428561008a1dbc35d83e105b60314876413987c20b6a095c7270b4101160078477008a03d40a583cd00a243e42b085630aba521424294cf02560b6c36c90ed01920a9409c85a100060f8c4d28397119d04e6381870730b60dacaa981748257533c00780452b161ee40a5805123da08b4325827904d204acab689d482571c0c31a40458ac2003c23b9485090a011416d812b0ee249dc3d2897a8257011407fc2db07b2102207bc19b1985038e7c882970536335a05bcb15175e2cc2051d1972d8502864d389d92de2062c24a40938126081a04ccf4f110a344a049c1b72c45003e05180510296559c09581390b1a003c0508099024e135caa4809328b6076c291850f03ca07e441794e50391026607f80a3029604ac09c80992ace003c050816f0b1a0bfc93b84d72a92038ca2d81db166e5dec1ec88e88143028c0a5812b0272559c2ae8051013203fc00180b702da040491892d10142059c2da944f07c61a6c21490f70185028609c858d0e56436c2a0963d02d20f8c31280a101ed02de051812b2ace02dc0ba40ff801e028c0a5812b0272014404c83c106960e540a9816d020203fc2f88b1503aa49dc96887d70d8a1ccc92c81910d521c6497541d5800645740b3816504120f8a0a9c0990256028cab3826f016f569c26b400f8146052c09581392ace026405b953d0296158c2ae8051097a003c29b9465296a26940938951309214d41f1413981324d248a685a1069603fc1ca84730be22c545d7826f02de12f46318b308257028cab38139065a03a404c927708ee2e6486894cf00a204ac08089d5075a102400d81d88273028c0a5847725021682095d4cf02e9028e04c80a302564d240b895a72e7205b428f850b000634340a9830e825710cc05180990b2e04e423083050006570c28f809902560754739908d1b6a) (q (ReplayFast.packedGroup 6 0x73c51c83f12f75072e56097c7151d04ae33783c1235e000c2a4927d0c161c9c991858b252e072c4ff8a4d15c22bfc56082e902560fc4a19412b847e1ab4362911f161647c4ac9847d0255072e2c5927d0c1619bc94b83c1235e000c2a4860f0e4e4c8c2f5851f0c66197c334866b0cc245b40e5953f21e231bc4fd8b0715f62af4bdf85e3101e1ab411f826330360b0c12d9579057918ce2a48733000649f43d8858b0aea1bb451e871d0eb6232485886328ddb152439986c500061c9c991857518e223bc476888f0eb61bb438e8a3f13d630a411f8509303131c62a4927d0f62162c319d7c321e22e022a4d27d0f621c9c991858b164e2cacc3b80030c6646bc2a48ac48c6718cc59345498e4e49f43d88b2700062944174932314060f0c11f8b2b0e3a162c58187370aea1d6c46590c927361522319c6b50cbe19848b686332da22c82637c74f2af931b6b7e8abc928356641c847038396250222ec46308ae11747ed8fcd1f8e589ca3243cd8e061c3c29e424984920f32635c54f0a9a4002634cab9156e49ec5594c6795720f1c4fb4c65b0462b12611cc2301f9316e9d68a209703162462d8b0e96e72dcc5c04c5f8bce316e2f48af698b30fa45624b738bce17a45b945fda0ae3c9c0c58e4c8b13179c2f28b02838b16242fe81c498ab0f145224c518e5a585a626c03f1639312e8cb97f50069028e28b81ff0145285e1fc8a1698930fc4b7443eb87d62ae24eac9d51571311638c8af09883113c984920909ae1a5403e9118987f0f547f64c3d87f2288a61dc5e7169530e636893092a02113c87b8517232d1f6e1ea87da986f1ce49ab4c318bce30c44534c3582b61c7c17483c50f0a010c46c868d2f3130ce1fc8a1c9863222447897888fb71cb417a921d270e13fc3ed4c2f8d8a5782615c65f0cc2631a4e1c9c3156530a635586b313f90a8e1518b229387270c5704c278df61422612c50b2e5522cebb288b298474b140494c218216024a60fc6c52f8643ec5574c1d87e62a4a19ac88f0d521c7c361967724965454b7086612752084c025857f0dc60cd460e4aa195422c8a60ec0e12b9d306e9c18abc971745acbc447c78f8e43ea0c3c6d5030d206e40d8b2297032e2c2f28b8098330fdca924c1596522a440e78ac298270fe45154a1787ee285a550cb8b1542122c5664c11a7fe4ae2563c7192fa2237c44788e111521aa4a8a924b123e59dcb70804b0426139c5634c0f88fe1aa43b397d12a2e4d7c4704c0d8bce1baa44ec7350cc22274c104235846a302a480c7192fa2237c44787670d861984480924a98171cd46034ac7828a0d8254cc5e701890a8e54c82a3158d301e36197c4980b3014664818f03163282602d3351e89300ea478ade9803187c33080a497ff56fcb6a4bfd91b65f425fdc22112b5274624797048b6b0fdc548457393a227d20e2c5890b6a15cc0e28dc68bfb06442b940f781ee17f40ce8191034a32aa2fec0f70bfa3a140cc8ccc81ef2fec5fe80f71cfd2ff60c2818f19612fee2fe8f2297f30fdc5094b3d87e22ad24e4c5c11391023e03f808e872f178c1cb458d878a163229ac5750a6915f62be96948147075405145b5830a16d24efc085167926ce2ef935a8eab1c2c4d944b38da612ca256c4ad0ea91bae2e49175115e1bac23f86f513be16aa5fbc3dd29051d8638e876092931cb44a4437d8e720df2341c68325e519662f59288820f041c32c4b3d810e4ba23ccc6b10f31006601e8018966703ec8ff485b90b60b6a134c49b16650186134806096672ccc59e8b4e97db21344c64be392aa24ac1e2899a97c308c41944bdd80e601b427e4bd18a1a4c74c0a4bcd85be14f2442c8851f1100ce8b6929f03d600cc21d4bc3801e00325dbc73329e21d7a5dac21710052ec65d49876975b2e6451f4bab9652293c1bc8a90853b038c7de8f81053a339a5cec56d173a1c4c9c34b6d962a2db45234ba98e661cfc5474ba3973628f2430c86116452e7e01a92612e212e7638087050ad914a68408da30a52417243cca13248a28aa2c3c46309d621e42c343f587ea280a5b6c3791511206e40d8b6c97372b041bc8a7c97332b841bc8a8086c3118c1b0458788c6161a5b7d1b50f791b7611886b70db92d7e038806f07325e1a4e4c5d709ca2722456c7690d9a08ec4564b4b8e661c6447a4b49b0ce2c225a3c439219a09f449043978a0a0e5a59acadf2f862b82598c5050a062b9a569ca4115e20de454143f593da0fd44f44aadaf862ab45854ad1858a287a556d7bf2f862bfa54fc0a704c90e0e32f83828d97187c3658508953b291454383791615269e39e89a694e70e046fe47db82aa545a225d7670fb506de3a797132afa112c0db4a378e325f424d3c73f134d276606d965c93af2b9c5568afe93ab2a1c574837b161527461628a2084cb1ab4162823b04c9271684f8db90a56419a09cc61f027108d696696e0811f023c11a96b28967092c259464ba7ba192a1c4d4790711270e56a837b150126de38c875a934f1ccc54f43eb87d62a1a033c0671651267e3b682e90e46506a052c2e90149197636981ff0cb9227644e9676922b0b9c48a46fd8dfa5b2a480d6e1066a151a310c6b71201141e3108507244525ee44e86e2926f222447193d4920310e4395962e8f8f23b4475937d0f8d23a681c8e410a9a40fa472c4652cb9) (ReplayFast.packedGroup 6 0x36413e8cf10622323a06cc071060e00943288cd503d604c402980510eae335c10a8ca9026e015467e81fb181200e4647885106221fcc6788273002a0364b0e880308aa34643168cfa82df195465d413180a232a402a8cfd0aa2345a08ac7f110a101de2958d1280970c54086402f88c605143e5401582de3bfc01789851fbe05bc77f802f1c3e3f8c0d08ce701ca35d400a804b0a4e5ce47ed404b82de3bfc0178e1f1fc606846738d7501f600540d18fbd12ce3ec4a9782b51f020cf409b8885052205ac629810f0fc61fb43f7880b108a21440fa85450aa2177c2f2863d1f9a174c8d084cd00ed00be6ba803b028e00545de81a903f6339c02598a52bae533406680eb28123f546298fb1027a045475092311fbe0d8c1af95d9110a1f6401787cd1fb611749774115828e00540d498a5299a3f5467380eb18a604543ec8320822b35d402580152bae50247d8813d314a051ca668fd5019a06a40fd803b0fce5c1cab1944b1fca3d84316833e809700540d48ce7022a3ef40a39231009504560a38051002a045408098a1299a05ac0b68fdf026243447db8fdf002a2ef4968820700c22544216942682630bec87083b72156524403041159f7a012e0cc8ea0805f033c01c92412bb1005600a802f1fb604fc6ba402f805e23ec00a81af1c3e5004025940b1aea04f47d8404b802a06bc70f8bbd0ac6157438a872d1aea04f44b68fb0805f00540d78e1f005e012c77f8d75027e3f6c2b0860d0229012e2178014805f06bc70f8101002a04c409440158c6200547ed860d035e387c017856100963a8408ac4dd09ad012e0d78e1f002a3f6c01785611f9a16442c585451fc618347ea8fdf0bd6066c67380e51aea51fc7e3884718a62cdc5ae95e4805f00547ed8fe30c1a3f540d78e1f02963f7c02885eb177a628475085a71aea00eca8c812d005e0414a2788fb2b3e0d8c1a9872d1f0222147d898c90096045418883131f6e3d840b8862b18a63f9424f87df11c9045653385e914e100566ba85750c2e04547ef85270aea06bc70f80510bd63f8c30993cf1fca119c17c85452aae31fc750887d10ee0404b43880d0fca4b045e08fbd06663e0410b810f002a07c4a5d82910216339a17ccfe508ce03cc7ef81af1c3e17acc508ea12aae152c7e6846b02925464096803106b61d4a08acfdf0a4e3ec417c86291d42108408a831102da3eda23cc50b268510862ba861685f33ec47ef85270bd61fb443f84210fd2201c17c8fe508f206bc70f816f1dfe051c07992192ef608c47c0855b1ec10be62ba8612835f18c417c8d751fbe13147ea81af19ce22ec09980fb0c9d06be45d84c51faa17ac0b58c530fbe35d409980fb035e3f3422b8fdf093e13acb8b810e835f03946ba80fb026613140b58c53035e22ec3fc8fc70092134448587df1faa184ca7c814f29f6043c10782d50fd247442328fe492171fe47e384c52be656d245dc7f91f8e131428f8d751fbe149c7ed8473117605aca9786d903a2579245dcfe30342339a3fccd75098a3f542f5816b18a600047ef464f8c9e5134aec464f82d6314a262cfe30c9e0684262464f9fc617ac3068fdb1fbe3f3422c8d750a9a149c599463182de3bfa262c4cd19cd0be64858ea082df05bc5dc41af807635d20b7c1af1fc6063c0c2819119ce3a847de81ab01360404af48d751fb63f8c2fa805105f205bc7ef86170a4e291c57594c70c9d05be0b78c531fbe035c29387f885f335d47d881011fb63f8c2fa81ab06260c447b08fb7075a58f47ef86170a4e2bac29d8631302906be45d8fbd121a052c7f1818f030a339c750810124624f4c262836305f2314c06b81ae85f3552486883fb2c7906be6ba88851fc63ec401d8fcd009a10bc17c81af2456614422d84551ec23f943168fc6921b22ec7de96871d4206147f148bb83223f8a217c13b1ae90be62f88fde855b31ac71340eda2621a6c1ec80ed2a724c048d682ad07b2091c45d822d01ea0b82076c0ed02e70c0c0af92ba81db02ec1ec8247121a22ec8d6822d0d7e1dd417c90bd01da05ca17cc0bb07b2091c45d91ad045a1afc3ba94b302be05ce48682e101e254c40b9842f05f1322e11d82c5053d32260b691b0990f49ec526497b8d8e19844bd966e990b23bc47688a9111e1b8cbf8875a89631b448c786a5231212c2641c5e515ad31661df816d29e51e1e1fb8c58840f081c3c34c8182a24504acc4c7f8a4e160a63ec5510a9639aa2ddc47b011208dc2dd475799ae0cf46544347868e1d5c2aa4c7b8daa5e8c867441b8bca106a63cd55502e531de028925698eb142c39393ae98e74aec85c90bc8f8f0e041b046838d061f1a638c43925b530a60ad85030bce4eca59acad70bd22cd447590c9235e5f04ad78ab3147e5e9c4f8462f93e22acc31797ba8a9315dc2df8548836f5c4c02a81b698031c64399976090e7170c491480f8a161c52376c23f05d20f0cba4466ba7fa489a319c7351801152644487c510e62704301817f23910abe33082ae86d32364c1a425b8a0a17949a041cf86d20adc50640e381c63ef20e5c6b10efd04ae2a4812b0cde46bc1e08abf110643c4584412b8a921b14001927d0f621c9c991858b0aea19bc8d783c102562ec444d81cb039e096a15ed0f1150d096e3628003147a2adc53e8b9b0e3a0b9c3b08bb711da5efc87883ea839f)))) (q (q (ReplayFast.packedGroup 6 0xb8c02a8053009e564405898c901162064952462780de01cc31346318e3e1c844b48003125516a63a583fd0b51016e02d971d237918a611d86ca8c4f613c2ce461da852511491c45a985f649422b7c50b0add164ebe187330cd515c623f89cc8ad31c9cc0a456582ce564a2add15d0a1a001c8ce44b1aeb640fa1aec73329fe111a0bfd68306ba062c0bf8ea68897156c9db847b231e08ac3a686d12df612c4537814b0112112c26b80c71235112e2588a6f02964edc8a6918f0456112c42e869f0e5601da258d3b70a16453428585170e0a4edc8c7874d0da25bec22582b109aa4e04c2e8695232e06f431d42b18e1e1c148c786d12672121435b84df0d4a0ac4258455b88964edc23d918f04561d3436896fb2ff24a4c2c997670112135426b985d0d2a031c48d94d70e0a18ea225d3b7231e08ac3a686d12df64fcc2b480590a2e164c2254123a76e463c1158c7702465d9c61c455185b661f400a454d800e136228dce191fba15347eb44d98a6a3f5c7ec85f11ded13162df9094871313cc1c44415882a4cb2235c65f14960e1c4fe442d890a10b2217c485000607a4217408f811e0b8222ec72d28821c5222dc04f00aa0754c2b8bdc885f4a0c36e90cc885b1afc3524217ac0a085c0324425847e0f1c409839e884343c455c43cb94862a141bc8afe867f2564ae243218d8e604213ed0f10a3207d43b98b29164a293c4cd8ac300ce2bccb4f8a2d091e433c86886d5240613fc28d8b01001a0f9439b8579133e2f4c19083e283eb509c5f1827d289e09140fa427d854a09f2190c24922f90c7e366983c862b05341c742a5854a2e5436a848f17c6509c3b9944f048a45f2152c217078a1c84a1383152a3643445b290f10fae0a9455a84d9157d0c5610b83c5157e123c10b83c521e2481c55a8bff0fad09f613e94270ee60be6247850e84fb085c561987505d228b4b6e90d102aa1f5c39e85e90a450986204877309121afc30e9744842f09845208a4f11b628f410b95ef149607ac522942704fa43445b28a4309b20a9213ec1eb148a123c1308a41149e546ca4788d9216228f452782172bde292c0f58a452daa481c52142738bbe4372130c1eb303107d63b981f4842f07ac52287731256509ca27824503eb123c36a917c83e71d1c32e92ff080507ae51e8a4f03ea07cc15281eb0cee290cbd08a5083e7293c0fa82a50b8628f446d8a410a0607ccaf790bf1c0a2f5c521873b1472016452441f3949e236c0fa82a50b8628f452597d111b2469c10b927703e6290a10bc1f50f7908462ed90ba83eb28f4527942716ca546c0ad81f52e8229020fac51f149e509c5b2951b0b9217ac49281eb14865fe45248a4d158e292a0f5ca4f284e07ac1528b652a36179464341f382b627020f5d427149e175c0f48c872a3507a605d8439124106be92e85c9126d06a62ec888711de43942d5419982b64e3441f976e82df177c8e140458e4e0114003933e82bb087c11186e4826b20fc9c6413190c2005208ac3e9157d036639185030e7e0b9c34140c19576220c58c4077912e158c9a640658b521dfa02cd1a529ed012e344952a806f11fc1cb402582024cc2010c5650ae1002e0058cf100a200840b68092804301440b78ca88017014c66b80511952323c010802500160f1ca818cd503d22412005c00b19a200dc647805119520084183810d0fd6210c0b5806d00e20f2c12b8955256e23041268bed002900f69338014804b0084394899a8043323c0298cd700a232a401280710096540c66a81eb16a2266c01b8c8f00a6335c0288ca90096540c66a8071004a07ac05d89630016334401b816b1a26323c0298cd700a232a4025950319aa01c401281eb16a202ec02c83c504ea0054109813301f632ec02a8cfd0ba2172408780210fc61fa467d87f51016217c316803d02ba346403280110c7e07cc164866c80b324ec49685d10b9224ccac989348097323c06c8ced004a095c3f08cd5062a24aa01bcc0901b233b402a8cfd00a6335c0288ca900de323c0258cd5006e01643168d190c7e547cb66898680b3323c0288ca9060e04343f4805319ae012c66a80d919da0c7c099800b19a20f0402a8cfd00e207ec9ca862d1a32085c22d961d25ae0052025c2612a0500de67d8051195204cc07d805519fa01dc010d475021d002e1e081ab02fa00840058cd500e200940f5805319ae02ec13a80150426037464780511952015467e803d19f6115403b8036807b015467e80511952009c039862d0876346428f8e0680170144654813500aa33f40298cd700de01c401e821100b233ec0608c8f2a06012c12b87e90016278c68340c180a6335c0288ca918120984a818c8e80b3014c66b821100a232a409a805519fa07ec22a80591812189c13091770942344a02ccc8f00a6335c0288ca900aa33f4037806d00e201cca81825700b2125c098402180aa33f40298cd700a232a4037806d00e201cc64781150c4e0374060801500423354a8182570016066402c402180aa33f40288ca900de008403882751efe002c0ccc49719f604c64d68d12822b0c1c0288ca9191e04343f4884b007604d402a8cfd00a6335c5da8d19022a33543168cfb00ee109208ac30700a232a4647810d0fd2201c029942919ad0366029805119521d5c09880d9022a323a06cc02500e20c1c3288cd503d6) (q (ReplayFast.packedGroup 6 0x59dc636410d81be0012008c04904360c4ca28810d28aa1fa400898a892031b5489848fb87e21e6247bc7d111925a6a472c7b90aa123762e38c34918b120424187be91831794c1248bb8b7e22f244bc44b2a0104ae0958568912321fc88a454387fa150ca88487fa69a51ea251c5eb0d8a11fc42684a30351211616d801510572b444f943bb890a4c8206cc5e701b1094e1298163077507fe415887f108a07fc2ef8ab683ff21fcb4f884503fe125c55f8ac1156e29f4272800d0af604748418e69267204b243fc84521a22ae443f8abf008a2afc5608ab511031394440487f8bb62ae2422c1ff157520ae0ff87bd108907fe42287b110565a7c42287b103fe1d243a38abd1582019c53e8abf156a2adc2e8890083ff21143d886d7156a2b040338abf0e32523c2e888e111be22a443f8a3d0e5a22443b3894f158207fc8688abd13aa140c19a489194fa1dc40068ab7222a399a0ffc44b231e113ca80891703fe145c037487f911e29f45608b9b2dc22af4448891490bf5e54a2c817690bb15dc55a484d8b8217145754845908a4b4456148458eee31ec5608ac3109a23f4422484d908a151446a8497159e213456585df18d1213641589d4908b49dc55b482b9586204c55b90f11056210e3908719149a000c591482b97922ae240cd34d266e4d0a409c58b08f1202e396942e85631b3c3b8874d089e112c02c891b24120ac462048078b8e52f20fbc4e5228904e628285e30271075e0fb81d69007077cafa945f03ee58da3fcc3f115811fd61228f1a8fe74ce41c247f1a8da4f74a4291f30b420e123f6c4e50fd7176c44047e587e25b3a153c2a7050d0d6e179872d2b420d6c89d47e18716078cae0469f85d2458a17fc2ff0d3d1f7e59a8ae48fb7051ca6647d9a3b225cc77b45b181d216c23e6c5db15d11f2e0ad82e9078a23dca9544a38b8211fc27284a28247113c22581230ad51e4616d80148897113c225478b91b660d23bec69d0d2e03a488c4757886200d2243c65f090d1176176839e8017002c22e45bb801616ea076c00b01d91d4e00587da8493002c12446e58016312a0c3c00b030d1b3600589568d7b002c5e6469f80162e7a347c00b1739192e005864a8a87002c2a14683801620aa12ec00b04b919b6005963e80c7002c031405d80160172320c00b0c8119ae00597668cbb002c7b74655801662e2329c00b137d19460058bce8c9f002c493463b801653b2318c00b21590a36005828c8c4f002c9e645a980165f8a2b7c00b24c5153e00589488a47002ca6444f98016529a243c00b21a5116e00584f8872f002c488438f80163efa16fc00b17ed0a3e005944e83ab002c49441cf8016503a0ddc00b21f1057600594248163002c14740a18016194a045c00b12710226005918280f3002c9f8407380164e1a038c00b118901be005919680db002c243405b80160b7a01ac00b00690156005808880a31c64354877d11be223c47088a9114a187c36186612496545439a96772dc2013c0ae86e3028a11f46fe868f10160a4c0dd81f0809f1b0c3308c072a1a1b8a013c6ad1915002e005896f009e0754045802700aa01442b5860d0141014e84d97cb20f9002e04581d509e6009c039800b135e05da005c08b03aa116c05897370016016c3ca806f00da014c027805100e218444ed8b512e9a1c04383839905c60dbc203899312d2073cbd9407380e6016c005899b12d25da44bb4073804e5b72005c0730116016c005839b1336263435486c50c62000c4958be32da601e44a1896f0ea2162c2b740798e7a17a4a8e400b80e6016c3ca806f00da014c02780710f6a266c4c9898d0e321aa439986c500060e64495800b05c601e400a92eb109a0f9415b400b92aa009c95d82fb12860de4027800b00a23aac0c98e2e80e746bc4aa97c10d7a46bc0398b5f07ca016c4c9892b120a5eec4c6408b804e0754037804f00a25334050407380b6250c4aa848b1325009e02d802700e625fc045899b071e25a42e585bf12c625dcb6297cf2c0e059c49583c112de25541f89668871f009c039897f0116266c02d90f112ee17044b1957b07820f6c44189548117170c2e685cf12ee25a4a3e896280e7009c0ea807313360e3c04590f112d1022e039899b004e07542e8808a871f25dc2e4808a80e7055402d81d500aa0144058838f0ad618444b7898d08b624ac0398977072e11fc045c4f312c501ce02d873d1326055402a8167011625542f4848b05d2148c039445bae6e12ba1c7c1d50162185c0b697370f2102c630580b0843b2eac56985c7153901ce4a190a91231009e027805102a6016c0ea806f00da0154013805100e6629c0da856b0c22087484f85e7138e13cc878843b2eda26d210ec05500a217a473790790a9e4252058c12b0c4e5cdc3c5405b9346016c0ea845b0c226154045c07100e619d40278051131a25f410e40798792241202dc9a300e201e402d85a930aa0154029805100e624644c3898d128607bc93b867512fa25bc0068f9518fa3e8202dc3ff00b501e604580b107820e3c1f198c930aa014c027899b130e26344aa894312561b0c03c89190dae5f9416188dd132502c6058838fb19226344aa8943000625a41bd899281636324bc2808b17c601c4037838f00a202c44a58947001a23a2058c05300a239047c6833d1fd5022e5a8806d00e2) (ReplayFast.packedGroup 6 0xcbc17995c4838753ac29441bd8bd22b5a0cec7b3000102b61ea82f50e5e02b4ae2933b0c2906666d28d711afe305c6d58b7908c6087c01c965c8157606c05582668317478441f939a82f708fc1e385db02b643f443983a511121bc4471929a82bb056c2ed93e3029743f446c91a710e5051e38c88ed11d6223c3e1935909d9051616382c923a1050e2429283219a2d1c36e86d1123100f616d803c827f0f8ca138000827b2a1c08e8af6825f6324201412d95ae17145ad41298eda227a087c76d115504362b98afc820b2f7c13e40fb87d2066207cc3f11851037e08b82ac8023021c00840dd8e3a0c5a06bc77705490356350877c81a309140eb40a58ede26ea035c08113bd015e9db918f0456113c225856b06c61b4426f82b5040a1d34904807d2a9d011e3b680a480271dac13c40118e5610dcadd8df2800b049c096851702064eba000c0012072011c00090391b1e00440358001207200147208d8f01f604cc5ea91ff021e118c22f846708b21f8c81890252082409c31287ef0996214419981c31f1a0d0c19e901d1fd616c436684048023000400288e88003004c01885eb000a39046c78133007601240a7860d206240fc81e974b032e068c0728ead203a54bc0b59893056a317400a8f8d01b6127c00082132cba409422b8465204e4104a0c95971fd63da425b8010806340fc0028e410062569c002974a808f40fc2f6903c8063062c78f40139e3e40fc13d8005806212c481f80311e3e004c02381851d5a015c00280d10c362bac87881012d6a04bc9e28b6281a3015c018861700ae011c009803115d614ec4c8817c802700c478f903f037a147cc5780310c32004c81c814b0a3e00143c94057800a00c478f903f030a55c47564013806215d430b9868800b00c478f903f01aa03e481c85f530d200148128057206240fc0188f1f01f240e42fa814301be1514c59849b207900160029027207e00c478f80f9207217d406a854501a2125c06b80132061035e0a180df31662ebc2c340d1800a409c20884690ace00c478f80f92072050c81f85f50a8a2f5421d872b0a3e52d402b903101be62cc08280d128b6092435c956881a3317424f903c80af0014813803100273c7c81f84cd031e33c2002c0311e3e03e481c8143207e17d406a854508b2626c43a8877109e487c91d8441204a004c086903100ae001458a40579e3e125c25a81d318b9001608690310a8a03e481c845900623c7c0a180d5207e17d4c4d8875109e48ec812844310f6015c00280dd01ae03447db8c5d04d633c202bc20f0cce051402b9041002a18b410c8f68821b151407c903908b200c478f814301aa40fc2fa989b10ea213c221863d2476409443d885301be0434277820f0cca430482040f980623c7c81f80f90aba158c5ea872b0e2a52d49148191084d041601884b081f300c478f903f037a62bc06ac0d50062186206ac0310c2e00c481f80d50202554cbad84c90216481c5dd963c81ab00c40bb406b8a4e40f2023c03106b23c7a018c03101aa184c01890391b1e04fc06a903108c640fc2f980470a8a626c43b921f00d63ab40b584dd18ba33c4aec903c80d7055403540d581aa1f6a035cd8f1d5a40e481f806b2079035602380312072051c81e80d51d5a451c6c7816b0a4e317423c84f315aa1284812847129dd0356023903d207e00c481c8d8f00d705542de85a70a4e11e45744047806240e481f98a11d5a54640828d8f207a16dc29385a726862ba2018c031207a40fc02398a11d5a169c30690310bd6051c5ea934d2a3203e408181051b1e16dc035851f01aa4094a328365033a407206acd8f207e169c24d85d3033a223480e87e72816086a035cae90a5656e481240478062183481885eb028e15142c88561204e115c0238071002a038403580eb02ba449411b8f8d20821b8431f84ef25fa110a023d03f006217ac30690310a8a1584813806b008e40740b58214808f3fac2b09027006216442c58545207a183481885eb028e363c09e806b02d605740238eac80d740f44238c5c808f083c03f8d8f007651fc423902518ba011c07080d51f6e551c678404788ae01343e0965d109e125c20696848063629c0948561204e40c422b8047009a158c2a2814717aa48a403b81030e5a363c01d896b002a03840bd9025247621544b98feb006204f4035417b88e6089a023c90318ba05ec6c78129024a15848138563028e40fc5ea84dd19e2069480e95e906be0d8c4b58feb1f1a0054442813d0532011c2298455204a089ea3285a0842b06747564129828e0854094421b821e04f47f54215b1423ab481f8105042a0394bed8227219e2d8a10ac19b19e100c67f58215043e088c10d81451f1a3edc8208f69006240920a2cfeb043605147b4442786be407213dc18b1c8109aea2d8bd504d609ecab64359a07a17c481f41bd8be240f20a2cfeb044618b482040638c96193ca5985d4806306f43158bd500623fac706901d00c65164a5a8ead032a3902031c3590c9900c63289039028a0dd422f80f9005200c420f8d8f00c65d64a9f827518ba109c250903c884f520421344918922512a48cc6b70e5610e4a9b9283220e475216ec7492369070e26586252b8e070c16e405788e203d402b491795f217a458c4915ab3e100a488c003147d243690e93a1080d242e35b83ba920b))) (q (q (ReplayFast.packedGroup 6 0x1d7c46587c3216e10e452c4137801a2bba077c81f0f62147c07781370aea00345918a8d16362c9457e8a4b16d61d7c30f87670a02417a09bc6151aee03a423895d100a903be28f8771139e18546bb9493095a5d3c1ab8fef2022068c71440d380525cfc1c84075900201d40d28191197901d6671818d1df500a60148074810b0f54b21407587aa01d2014c009103e0024014931127261a5c34e83b104a254a40af8c3f02fa59e4608822f01a61974691402d80124f9a014d36d00130ff41ff8085001200a401683d502ed00b61c881752a9200b46578ea7031e39f2016c02d197e0614675402d8302066c78640298012021401483d902ed00a61ba8c3f001202141ff83fd0f620a5c014860b001a001c2de821d013e26e40ba954909ad00a63d883fd17560dd4004808507fe1e941f287710c2a1384b6e8a9d0052045c0ba8177014e0eac0778371005a0d9c4c0840480530b6c04f81c70b9213cc5d94009810a0ffc1fe87a30f4a1ec43b885eb0c22183c0d881b303865524b9396dd01961a5434b802d0052135495b9331087a0e4413782db04aa2a7414b8bab00120f2c5b78c4115a60874af995b517fa58b443c88e110c20b144528c0b13f500261fe877107fe5c9c34b92b7052e0b6c1c880cb00524cc434a84d50d4e55242f2800905aa0f040d7970b033204dc430851b1d3a3f4462785c7092104de16d843d0e321dfc46f886f25a62b4c29d8663041e04dc2178bb285ab0ffcc5580ca826f002470d8fd11fb2313c09b846300722762137c3ff07b20a2c347946d011e114212ac69505b608149338b49070e1724af98bb2840b3a547d681971c15070e308808507fe0ff43d287b105aa070c1028255256e1a8c26d425585b60e441d4926717660e342e485d11692564c1f341c38c2202140e1820582e60f64a57818683870dd416a860f038608147d983ff05b602141fe87b116922a741708412840b02141ff83fd27ea08142de8b488387183c16a81b30362184404283ff07fa1e8c3d883ad24ce21845d98a090e3211fc2e492851792238446c810d10ae469c9048753052e09549988367005220acada80bd2e82229c0e1819b093909561378255032e066c65143ad86ea0b541d6820587fe0b6c0d981b10c1e18441fe87a326624fd41b38029241230fc05e95b5188e08121d6c3ff05b60b5404283fd0f62104c1de860f010a0ffc16d84130b460b543d882e18c820d5a16ac7a52ce908b617a832a83af0b6c1d48b49021a17947538ceb032638aa042c3ff07fa1e940aa8167075a0ecc04286110c1e06c40d9952f004a0cac0eb822d052e2a74b3a82558f622eac1248ad305ba210c43c86c7175a17245e48c0f047627d2124c7b117565d045d6422d8f6259d41c8822d06ae0b7429d84db09ae468433182d522de5aca116cce92022068471441d7875a02141ff952f036605ac30887a504920b8411696a709b502163b883fd07fe0eb412a87a502c60ed404281d705b6059c3d88153059e2d2420692670b922eca206c3ff0f4a0eb412a967487cf20ac57741d783ae554c077861484ab55240be408582be0ecc1d6816707fe0ff43d287b122620214329917f0616552412a828a810b1e8c1f287b1010a554c0be954907cd02163d8861502160f9c27083910f62045c8cf81d724620d9c053808529de1016102839106ae10145798bab1aed101646d928511c2237c42b88292dee2c2c5438c3714890f9e1c88153292e2a741decbab0b922eb21c6d66b1d490e1e752924d20210d9e23c881885b30f7416c436587f230721afcbf9145d004e38d873300264c1c172959a801f003c2cc435988fe062a1a1c6992e350cf636c8538864f096c46c43178bba15ecb6f4311a60202ec21441338246463c227844b25b2135c2b594b10c2900ee099803a86170d5c0a942b9a21608bc89d42b7846e2f8215acba522750ab61c5838d00a90a961c38655265900ee024803b24d90a6621880b300690a0642c84ea84f7140c2ec85bf25ee2324431871b300e0dec9839227002614bc11182e905e252b213cc50b275d04e6399871d0d5a198409c96772dc2603c3ad82cd05961f1a135c73b1c0909a639b8be50615099e39985cb0a0620cca2e402389e65abc24280232be50256b0380948497237c47692f8812b123c3b986b72a5a4c2ca6a899709e6130428c8095021210d4a5b86272bce092caa4422b85fa5ed20f2cc13165504b620391dd081103ae15b8b3705710226c04909f04d2419a037c06f0d725842037c28b01d60924a578247077a0c0c059828100de099c04498a709ad01be065806f2641022614580eb049213ec12383bd2ce20bec3ba95af235a09ac181826725aa02240f281b505024cc48d986132ada0f9c10e812d15d235dc98c847100b904b6113812d0bca08aa113c5c72c8907960d5814f036246cc59798af202a2eac5698a9d0bb647a41134089ab5e02240d887bc8113091c12483bd0606099ca57828b016600d438380eb036a02244a681e508560172044c71304620224246841c84d70534a8f4267a35a0a2c1238249077a1dd4a578303016600d420b84750e0e0d9c2088281129a191cb27424982d60a2a113d03b044e2932115c357213d089e6d883112021086e0de8c8316850866c238b72842b62bc0018b12840b2b545d68d7683af00940be41d3864e) (ReplayFast.packedGroup 6 0x6c40ea8af115d223f456a41d58e3e15e4585973115c106c656085791569027604e8a1a811f14640e68025030a0034016874b0ee21b545b396dd219e008c0d287050e261384308878f09ea13dc085879f24ca023c0e18a1f14562874b3f89090db606c20e1d0cf0e2600940c2800d0daa069427a87050ee21d2cb6e810b0f3e499427b8109091e00b400486c703862ad4578807b14820ab40b281d503ad07360128185001a00b43a580090ee217940e68ab515e2287c574807b0d8e1b54b6e90cf091e29040d281090e0a1c4c27a84f702160594156879f03aa49940ebc82b06320e0c0db41cd8bca06143548767005a1d2c19980090f621dc40e68ab9161625d44b88a230daa008c120807b07da2b641ab8a45291e01444708b07053e5a64c3341cd805a1d2c00481c314362d9cb6e90cf00460f940aa8a1d2e3e07344f484151421070e0c286c70a320094006874b00121b545b396dd00460f940aa81a509c2184427a84f702161e7c0d88ab300f65c7c51f89f1055a0a3c0ee905a83631aa42e8948f11c222a437181530cbe24fa0d2d6dd0c2a54bc47c41998d8e5e2a0c2c02d004a0ccc0048b23157e2bf45778b6b2d3e28a41f6818516125b74011815515be5c7c0e6846b1211061639b85c70bca435c20d81db2176232c17888632326596cbd596b0805b00943a58009005a2c8c53d8abf15fa1c6439b8185031f60a45144185830a2c245e48adf02b60fb420d82e9149646ec28880d513fa0f1c46191e7039506163a587710a1a51f4b4f93a115be28a452586af2f2500b6878802d0012063c56088430309063e0048025005a1c640c28ab715722f240c6d29915650616012802d0f620024b4f81850d525e4c0c0818f11b243ac0c693c0831f060400487b1306a063600181ea830b4a645108a23179228720c0c003148904de00187d6805b1d2c3d8802d021f60a4516402d8f62009458080091652000c39b8ac3149e09f4174871d08362c32012c0090f621dc4b4f802d004a25442c58c25087a043c09b8b29145a293c13e82e9161a4e9c41d88a51816048c58f41378b16309421e81371456284417495ed078a238446c88a521d6302c513881f07ca0e840aa815b0b7a288a09bc6a907da01ec5268719042e0b943958278821f1dc401289510f620024016969f14f628a452597930d5e040e94e8ade804b1ec4004802d2d3e009453d8a2915de0fb40818b092dca056cba090df2f5a2b7c52589fd2376145c06a41038b7a581c02f815515be07345254025805a5a7c0128b29145a2bcc38d8085161a017c082408587da2bccb98802315c50096012871f18890096016969f010a027403d86c707da09043b6802502b629148dd802306ae2b64be888e1102210544fb8c6716920994255849881ab0f743f080299fea00a2012d69f013a01ec06a8a4115d246ec27f951700490356b4f809d0d8e090406a8b0b0b8e303c0118ae081ab0fb4b8f807b01a627dc52283dd0fc246ec91785170a2a00a4b4b40d380f61db42e38503248614c4be888b511be236419a95ab217502765118a1f02b65d040118a1c810b1aa4b4f97790b7a481c02f81f507ca055423e88db0f164b8446c86fb05d2043c508402d95862afc5608085156a027401680cba1a22ae2016c7192d3e286c36385c722f61984016409d95861c64b4f8a1b0d8e1aa44a9894f0bd60b241638123157a19848688ab90b8e5f44a8a924b11c216042bf829311521b2cb2e86e2810b5a7c50d8ac1157e2b0c3b88951147a021416481230b16309421e851f0e321b1c35485450bd62af487887350cc2302c11a8ab91142228c45283810f8622dc46897ff0dc662cc3ad40858b16309421e969f14362afc3548ac1113a00b60918abc80531afc05d845b0fea19b2012c02315a90026b9f8029001202140e28025005a0a5c00481550052480cac58b67153a0034b8a824928f62b4a016c009010a00a401283750f62562c04e802d258a042c30a872f14150276ac5920302aa5abc9f3931105b60b3c0698860810b002409b80090fba46e401480090ee21a743d7870100ee185406a80f680530024308802902be06cc0b6953923624da40c34029813a032a012c029004a0214077c3d5045902160428025805200949e1816d2c850096014800901de4cc49fa802502061d24b8183be81df00a41c880090c1e184407791b914c602740c0869d0f420efc389856d217a075a0c0ca6323721ebcbbb8749048e075a065c6d50b3e136a04ed1b901ca032c36a809d2eed03be0778c892a5d03be0af816d2a72061a069d267021a2d2445c8bb2805303bc004802901a6525c09bd58b2e7e467a077c029001203da014c029001203bc9e181370c2a562c9a681c4826f03543ee40ef8012562c0698029001203bc388809b103e032c085920300fe1854105800d151a04dc08e81811c5617945834181823a3e0c71585e5146904de5198f8316f903beb9f89828053577c8dc969f233e002412686d7103e46c41e093970e625a7caef80d300521ec407781370c2a1384266947b01be2d545ab8b5b16b2297c36182ae81bf037c7138e2b0a96388a09bd1b107824e5c398969f0012207caef86d70f6215d40068b23026e26c40c0871d151a1d7c58d8afd14f6232c464861f0ece1f0ca8990b70396141456f89fd223a2c220c0ca790e32)) (q (ReplayFast.packedGroup 6 0x8e40d18abd2c5251ac36990a907ca197c35284d105ae0b0c09641a38e3a1ccc3308c0b0c8659dcb70980f0eb610fc10983812d3904e604a812b15720014562813703222acc09097c1147a2ad43b48ac10e3a56bc4f785e72f8623bc476986d156e00dc0ac81570a0a223c45486ab0e66253c4a985eb0272141c9118abd0c461d3c3df86d11046197ca10980f06921d6c10f8a7282571ad400281372f8204ac85781a3000a56bc501823f2f8229441748b2b0e3a025458783c10eda4e6c41c883d1112027cc368b02834742bc1e095af012a5f040d18136825756bc0954191834a064455a41a5800a04dcad797c1032204aa0d1c3f11106291458597bb13ed0646abd97c10ede050a095caf515e229044f98b3d2f7502560958e332b5e5f0409b8005012a581c51f8ae50c5e2b8204ac12b000a02543ef418daf125f0c3fc412ba1a204ac28c8497031a5a1421d866f08e218540b696dc831b38cc0908005219e063420487552c1e5cba0c6c6b5072d02568788094830b44045764137af8256bc4fe91af157e00145938a4b078604dc4418b08826f292c591871d2b5e27f48d78abf07860ba40028b270e660fc4bfb40dd911e2084c02965901b904868d78005026e1e1c33783c1024207640c288ed105261dc2458191156e047461b818c8323001409b866f078204840ec818511da223cc3b848b185660140c6d7c114790616c3b8787088d04de09b97c1147104de002866f078204840ec95af14fa226cc3b92332f750486c3b8ac1151e2c8c36297c72b5e27fa08bcac1151e440458e410f846e5712085c7b5000a1ef2084c1df2bea1c1ca5041058456453c4af824f0069040e1f8815b074d035e0ca83a480970b9c38e876b0e7204742828c37104e461402588be813f1cdc28296bb1181021611d824113dd020eab88616809f091417e8802807f00fc2cb8f52807f068c0c88dee80531e043c186ef0de219fc26983a4804f043400a40258ea24dfa011c2e90e3a488a004c1ff143500160118025007e2a0c0048ab505da1ec4033829b0d52009c38c83e9000a29041e2804f25c204740aa815b13ae16f44ea4005804a00fc00480230f62019c55a8a83004e1c6414d88e713e617ac1ee8085051e035c90d80050052019c3b3871915061ce455a89d5005a275c0ad896513860d5ca8b8ac709fe225c5764005804a00fc00480230f62019c55a8a83004e1c6447389f307ba035c90d87670e72021414789d5005a275c3a4872d0106078c00283290e2615b4305860f2a460c2c1ab963d013d035e011803f00121ec40338767004e1c640128a830e722ad447389f307ba021414789d5005a275cb3c80d701060a9206bc0232cf24ffc3a4800900aa0174ae281212f29021617b81dd18a100fe013802300121ec401f8a7b00062b0c548876d010a1ce4527827d0e3a2c340168b0106ce0b72042c58b001900fe0138023001200fc5468085150a035c0018a3881af1cdc53e87190ece57b417488d9057a02768d3850511821a243e8408585ba162c1b3403f804e008c004808507d20bb404e8103007e0b7408b804f01ae0aa201fcaf702b600fa081c0270012008c042809d05da0fa4ac9881302aa00fa06bc09d01ae009c3d880090046021417683e90e32056c01f92e10b16315c0f540d78d5e1aa40818afc813b00240118027010a0fa439c87190ece0474027809d28fa0aa4016c2ed07d200b204ec0270012008c04283e9023a013c04e80d392222b7a04ec02707d204740278719141e43c4154408588422afc042840303fe2acc94e808f801a2772042c0852b162ada042c5e524f60632027c9a9104e30da016c50525ea00b201fc0270e3200243d88afd0d5204dc970402d91821414b564027804a2bc494c87b116520024560802515e243c4585815b00462a3c1f486d505da2c8c57085c9084a27fc01385e510262bfa013cb0b0b921dc48278ebf0f4618e2012c02300121ec428f80670e3e009c0128a8f1582239c1f489ff010a2d944ea89c321a25b742e889d7233e549a012c02300121b54013851f05361ec4033802513aa435c43688a1005a241c4e1402d8a3e4a4c21e92d31816275c9c1803e804b434401240278012008c3d8851f00ce0a6c354871f0daa009cac590d107ca100c4ea85c70a065f4447088d9114a22a48d390eb005a021453e81ff0e72270c2429383009e00fa042c00900461ec428f80670b8e140c38f829b2fa223648d390eb005a0dec0ad97431186270c5b289ec805b2a3c56082ed02b6272a013c00900461ec428f806705361aa438f89d70bca275490196dd07ca100c0aa8025151e2b0447382ed13fe4b8416f80d6804b433c38996dd0212008c901919f00121ec4201848f0a32147c14d800d13ae019c36a87710af20094159809b006a009c30a84d502da578c292832b01ad009e28f84f3099a270c0f985d10c6d00964e886111809008e00487b10ee21d2c012802d011e29ec5948ac315e62c0400687370af214040428b0d0a320414b4f872d05e628b41f686d52dba008c0d2861109ea042c3cf8c05087a499408b96970aae28040138870810b2bcc38d874b010a043a047c74b3052061401680250012023c55b8aff14422b9c38c809d02b6034a04ec1c315ed023e0128185001a00b43a580090f620734047809d16ce008c1f28357212a) (ReplayFast.packedGroup 6 0x3cf44f384fc814b00bc56a8ad9300e176c7a2409f805e5c8c1968f0d1e0e176cb2a409d805e2f0c00391a2811f00bc3ec8f0923ea3eaa023c0470272023c04e8ae72b5e27d404f8af70dda46bc55b409fab5e27d422483071c662adc4eb82e907861d2c04f888f0ec21d8c136865f0d9e208a04fc83929ba0f94901409d811e1124023871d0e6e177c3af88cb1192234c864886b013a38cc0528ab52b5e0ba44f9809f078608fc2aa83a509fe055a052c13901ea023c39b8449008e1c743af88c910d6234c46590c9013a38cc2ef800d0a0226cc2cd90ef087a0294ad7871d005e27bc3b682e917d223da052c1390ede027c53e86b50e961b542478b670f3e16c4b6c409d90d6177c39b871d013a2ba4ad7859b13ee027c8d78ab8813f0ba41e1823f01ae537204ec5df013a15248d78ab4813b1dac04e408f811e03d409c800d013e56bc4fa8ad70e4e19bc8d783c1302a2adc57b810705d208fc1ac409f808e03d409c800d0e3a0c1c017857b0e6e177c3af88d30f8a027c303900d0356279c68684fd0709027e27290f1031d011e07a8139001a1c7418383792b5e011c1e589ed0e6e029408285692af62a741e083db0ed6141404f8a7c820b0c1c1e58b991126068a052c02f060e011c1e585df0af60de407a8a83014a157c5cc85cb0d6a1c94a0b94e6814b0c1c02383cb0a02177c2bd95af06f227b407a8139001a029454e8e3321b229f43b682e90c660f0c11f8a8b0d9e1d1c2a988231072197c1cf83a52e6606545d340a5ab5e0de44f686ed235e2e6a023c0470e4a005c1ed80f5027200340828047032211245f38be50d7602940e18af715d22ae439b85010d3d070e00681b0837f0b1450d4191808e023e09c808f01e9041602380a5027256bc1ba80f5001a1c9400b83c107b6277435d874b060e1dbc224819115ee27dc5748ab929ea177c11f85010eda0ba43198b070d9e154c4118839116e197c1cf898907ca041451141918e3a1dac2df8b3115ce27cc55a8737013d011e39280a52b5e0dd407a8139008e06442bd875915ae2bdc4fa81c3037e4b420e1c5db09ca1d2c3b781ab2fb218143888899112a2adc37491852192248a0dfc02f2b5e5a7c42d85730a69064607a8139001a064457b81b18bb642520c8c5df2129011e05281070af61cdc023818f95b219bc282876b2b5e27c439b871d07820f6c559809f85d208fc0ad809e808f029409c874b2b5e03d438e8307105e139435585c1235e2ae43b6818f09fe18cc58386cf1046197c3ad804711a21a04a82418f801a14f2083cad70b822bda052c0a521e21122052c13901ea029424981072b5e433c286874b001a00bc3b7848f2d3e1fc42dc818f09b23f64bec87ff2a5e17bc1e8418f9056172c5d940a5892600342b4844924e2005cad7802f0daa0294a96828f2d3e216c0df816d09b204342ef8f77062636aa083d5af01ea04e4006802f0ad2112484c90952d3e216c2ef85731fad0276174809c81eb03d409c871d2b5e27f40c78b090ed6041c57e87370a0a46bc55f82e902b608fc1e1809f874a209404f8838820f041c8d78abe820f31d4172850b1612176cad789fd0e4e0c1c3b7839b02b608fc1e183a5107a22249c68adf032231d41c88297020e3a9a0c7d0f101eb04e401780f515de2c24ad78e33300e27f414d8abf07861d2c868859915fa1cdc2ef8501031e0fb45f4899e81eb00bc07a980715dd03d6ad7813915de27f43768abf07b6590c183813915de16fcad789fd0dda2afc07a85db052e404207ac3db005e34341c889732e465cec1fe9369099d018e07a876f005e018c337884922d9069654e90d10795068e8788a9c83236124310415782aa16da09cc02f2e7904de01791d2805b1dac016412d852e38bc08e8a8c8257427c848849b20cd048636288b30dc502963b786bb223500be01792d0812b0b6c5a4801480430bcca7190a9040600843aa402f8cde0f6c096802f07820254ad789f7110627ba017c157005e02161ed8ac0805f04b40c885e702ae04dc35686c502560484399871b2f86460447788a9010a5cec09c80a5156608e411e83e5005e4794b3b8abc814b04b40c885e7026e1b140958733010a5f0c47788a923021c6c0ab86ad02425cec5598139047208f4017890505ad00be4a7895305225f0c476888f11de22a445287330d5a0ccc16582cd014a2af433086432dc21d6cc0781f1101a00ba09cc12b026e04b436281910bce1ccc8c08157010a0484b9d97c1147a5f0c476888f2f62253c4a988ef11521c6c35685eb02720b2c16681a3157a42a4a35846f0cbe19cc02e970c83475f0c476888f11de22a445287330cc2302c3ad980f08b25972042c12d026e5f0c477815704ae1b141ed8a1b010a0b1409c419182ae02541ed8ab882af0f040968095026e055c8f588f307e2220c2238b0a82b3095c430813882af5f041e0812d012a220cbd38a44825b04ac28f80952f8204840028b2b14a25014587866f078256bc50191af158a0ba411f812c82731ab41e0881111521c0c131412d8a061dac002939b107220f49d488891642027c0918b02825746bc095819115662ad4ad789ef012a2ae423f81370d562b04be08a3d0e3a001456287330d8a253c4a981210ede179cbe188ef11da2294454888f0d6a61b455b803702ae056409c86fb05ca0bac45685091436))))) (q (q (q (ReplayFast.packedGroup 6 0x5cb6283c107b6220c51e404d8036013406b83f91421035e1f280032bf203fa026c7950e4e1514017804d0fbe4a44444942f0e7a175c47888af020d01363ca801b0d765b141dd80d6809301340248558822f1b5421641158bbe176c5ba41078036292a082d5af13d5023e017808e81ef0d941af40f5822a2a3206bc0d701bf006c52840c1803600bc86880c121e231ecc5795af1c665f0401784490b32290c13b85df2d3e216c9558fd88183123c2dc816701be201424780c10b71037e24791f121a2006c017828f2be21aec3ef880b005e291c5288a4308c2290206ec02f05b621843dd801481af0fc451e40c1803600bc4058a4d21a2055471995af013627ac5288a3d27ae23ac86486c12f99023e58a8047148d01f61f58b0e8067170c0ad85db04222364be886ef0de24e942d6401b805e5cf4017801b0182011c57895d72b5e27fc58a80330e8e4b5c03e8b0b011e5b7203ec5db0b7e1bb47ee8ac1272e2182019c047005e0304578801b00fa575cad789ff162a0c1c8d7866f158205b433a86ed006654b458540c1805e011c00d80c116562c8c2ad8b0b008a2bfc04e81ab162a27244ee8ae0818300bc3ca813714c22b041e0816d1106564c58540a58c3e1b2428440638f76427a00dc01b21a2011c01795af00362c5414790f10b321ad41c295f100c6218426c4085805e1664224909480371c94023802f1616006c052808501822b0406b8af1162a176cad7801715c25bbc4438889115223c406e8b2b01b257ec8ef811703c903760178b15236228ac43083211645035e0178b152b5e29848d191b105b621842a68b22818302140178047162a176cad789ff078640ea042c02f008e2c54ad789ff060e1dbc1e0808505d208fc376818b15e211fc0a18ae0814b00bcad7804713fe2c542e085bf0bf62b8457886bb2af647dc1e0808505d2220c11f939b165620ec41c883d10de2224591804515fe49e44608a8f0d0a5a7c0ac401b805e011c58a8b0b0bb656bc18380a50b8216fc5708af12af602141ed815b1d0a006c31040a5805e011c58a85db1e95027e2ed85e1161d026e48b85df0bc22c0a048d8070b7e46da03ac751101d011e0178047315e43c403a802f008e62bc09b8091078201d40178047160a00bc060409180ea00bc0238a61315d01d6017804700ea2c4a03ec02f2f5101d604f8047060e01d403e808f82da19ba03ec02f008e62bc183809f00ea575cad792d7011e5a7c41880150ffe1dbc393804500fa026c4b9809d23660dbc1b6953f0f4a079c1ce81710f125c9c20998ad023d023e1838047013e01d401798af0ffe1dbc393804500fa026caeb95af25ae25cc04e8b6d0a7a144435a91af040a0fbc36b87af014a0244268808e814b1b5c15d96370966061a04dc02f315e0274a3d407d90321d2cbec4075805e62bc2ad80452b5e1c9c3b7807501365a7c2a1883105b6071c00a81750e96568442f87fb0d6a01f407b87a52aa9026e01798af0e4e1dbc0524075805e62bc35a855b013a56bc393802f0ede42bc8fb83db003651ec341942d01361b5c3d2883105b601d2052c39116da22440bf409f805e011cc57809d13b9023e06f8af8808f011c868808f0272011c07a83072b5e011404f8391014a562c06e95df13aa176c06b8ad3156a3eb40ad90a505563a9c9188c9881bb04e4023809f2b1646bc20140a5813e011c09c80f5008a56bc05295df13aa035c4f98a83156a262c1e188390d6a1c9406e40d78bb61dac28180d70dda0dec4f640d7860e0e445cd8c2b14fa2f2c9f240a5808e03d409c802f1056619c15885030ed602941628a133072289a052c9ed13f6445c4f4409f808e04e407a80452b5e023c017969f013e20acc3398070a061dac02c973f014a27bc31989fa814b1bb40df409f805e56bcb4f82db035613645e1866e811f04e402387490a8a03d4183802f0ede023c04f80a5034a5a7c06b95d72b5e011496b934921a2619c57486b50e4a1b54b9f98072e4e50b466f819b1d31035e02390d102720c1c0238545013e023c07a81a52d3e1d24017876f2b5e011435a87250daa562cb9f986705b62ba4a169807038e3bdc2ae8914814b00bc0528f5321a22a74ad7969f10b6619c77d40a5805e575cad7804525ae4d24868802f153a2ba4b4f980730ce3f6204fc08f06f2011c07a8139005e176c02295af013e4d2406b91af005e27cc356958b07ca0294b4f8059156a20ac57683c3047e42cc37f967681af00bcc0384c4813f49dc36a95af0bb61d24017809f014a5a7c42d8efb105616fc7a540a58bb62a0c53e815b0cb1027ea94939713da284c16d8536811f0c1c09c80f5008e56bc0178045013e023c2ed8f0d1e960e448ec97230b7e5a7c41584d8811f0c1c09c80f5008e434402295af005e2ba4c0391af0cde27545e1969f30ce023a04fc307027203d4023809f0d76434402295af005e4d240528ae9300e46bc04789d52d3e619a052c0f5005e575cad792d7008e04e40229349060e25cc86887490ede176c8068fad300e20ac39291af156a1b5ca16815b1d4d027e183813901ea011c8688045005e027c4b993490ffe02942ed9005201a13943bd40a5805e2b6457484e5300e400a04fc307005e027c9778d0d1e123c34c0387cc813f0c1c017809f014a139441780d70bb62ba4c0386b50e4a485a06bc02f1e1a) (q (ReplayFast.packedGroup 6 0xa1a02cc12300b1015623d815100a9002e005821c833b002c0ce408980160222124c00b17090916005881a847b002c472423b801661d20fac00b03e907ae00581ea8473002c5d542078016081a11ac00b0b6905a60058168845b002c60f40678016019a115c00b284d01860058060842f002c1ab421580160b02108c00b0ff9070600581c08417002c3de420980165e82102c00b165d080e005925883ef002c93341f380162e3a0f8c00b13c1079e00589e483cb002c3dc41e3801626520ecc00b1401075e0058ae283ab002c4cc41cd80162a420e3c00b1549070e0058a2c837f002c5a941b180162e1a0d2c00b1719066e0058b76832b002c553419180162c7a0c7c00b1721061e0058b7a82ff002c557417580162e5a0acc00b1585055e0058b2c8287002c592413f80160f8a09cc00b149d04de0058b4e8263002c5a0412980162a5a093c00b14b5047e0058b4c8217002c5b8410780162a6a082c00b15e503fe0058b6881f72adc42e8aba81bf0c0c01a40dd8016042a06bc00b162d03460058b0c819f002c59440c18e9602de00291e2815f0bf406840a9800a49da046c08d019e0b4c05440a3aea24b2c4d9407d84ee0ba41e285010e46028c39b80b700fa02ba05bc67f0d16233a057c7670de60e9433c90f280fb01f404ec1552db901f604e80a30e6e09dc17483c50ece140439180af0cf219ec91188df0f02171c03e40af813a028c39b827705d20f1428094c3119e236434590eb073e01f4bb49876813b028c1bd85790e6e0274c5782770a02151400280af001609dc2a287230a020274c5780a30e6e15e41bd80b7078a0ba43b38679244622fc46f88cb0f020874b2d40b7800a0ba41e280af0cf60f943d687ab0d362f12057d303119e187c5f5800d1551028e04e98af04ee14040518005260602dc3a280af119e187c62640b78a022aac30f8741119e02be3548b22814709dc17483c50a021c8c0518ab10e7a3124baf40a384ee5b4cc3b409d84ee0f1428087230a8a17ac2bb85cd2856166446f809d01462f9409440a38a8a028c39889a715621dc405783e516cd02be1e2942b11b243ac8d382e9073e23345df868d143227b445d82f91545028e1e2942b11be17342bb82e90ece14043918be52445027613b85cd078a50ac46f85010ece15142f585990aee09a2048c897231e113c051408f800a059cb36408580161f3a039c00b18ca2cb2026c00b027d011e0058c14808b002c580403d801602ba017c1632575006e1b18126802f002c3dc803c80270b6c098400b813a006c009800b0209004e00595af000627ccb628003002600bcc57800b2b5e005c3f689fe802f002cad789f08027002cad780c113ed002e00d801300160304017801715d6290457491af156a2bd4b628ad508fe213457784e502b603ec1c98a832d3e287a00bc01b0026005c02380031486011406f4047818200bc3b78107164e2c4c5848afd2d8a1d24285895115be487454680fb157d004e3ca81388017002cb6280d7002e002c01798690026011c02687350e72601c2df851f0cde5b140178073001e06c2039ca691476016453a404d8e3616fc28186bb005e013446588d3230a21943e28091083e176c2d596c124e90136b6292270cbe011c52193b71492243c083401380165b14009400b805e61a40058017009a004c1ef851f01822bdc56c89d50d661dbcbdb85170a2a03045858ad90a3e1ad43c685a900e62c240fb8b07005e1dbc19e82b080e700bc3dd404d802e002c017801307be1cb40608af7010a5dca009c0c100362912005c013001601cc02686b30a3e00bc00b98af07b65cec00d808f01ba2942047c3fd2b1603fc57f4013801601cc026802f30d257ec01798690f2a006c1ed973b07f207940098a108017023c00580b7005e006c51e8a4d0e6609ea05bc00b016e037a005c08f016e005c0058b0307be004c57f400b80e6023c05b811f0ede5edc28a87510a3e1ad419e800a823f0f7c06ed5af005e1eec06e80130aa102de05b808e804f0b6c01340b780e6013400b80b715fe1acc07fcafd03ee56ac44040b7809a02dc07f86b303ee027207fc61f0d662c8c56086c3047e5aaa05bc073005e013405b80591639035e00d8a4c816f56ac440809d8d6a12bc0834073809a1acc28f808f00e6027406b8c4d0a3e07dc14d409d813a02dc039808f009a005c07f80858e92021207fc6b315fe2bec0fb8afc816f013404780b730ed021628f80848017002c28b85a880e70134047809d016e01cc28f80d70fda0a0a06bca8f01f62b02039c51f30ee1ad439682f5221a0f5c95887470d9e56bc060876f01ae52bc039982f0a3a5acc90d8673267659e463c40d787ae0bd4958872d221a10640af81630b5102de28f84a304ce2c8a04ec107011e0134272801b0fd62932047c51f005e62ba042c6b50a9d0136026801b002e2b5c51f851f005e02dc1ef80850a3e00bc05b85bf15c2270c5598ae515be562c2008059143a2b742ed90bb1192243a026c01b147e00bc28f80b70b7e0132042c01315c1013601780b72b5e1ca498695f92e8e0ff407782db17660824b9484d8802f00bc00b8215011d005e00b97c10182006c52285d7148216fc2a28084802f006c06082a90036005cbe080df149602744ee801b149628fc4498a4c802f1c9c00d8545009a22c44449291166a) (ReplayFast.packedGroup 6 0x1de01281b30c1e0cbc88482b280d700940d98039069a02041aa860f0c1a1024026962522120ab414781f90b2a11cc03580768103009430780c92d3e0134197910903660aca01cc03901e208cc171407798c6099c03ac9c515a900e6012827b0072183c306807500fe08dc114838b002a01343ba82fb18b21a5c34e824d223201a414e8395145101d6012827b0072053c1cc81d30c1e18340d580770102165423d847302e207e4159962528d60a3c133807480ef01740124039829e598c01c802504f6183c306814f00ee415c9ff810f0b3a06e48788b7280ef009413d923327ce0e4203ac395011100e6b44802504f6183c01c801520ae01a62a885e9021900e6b44802504f6183c1fa803902da05ac25b403984f628349b6839080630f9c00a4025a99e5544072820b029e47cc13c88ff036a575cad380cd12e61cb400a81fb004a0a449f38343066201a40188075246601dc823905918c2393423282210072097c0dc8a8d02320b4203ac951269101a6396831d25de01d4b3c4025829e47cc105801512e61cb40da80e504f215d40d582c92ea601a41ea83dd063a59e44028025022501a60a791f32b4e23fc018808d00d20b0407b408d802a41646308cf50442097c04642c980064bba160c56f29e50afe56f81d7131e2b92100c105008a0ebc06b40e5840209e4a4591fb08f608dc02a80e5029e16843e486512b86043c4a8893117b20d0c40242b3855a0e2c16c83dd08ee11cc0fc82ba84f3053c13c81b4822707dc5a4823d07de17642e1811284f30acc13c9678857b0f1c4fe42bb802a318c5d9427981e21cb44b3834d06aa0d44aa893492b0248749dc82790d321a845c442b39a1a5ce214ac0b305fd080611b829500a905261e38200824b1ccc3b4850126ea596c19b88be803717ac44b844f231e112c02b85170ad6006c24293310fe503261fe827a818f1b643a884f32cea4a4c06380c9087a1114a6d81ed06d60dcc0a482ad0732049411796250dc900fe01f85fc854f440454641799ce6427c0cb8ec0806b000c02640118d7255140b992a104e20044218805d006a058c0bc41df8d72091c180953903be57d41538fa6856308442e485cf14d90abe52a8ad52ea22962155cb8b2ea10aa6a4797ff15d10a7e1a08644852f07ac5224295ab02235c0f2412f84f6001409742879e024a1a109d59b2cb5038635487670e6a1984361871d088e60fc37c82d702423b341ae828711da084c2fc80e107020c242a38360850f1d9c330871d088e1be4766835d11da148418493a884ff229445486432cee07b416184be84df26a447583c5282a479c861426d801607be06e91e2826b04d486241cb88fe16ba04cc26f0132148c585409981322934067826f07b2037416191ad15c2071400f88e114561b1c35483d905862fbc28482951a26552414541c58b925df4585409984de0f4c16180dd235a000cb798217051601bcaa480988343095c137419f8bc243520c9c00b272d05be1ff827a825b09fc06b40fd801602da047c11d06f238ba005c7490e9605bc002819f07fe002c30b934d0c32014e61080fc8017067c1ff80532a5e1d2c3a493f502de00140f7870b0e02023c0778391025a003429e8193001640640d08cec8017002c54e85e5213d064e1c88e2f001639ca096c3910259014e0b7808f033e1d2c3a493f507fe05bc00281ef0e1a072c00681c5027a179476280530326345c266861283972a3408e81c59cee179495d8094833f09ec0b7c16f315e07bc3a58749151204740cf87a321e22c142f2887f1ced067e3a3816f16221d2c58a819f0e321c349e589f9038a0f041ea81cb16da237c44796e1162507163a3816f16221d2c54481ef0e921c3495883b726c609b4512419f81ae05be0b7874b052e07140f782870e9627b40f785df053e0f0484d870d25621d2c3a487a320960ee49b18e690312067c7a2952f1a150a7e0f785df0e961d1c398903507aa2a3c0e68a8b1472431c46f888f136e19845464297838a05bc0f7870d27961e8c14b85df21350a5e0f7874b050f15ec54741c58e961d2438681c5057e4f2c9a695510f460ffc61141c5838a1d243a5934d057e55448e38c22838b1d2c3a487a302de07bc0e6833f0b321cbc9a69551237e27b40e28155150e170c9d5888911c6431c51c416f8e961d24143934d01ba05bc0f7428783de1d2c3a4870b0e020a1c3d185df023a05bc84d96a12a1615dc61f853d15a50a1e06e95908507170c1a5427d8b861734574426f81ba004a136cb7f1bfd07be13681ef0e922be20f7c26f0e921c340f783ff279627d20f7c74914421d243a380050e9609bc4fa890115ae01145428afb15fe2bf40f7924b18f6172457b427b800a5642137c26f0e961d1c3a48a8515f62bfc51083f3102a2bf2137c3ff04da1d2457c8005251509b63a587470e921c341368afb15fe1c6413789f504f6288495883c10396237c44783d507965b8457e427b8e9209bc148802684df09b43a48aff0e8e2bec3a58a850e6209ec510826f15f909ee38683ff279509be33086a92cde25ec0f788a5249623442fc89b684db1d24022402781ba009a099c47f0b92222c29f4091812204ca134c5d90b8623d2133c3890db2086c3d48c6284cb0bec1dc4263aa36075a12ac4c703990946bbe81f4849f170c0bd41f783ee1e4210ec6930d42))) (q (ReplayFast.packedGroup 6 0x2045c097073602040a18a8d01ea0bb49a78b128103025c032814301020e6c1e28aef057a0a340f54081810e022c55f80fd2e7e2c4c04080bd10da2a3404b983b164502f60328aef012e050c94680b0811701a45934087812e17942ed8069164e2c4c0548afc80d3019457780970bce050c04593bf00d245d43cd86f5010d01a6045809700d2220c55f406981164efc03480970bce168c0a183c1157e2b7c33b826f057a2c4c14b80bb01aa1cb4179933d02fa1444012853c8117025c2f38143011645d4058408b80d2025c2f393ad23be022a043c5c92792222491f4069810e2a3403480970bce050c9da917515bd01ae0358142816301a456f4097812e2c22056d5a90a1a1cb4a6383dd0a822f44aad4097a1e2021a046c2fb2f1e059c9ed855081172c6c8808a288113050c03485f6810f0194577407782861dfc035c069141101960a1806b0b9a01dc55f808700ca2c24483806d02f61f4a032c06521a22bf2043c06515fa01ac2ed90d1161101de03b8a2900ca2bf403581430e3e577c59396e71612140c1358e0516361cfc153407780d601dc58485db0286435c47593ad164e0194040cafd00ff037493b4077b08a019603b806b0aee177c0a185cd164e0194584890721ae2b7c4369279151a5cfc55f806d02f6292c0e789fc80cb01dc0a1806b164e15dc2ef85cd0e3e01fc3c088df11c6219c43787c52f1a26cc300841f151a1384b9f8abf00ca122435b84ba80cb01ac2bb81430b9a1c7c3c088e30f8a180427088df10de2b7c357848f0b0a5b64b4f83e5087a28a487786f700c901fe035807702862c9c2e6871f00fe2b7c94388df10ce21bcbc689b3083e2a34b9f8abf03ea4cb415e407f8782050cbbe8abf03ea073c15e407780d615dc2ef85010286173438f87951a021cf4a6f92fb04964374584886f09c215540c493890d621abc4fe9325057d01d61f8826e80d701dc59380810e7a01ac0a19755161101ae03b806b00ea0e6c10c807f164e050c38f81672efa148c1e089fd0d62582c54693db145101d655f8077164e020439e85e907e2050c03a89fd08661e6a03ac077164e020439e85e900fe28a403b8b2707e22c4c0a1826f0f36292c47587c3291e01d456f407f80ee2c9c58983f900fe020418f88eb2192021c0a196dd16ca055446189fc810f01dc593808107f20c7c47587c31806050a040c06b15f901fe03b8b2700d608640a18abf09f2148c525960913f901de58980fd000a147cc64829a80eb0e3c88e406d82b623741e282e90cfe19f41d2883f2ca101ae0358b270286434458485c70a06179c98a8b2280d702a4589406980d24334941823108721adc242891903d24a54261834f0da25f9c387837080d343340f0928308721adc1a7853b0e1e144402d806d0986025c89780c280771dd42859283219a1cac638863101860c949c24039a7b631cc0fb4031a83e033a015c95302b625d2012c025036600e4018802b0c1e18340a7803b037608cc2c8859508e6475c0e981dd04ea0a3c25e8c63043601d201dc069004a183c01c8001007600c4015860d029e01acae1807f13ce01da03fc1f50476201482b81b90bce034462a8acc80ef090c0d9805d224a03ac142406b8056053c01281b3054901a601d8039006200ac204824300d2534c0158039004a00ec018840900d25d14203835506a6183c000860d029e098c11d81f500d6162c2c887b70732318c057816b052901ae1a6835518be2fd4095847328ca4c146404069804a06cc11992b30c7500ee01c802b00de03c40dd89e727fe5fcca3640398056053c01c83dd23ad00e6015814f007608a4117807f006200e4012860f0c1a00ac03483d902e20c4403586970d42090c88c8805081206e4823905318c2038c24f8a3080d700ac0b8807f010e1ae4045406980fe021c01586910d3a05c4045403b87ba0e6201cc02b004a183432882372b86043c058805506460c742148765125e1d3c99686b905121a84a329698806300c4012827b0ee200ac3078039046608bc71887a70e021c34385832f128100e6012860f00ba63249ff403180560f74012860f31920e42015c039045e0094307814f07324cec191805d0b221654239802b00762eecb448015006201a44e2403b804a183c01c822f029e0e6419181b30b7600ac000805d08e616542c8933b0c1a021401d806b02d62714040807717e20d6c0bc40819a722e840cb835b1a5901de2958bdb1d660d6c0cb8c4280d711cc0fc8c63156601ac1ca82bd026d01ae56b85e900e500ee11781b305c500ae0128039045e0174239814f03660e6419185bb2676183c306969f0e965a243d386912cca348c01580bd057500e6012860f0072162c2c8803b00e206cc156807704f60134b7382fb18b20934035407781520134b7383fb00d700c40fb8551012a5d5c009403b804a1644038858b0c1e1834868810f072200ec05480ef080d00ee13d80ef246606e482982a3048a171c550403980d60e44183933b041e053c9ff859d004a1834307810f007202b400193f5080e2f1c386870b2212442c2db8abf1612056c01d85e515f900ee75b8ec31b9e34d461680db08ca00ea035c039069a02041a883e5004a183c0a7806b07f60724b44828f002a07cc03b8399139e009c009855103ee025403492ab10861cdc3cd85051b722fcc7bc830d258d) (q (ReplayFast.packedGroup 6 0x599c35c8a6b02aa4aec4d2870726f1014e2f5826d0a3e014c49e8a710b922f245638a6b2ff229da029c44711d61f0cbff8a4480231cac1ec94a300210036076800d0e321c74093400d80a603b402d82fb15b2179c51f800d03ad016e00580ed15b2014c36280ed00aa197c330805b044e2b5408f86b900de4f2c1f28bb70af24edc56b406f8e0e1c3417d92e480b7014c02a865f02e61cac02d9817294600bc3ab405b8d72014c0768173048e1dd417d830100b604c4093812906f201543308079023d016e02980ed147e0bec0768b9901da2b64180873301da0f6413480550cbe004456d40558d8a179c236405384da03b4572400d84da03b457293cb07ca00bc06a80ed001a09b407683d900c2085c00581df2842197c008400d9802085c4b0895d01c21cac56e804f0e9e016c9de4007801a43440028bc304da001c02a8053000a2f0c006817d00d6552202ac17702025e52029c20702a50056029814d01e6006c06e83e5041a13d4279866b00e2449411780550716030400a808701260fec0378099042a4d9c04a987103ee179c2e484948127102402686d92fca090c2648093043a4a9a049c1710d720a22043cfb3051e02bc026405581ba01547d98c7b080d0156029814d041a19ac279801b01ba0e4402a80870e1a478c11240558006085c0bc405380aa014c04993392a9a015402998af01ba0c12049c05500a662bc06e84f1257a0c12029c055003603740498053099a03a404e850b2ade5e44384800312810276001839113ce04441fd84fd006a0f34a59405581ba185c0a884f300aa5b6c86882170671015600d80dd0c2e0544335822f09ee0154001839118460fec41680348063176c0a5801c804307dc46a81570d8a008402683fb05f64f6c0aa910102ce0644068873b0bce1e5c47788eb114a4614018804521b604148c0939903ae031c1034031806e242c0eb402183ee23540ab86c5006206448808035004100c60fb88d502ae00c404e93e702d102760fb88d502ae1cec31e830703b21ab40f181d505220ccc8c888ef11da2294454888f019e1984b3b81210c86302c82c82cb059a115c30e8f6d01864134ae7875d1fe61c6c1918105229200d2018c1d903ee23540ab81d503c60f941fd8159006a041405280d1232223ac8648031013a5f32018c1f700be01141fd88d502ae0f948c888ed111e00d408280312326033a052c61f0d8a46444779803115208fc475873b0d5a02940ad888301f226ac01882f105de231c16b980f118a115c1668280804323540ab815907e20414369946b2152008407e877301a2140c05c40fd8e9e055c0ac83f1020a243427f80b900be0114c1e85e911da154c06740b982b20bcc0ab80d12ee2220c1038217078248bc15b911308b602e40e8402197b20082018c661006103de16289ee81eb2aec55a898f156d03c638f975110d24fda01cc0dd007103ae39e85e30e42274a005c00b0346033601d80cd015203c41e5827b07ca08e406a80fd1746096c1b4801a817b006c00680bc819b2db401d8771001608e48788a9d0bb6170c07a8bad01ee52cc136823901d62e8c066824f13fd03de00590f1153a08e443c80f701d65e745d140f784da00ea07ac03b001643c454e847f04da08e42e180d501d649fc5d1403b81ea00ec00d40f5b0ee002c2f381a2807761dc005823901aa03d40868a9d01e21bac075803b175903d65d489d280fb1abcc19400b822603d400590d101ee0f2c0b7807c8017002c1f28ad304722db4087827703ea01f45cd942b079623648759813255d044e54e810f15a608e413b806d1735043e13680f4801703d413d800b0dbe5d4a005c0f50796002c03ecad3047209dc03e8b9a821b0f0412840f581ea61dc5698239153a2ec4baa40f7811603d686883cb30ee03d42f4887908160d9406e905681eb123c3b9850f01ba3ecc02640f181d608e41e580f1149a28e438c80f5175a03dc5b685c3307621b43e180ed26f627aa07bc0eb01fa08e41e580f1147204742f28a4d0e3203d439b850530ee38149da8b6d11da21bc2ac843d132e2eb207acbc9047103c607582390e4203c40768bc9175903c611c83c913fe0de412a40eb847207ac1e28b9a81cb170c9e840e3890a13cc4cb95f32a92136c36891a12cc9037e18080de8017002c5b340db839a5d44541406f87b201ba06ac84311b501a60ad8068819b170c0ae404f8d72013a064c1f5052d02f60029842816317040e540978daa136a045c0fd025d0226355819880431cb4010408782da0ae2035c06b041102063b8811680ab08dc02a4077800a4702035c005251d01a687e83a30cfe43fa032c5d70a91009ebbe8260803701945778027157e006c04083d50179006e013806902862c9c5258abf01fa1c84b9f80771626238404383d913fa01ac00d81931451006e0588143012e01a45938081067618a457e8b1b0036562a043c081017901de040809702861e043bf85c30111009e0138077012e056c040806902862c9c0438a4b04f602a439082e907ca2bf4970867d0f9501de01380970102050cc008afd035e02c2013c06900ee292c0138b2680ef020404b814305d201dc33f867d0112170c0c540778286025c04094c311b2469c87588731625009e040808b017a0f743b889510e96025c0a180dd10861eac46a807707ca0c9c01340bd81ba) (ReplayFast.packedGroup 6 0x54c34405983ae1c7c01b8c2f137a0f04bbe8ad88093179caf04037806e012400a85e715b1012655981d70092056c03a93b12e12034c56a404980f600de55983f101062acc038804915ae1d440eb805904de29349eb88eb0f86021c3958263149a1ccc0eb80d5006e2e4c10882e526fd021e04181d7156601641378a4d27ae23ac3e182ae810701640248ad700e21e5402f8083040a018a041c07100b2012456b879512a207945fa405980e2012456b8ab30bc262bc04180591689020e0eb86c923221e644758a0713520a3452a40498bd21cf40eb879b11da23c4433886f0f8a020c56a871f0a020124c5785b3131e173486e931f0a66051c570408380e2075c559826f0e7a1e6c56d88ed111e020c52680d5240a537c32f8a532b2605840b281b714ae198400d408380e215140eb8ab30e7a1e6c47583e115b623b44478ae10e3238f4a6f83750c6a0f041ee8837140a0554056407180e22a0203dc01515b101c6559848b15c101be33e88c50faa02aa00bca3f103a075a009c26d0f76003400b8095047a004c2ec8b4a80bb1dc436b947680b72aec03d8a2480ab433c029c70b03dd012e3a581ee807f03543bf402582ae2c0c57289091655005600a90cf0e161c4c38285192dba05940b0848f240e3ecc3b980dd009600fc0b6800103ea0cac48e8754802b433c38580b70e261c142479207051e3eccb6e90f10ee60374204840703fa012c1b797d3002a0092025d7d9010500960128612805b17940ad85050e6e0bb4016811d07d24ecc413886d068d00e603f80cf00722c5458585c3022a1aa4136805302b600c4a5f804a80a709b45604039961609b45608aff0bca09ec1f280050072033c136805300962d944838ae080a7000412d83dd11b202d4526404b805e000c578403993fe03740678b0b15fe068401c804b162a09b446a8a7f014600d4564404b84da07fc05e8ab280732bfc2f286a9049e056c1e3823f162a04cc2c69159149a000c05e8ad4806f03543c0402f878a0322006d54500190046285858f2685003600d826d001a004401b978e802309b40068b0f01da00bc06a826d001a004401c81552dfe2b944ce97ff0b922f24ba088d91606469c0588ac700b22c8201cc26d001a4aec01bc2fb30ed00461368b2a801b00bc06a86a901da1b14006803700220f94b6490bd02aa0fdc54a8aa30bce17248d4401187b2004401bc26d07b20bec5dd8c7315c20714bc7815515322c2a008cae1038a4e44547400d87b200bc06a8011177600dc22388eb0f865f44bbe800d0b924d6401c82a8806f00441ec8bbb07ca5b24c0e90bd02aa5b24362802f0d52179c8d486eb0019004601783d9006e00441f2960d2d92303450b4011806e1ccc362805307b200bc06a86a91802111c47587c32ffe4d64bbe82a901ba2c144ba897101c20044583865f0ce619c402e8c848073002c5828ecd0cbe004201bc02f01aa03b41ec8037088e23ac3e197d12efa003201bc3d907ca583450a402f81da075c1ec824700aa53cc1f2805b0096148c136803902aa033c029871d0bd61aac0688c31006e00bc766812106ba0e041bf84e703c607541b0402f8096148c02d805507b2034412394f307ca033c61882fb005e05cc32f8661036e197c049405580b6012c29180ed00aa06940df817f00de179c32f873f0a46069436291810022042a037c05300aa05fc173805b0e7e03b40df86ab03e2079c0258523034a1b1412b85e707ee46043cb82d7021623bc4768099115220a4148980f09c2138c273806f043e0ddc4ad406f87ee4f1c0388afe80ab016c29180530e3a002c02a865f0016021c02d804b0a46014c076806f013a003409480d900222b52037c65f0a4605cc0e382e707ee1ae4008844715d201bc4769377005e20a40cd83450e9a07b432d810908990276334865f0e661c7436285eb04ae179cbe1918111da2084414888f0ebe027417383f7278e0d141be8c370b06046c43e91ff101225e418d409d8022041a02ac0551d9a0fdc0e34093802203fa043c05b00a61c7400582351d9a01e6330819080e30374a7c404b8096016e1368156809703b40eb83d901da014c291805b0d5601c4c348aeb036211fc02583e500f20704090407982e6091c3ba865f0cc2063c35c872b294601e2025c1b10e661c741ec960d217a080c0ca815506f20fdc0258ecd262e061c32f8661276e0922038c3d901da148c02d80712796583485e82530406055406f822d0afa23bc47588a9230a5384058865f15d210c4c0b407189ca1aac1ec80ed0a46016c39986c502e60f948b8812111de197c4549811058601c4102872b302e0a2ca51829880e31b141ec80ed00a6148c02d873307ca45c447788a93022215c35584e5024219a413687bb033a12940388087007203440aa8570810f1b14399917111da223c41486690e3a0e6c12b83cf108209b47d381c303aa0734172837d028901c61f286c507b2095c1488bbb0722067c0d6814103aa2fea02dc26d02ea06940df8b150d8a11fc2e086ab09ca06a442b88a926c2604405382c30515014e09c8a4d04da03b402d852300a6003452e8c3b14a5016e526826d01da0f6402d977d056228dc46c90b1088e294202dc26d07b2016a029c26d07b2014c02dc3e52c1a29441fb8a3880a7035413680ed00a60aa446c91a72162111c5388a651792)))) (q (q (ReplayFast.packedGroup 6 0x9cc03f8af68063008c012801700220374c57927709ca176c2248e44804b008c1368021002e004401280c10072275c47e89d4804b02a4011c01100621b1401280230042005c6068ae9030227dc86388fb11b22ae48588c192daa2a1c86d8af6806300940118021002e00445878af5140617240018a5107924dc446c91a721d600c492e8b0321b661da012c0230042005c00886a9001a00945878af5158a1724001802f14a21c843c288d9234e43ac018cac5002e11fc46089231606204c58c4025801a008c01080110d5200940188ae9148a2ae4a6188d921621f9403a83f1160a317c8c897f9160d00c60088c0d002d009600880230042005c0018c0d15d1008e0118011002e174401086a90ece52f447088d910ae22a48d380250062241cb33847f2dee055401d8b810bce5d0c0918ac516420bec36195fd25761b9c12c8a028077005c0088031120e179cc3b403180221aa400b85d1297a23648588021161e00ec00886a9002e1744a5e88e1004a00840188b07123e2c2a018c8a900221aa40108b0f2e4a603a012c021004a2c3c00b84e100221aa42e894bd11b242c40118031012200eeb6a8af6806300840128b0f00221aa400b85d1297a238438f8b07232a0f9400886a907e230f455c86d904fe2c2a012c017004a0044483853108fe1aa42e894bd11c222a445288d900460084595987700622c840918b8080632d844d080110d521d9c32195fd00a259dc14986d9145d009600b80110bce241a011c51f315e0044010809f0f76005c2e8909e8043004487880150042008c13681670f762c6457a85bd011a2c0c0518a9280470084878805515ea004400a8b192ea2238c3e288df111e238445488570e3e005c2728ac5134226743dd803d0d521d9c5959145300e2d8459086090a263fdc5818599004a140407887371c7a2fac1118669004604ecaae402d844261fa010d0f1002a00f400b802115d64344573831715e1008686880170f2a005404d8011291e236485888e111521b14b01879723be2be439f8afb29c22a1432f946b18b5004606e801104da0084c648066804300443ca826d005a03740f4803480230374067815700c2004403288ef11520114010803129c200fa018c0310a8a033c32f86610075011606781570062004403288ed111e1514030800302721c740224011806215140678061000604e438e81570e661b1406e80d7002a03442f3879711da223c008800d004201160e6800b300a5b8432f803b80a60642008c0cf02ae1ccc36280dd0062018406b801501a2179c3cb88eb2192162c001813902b2011c01a82e911064e9c1e081c30e561ae400892db009e10dc35e825d01664e8a018c061019e1cac0ab80450062035c001813901ba0054068803b006a00843ba81cd07222244047403b801a040c0ac4031808a033c030800302721c740ab873301ba15ecb0f88ed11d6223c8c2872b1c7a012c902803b002e197c3308021009e00c40c8959304e20284637946b2ac25c4a030c157019e041403180d700d6011403085dd0cbe164a035c105019e018c06b81570e660194476888f244e243c32f93b703210196399977480c7033c0ab80632f8600542f380d080c704140ab88ed111e0194031804480cb0414067972100c1018e00a80d1019e1c6c39980dd00c615d422580790eb5018e36285e72302610c00b4061820a055c362854500c6018400b820100d623ac8c2978100c901ae41a8065802a0342031c105019e15e42a280dd2586427406880150b31018608280cf0af214040ab86c501ba0184c578063001a00848cc81cc80c703740238b65004101860678661032204142bc85010a8a1c6c399876901ba17ac2ee961f0b3223b447588f117d621bc44792230f86049403282e501b60344010946b039e5e3c0e1813903ea039c0ac4053a76e0112025c00302721c74a6c875a804f009c02580530b9a09f4b038ae680a717ac031404b8d5217ac3dd947d213e170c58786c5009657ac585404b8b86000c02940278d5217ac3dd804b213e009c001947d03022c3c39086c5128a014e1418c5501da2ae2013c5eb0f76427c2e6854504fa2bd4a96976302aa03d459e913920ae20dc4f983c1004d012e2f587bb0c9100fe0f4801680571b1c2ed88e30f8a23648d388e11152215c35485c30b461394254920b2dee0224c088e450c0a1b8c0159543058e244a01bc0030026170c09f822b05b6176c0148a1b01ee3ed2009c5eb0b46170c009402982b6170c0a58028805b055c025802c8063011494880d0805b01540688031008a07340ac802d019d00c63a480b721a2562c0ac806b01a2005c0e183e50d56090436380d7271a04d46138886802f075c00b8ae500da2a0406080371566014c56c815b007e00bc00d8adb00c200c2036c0371566014c56c815b007e28fc390801b0d520fa49714053807e43c451f801715ca00dc5598ad500da015456c403f802e2b94029803e80b31aa4b8c403f8036000c00b8ae52376270c01bc01704da2b9200bc01b03ae00dc00b83e507ee30cc9f38a3f15021c845dd93db22020f040b38add15b21cec2f389d2802f016456a80370aca01c4bc488eb0f86016456a800303ae1aa401b800d002e00fa038c05915aa00dc2f085e7037a2ce486d858b2ff20d9c2b58b3b2dea2cfa02cc1d70d8a01642f0804915b2) (q (ReplayFast.packedGroup 5 0x4a6400240078022170c00585db000e1a14361801d00322af446c91a70b5622f427f8897156d001e00885c3000e008400985eb04da1eec01185db000a1dd4a59824d0d523d3caeb91f5004a4adc18a80cd202900960aa816b02da46a438b8a0280474f6c5dd816d1e9d008600385db0022170c0028019090a238c3e2860509c24c042ed801911b242c40058021031a2b12010c00b13de176c00380110b86006447187c50c0a138430188d90fee2384452881711be0014242801f0bd61d9c36a802100062ad407d8503012e562c05f83e500ae135415081a7157a10f450d840114fa4dbc3a1829e804308ac09f903a800f176c00885c30016001424b81ab0042138427485ff003a006400f848511be236443391a72162008c5628007156a140c85a80590a5a14bc240841f004a009c3f49887060e037402640279096108a012c0bb00820202003c003260200d4115813f000e0c3a011c5c31532060c07240218bb60044002802104da009a010c5db0022002c354801911c2238c45487c50dc6197c010927515810086005800525062ad200fc40f0021006600580110b86006200ec26d0022176c013800480335d44be888431569005e00281e913d5002e00284850b4600440ad800b0006005c1038a9900320164019824f15ea287c02e89f28033002c00198af002f002c001815b073600140088b650012005c04280730b8e2a6200bc0050016000c00886a9001213cc5b2815b092e220c4ce89a114062bd411f94070e3e010c8ac913d2486584c47086f30d0a1204241858907da228440886f705de0bc44cb938100de006421e86451641002e0ad839b000a0044017801700161c84174801d16ca0024441814914050076008839b005e005c0058005090a004400b82e90e42056c1cd80051106016c0a48b1900ba27e2005c00b148d005e2ed8028801700140088b6513d6002452886c511f5002636a8077017900160088017004609b40128003000a1724004800b005e0074523827b01520f9452185e500d100760ad85c90e4201f446c91a721d61bf41f283e904f61614544400b8012005c011826d03fe022c55d4009802e004400285c9004a000c011826d001607fc0048a3d006e007c12b802a8017004400b80050b920094001802304da00bc00e88d9234e4e32002c0250006008c010802d160a02a400280c1103204f400583911c5d00b60118011004200940c08721000609b455c8c55002e173c0ed8a23005a00c6b4f8a86805b4a1c46c90eb11c222a442b84e50b9e1aa41f485a508ba4d44343868d30220a1c01684a6804b008c010803115d200440128b052ea2005c27288e30f8a) (ReplayFast.packedGroup 4 0x245624003800e002c0008abb000a00440018ab700262ad4baa873b1835004e005800100062adc0028007253a2aea001c5e700221b1400280070016000455d801f0d521cf4bb4951d156a000c5b2822a800300642f380130002436c00e400180020374066839120310076000801111b6001407680190d8a1aa42f3801d0b8e1e7402480c50cae0f041f2815504ca095200ec8db148227cc1e496092a3a582c50f873b030a2a0a000c3d505ea000c00880190d8a004c1368007000a1aa406e98af001a000400e8ba900424f9c90883e50bce5d540aa815f02c603bcbc4936b15e21de42438c848043000cbaa8844803b003406e83d500061cb4362975d0ade53cc42283e500910066136800501da006406e98772eba1542009c26d0b460014008801d004203b4011801313ea290c86388d921622e045564013800a03b400886c52ed220d4475802500262902012c7c30022431c00989f2804700440038af9025a03ac523402180220074003800300422be4bb48aea80430f5417a8005090a13ccaf980e3049a5d7495b816b056a185200ec26d00221aa4581801900060bd41ea8af5100e237c447801c803309b4002800716322d9450184f30022294486388e11022006200ec2131655006613680050022294435b890b0792518c54f8a2e8027))) (q (q (ReplayFast.packedGroup 3 0x27b2007c00930ee00240098b1900160014003801116560064a3e81cf15ea07d4c0385cd033a003c84c40198012004c58c800b000e00440398035009a067457a805f001e2e0c9764013802a001a005c007001200543dd40078012000458786c5000600445858733097200040048a45161e00443628003000e23ec4fb40098ee2001400486d5085d0026004801100020154574871f0ee2000c00294b313ee239c01840098002015400480dd01290026001800100aa288c00886a92f262914003c1cf0009000e0008ab900aa000c003800115720044562801501e9001e00080ca80071084000c0050016001c0008abb0006) (ReplayFast.packedGroup 2 0x5600280072c0e004428f800f0012000c1f8801301360aacc57400b8022003c0058007006a013400c805f003a27cc4fa898f00290076008800f0d8a23ec00140198022003c00580350d8a000c00c89f329fa2a0a00cc01911d61f0c00880070006501cba88015802a27e200cc011001e1b14001983711f6)) (q (ReplayFast.packedGroup 1 0x14bb1800700060004002890b0129001e0068003800a005400582570006073c00b4003802200140018007001e581c00480750026026a00bc0171481) (ReplayFast.packedGroup 0 0xd80dd0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41698 : (runProg 6 (evenMask 217) (s41698,get4 s41698 0) p41698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h74 h78 h96 h103 h110 h111 h114 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s41698 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R Z7715 u111 111),(R u1 Z4 1)⟩,⟨Z958,(R (R Z5125 u32 32) u96 96),Z958,Z958⟩,⟨Z1597,Z6725,Z1597,Z1597⟩,⟨(R Z2475 u64 64),Z7220,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u68 Z170 68),Z3733,(R Z7833 u110 110),(R u68 Z170 68)⟩,⟨Z1121,(R (R Z5431 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u53 Z1888 53),(R Z6886 u74 74),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2726 53),Z7301,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4138 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R Z5623 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),(R Z7023 u110 110),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),Z7434,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4449 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1410,(R Z5813 u120 120),Z1410,Z1410⟩,⟨Z2258,(R Z7126 u74 74),Z2258,Z2258⟩,⟨(R Z3181 u64 64),(R Z7577 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3566,(R Z7744 u110 110),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R (R Z5238 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1734,Z6754,Z1734,Z1734⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7238,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3786,(R (R Z7851 u64 64) u110 110),(R u65 Z218 65)⟩,⟨Z1153,(R Z5484 u120 120),Z1153,Z1153⟩,⟨Z1942,Z6912,Z1942,Z1942⟩,⟨(R u117 Z2750 117),(R Z7342 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z523,Z4254,Z523,Z523⟩,⟨Z1319,(R (R Z5646 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2137,(R Z7042 u74 74),Z2137,Z2137⟩,⟨(R u57 Z2953 57),Z7455,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4467 u32 32) u96 96),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1470,(R (R Z6168 u64 64) u74 74),Z1470,Z1470⟩,⟨(R Z2294 u124 124),(R Z7158 u74 74),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3242,(R Z7630 u111 111),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3602,(R Z7768 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5342 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1787 u39 39),Z6804,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2634,(R Z7256 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R Z304 u39 39),Z3837,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1181,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1181,Z1181⟩,⟨(R Z1974 u110 110),Z6936,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2806,(R (R Z7394 u64 64) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4318 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1355,Z5685,Z1355,Z1355⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z7071 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u57 Z3013 57),(R Z7478 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4579 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1500,Z6501,Z1500,Z1500⟩,⟨Z2350,Z7176,Z2350,Z2350⟩,⟨Z3325,(R Z7663 u110 110),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3696,Z7806,(R u4 Z152 4)⟩,⟨Z1093,(R Z5378 u120 120),Z1093,Z1093⟩,⟨(R u4 Z1834 4),(R Z6855 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2671,(R Z7280 u111 111),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z353 4),Z3877,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5595 u32 32) u96 96) u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2030,(R Z6978 u110 110),Z2030,Z2030⟩,⟨Z2878,Z7415,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4423 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1381,(R Z5764 u120 120),Z1381,Z1381⟩,⟨Z2224,(R Z7105 u74 74),Z2224,Z2224⟩,⟨Z3076,(R Z7511 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R u114 Z899 114),(R Z4721 u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u78 Z1546 78),Z6668,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u15 Z2411 15),Z7194,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3382,(R Z7685 u111 111),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z7722 u64 64),(R u1 Z9 1)⟩,⟨Z967,(R Z5134 u120 120),Z967,Z967⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6730 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2480 u64 64),(R Z7226 u64 64),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3739,(R (R Z7837 u110 110) u111 111),(R u68 Z174 68)⟩,⟨Z1125,(R (R Z5436 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u117 Z1905 117),(R Z6896 u74 74),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),(R Z7306 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4154,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1289,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1289,Z1289⟩,⟨(R u57 Z2099 57),(R Z7027 u110 110),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2935 121),Z7439,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z711 15),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1420 u32 32),Z5822,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2268,(R Z7132 u74 74),Z2268,Z2268⟩,⟨Z3199,(R Z7587 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,Z7754,(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1740,(R Z6763 u64 64),Z1740,Z1740⟩,⟨(R u114 Z2600 114),(R Z7244 u110 110),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R Z249 u14 14),Z3800,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1161,(R Z5499 u120 120),Z1161,Z1161⟩,⟨Z1949,(R Z6916 u64 64),Z1949,Z1949⟩,⟨(R u53 Z2755 53),Z7351,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4263 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1336,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1336,Z1336⟩,⟨Z2151,(R (R Z7050 u74 74) u111 111),Z2151,Z2151⟩,⟨(R u121 Z2979 121),Z7462,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4498 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1474,(R Z6217 u110 110),Z1474,Z1474⟩,⟨Z2308,(R (R Z7162 u64 64) u74 74),Z2308,Z2308⟩,⟨Z3259,Z7637,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3635,(R Z7787 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5347 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z1802 103),Z6823,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2646,(R Z7262 u111 111),Z2646,Z2646⟩⟩,⟨⟨(R u103 Z323 103),Z3858,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1192,(R Z5548 u124 124),Z1192,Z1192⟩,⟨(R u103 Z2007 103),Z6941,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2817 53),Z7398,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4354 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1365,Z5691,Z1365,Z1365⟩,⟨Z2193,(R Z7076 u74 74),Z2193,Z2193⟩,⟨(R u121 Z3037 121),(R Z7482 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z859 u113 113),Z4594,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1518,(R Z6519 u110 110),Z1518,Z1518⟩,⟨Z2356,Z7180,Z2356,Z2356⟩,⟨Z3351,Z7667,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3713,(R Z7817 u64 64),(R u4 Z157 4)⟩,⟨Z1104,(R Z5386 u120 120),Z1104,Z1104⟩,⟨(R u68 Z1848 68),Z6869,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2683,(R Z7284 u111 111),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z367 68),Z3881,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R (R Z5609 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2047,(R Z6988 u110 110),Z2047,Z2047⟩,⟨(R Z2885 u64 64),(R Z7422 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4432 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1388,Z5781,Z1388,Z1388⟩,⟨(R Z2236 u111 111),(R Z7111 u74 74),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7530 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u114 Z908 114),(R (R Z5060 u32 32) u96 96),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u15 Z1565 15),(R Z6677 u111 111),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2420 15),(R Z7198 u110 110),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3417,Z7695,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3531,(R (R Z7727 u110 110) u111 111),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R (R Z5195 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1689 65),(R Z6740 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2500,Z7230,Z2500,Z2500⟩⟩,⟨⟨(R u1 Z186 1),Z3756,(R (R Z7841 u64 64) u111 111),(R u1 Z186 1)⟩,⟨Z1129,(R (R Z5441 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6901,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2737 117),(R Z7319 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z464,Z4187,Z464,Z464⟩,⟨Z1300,(R (R Z5633 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u121 Z2119 121),(R Z7032 u110 110),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2941 121),(R Z7443 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z715 15),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5845,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2273,(R Z7139 u74 74),Z2273,Z2273⟩,⟨(R Z3208 u110 110),(R Z7604 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,(R Z7758 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R Z5254 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u114 Z1746 114),Z6782,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2606 114),Z7248,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨Z258,Z3823,Z258,Z258⟩,⟨Z1167,(R Z5507 u124 124),Z1167,Z1167⟩,⟨Z1957,Z6923,Z1957,Z1957⟩,⟨(R u53 Z2762 53),Z7368,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z546,Z4275,Z546,Z546⟩,⟨(R Z1340 u74 74),Z5665,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2161,(R Z7056 u74 74),Z2161,Z2161⟩,⟨Z2999,Z7468,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z797 78),Z4510,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1481,(R Z6333 u110 110),Z1481,Z1481⟩,⟨Z2320,(R (R (R Z7167 u74 74) u110 110) u111 111),Z2320,Z2320⟩,⟨Z3293,(R Z7642 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3645,(R Z7792 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5351 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1815,Z6827,Z1815,Z1815⟩,⟨Z2658,(R Z7271 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z339 4),Z3862,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1205,(R Z5582 u120 120),Z1205,Z1205⟩,⟨(R u103 Z2016 103),(R Z6945 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7403,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4370 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1372,(R Z5704 u120 120),Z1372,Z1372⟩,⟨Z2207,(R (R Z7081 u64 64) u74 74),Z2207,Z2207⟩,⟨(R u121 Z3041 121),(R Z7486 u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z888 u50 50),Z4620,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z6532 u64 64),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2365,Z7186,Z2365,Z2365⟩,⟨Z3357,(R Z7675 u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3721,Z7821,(R u68 Z162 68)⟩,⟨Z1110,Z5396,Z1110,Z1110⟩,⟨(R u68 Z1857 68),(R Z6877 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u114 Z2695 114),(R Z7288 u110 110),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u68 Z377 68),Z3885,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1254 57),(R (R (R Z5614 u32 32) u96 96) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u103 Z2057 103),(R Z7000 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2918 57),Z7426,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4437 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1392,(R Z5786 u124 124),Z1392,Z1392⟩,⟨(R Z2240 u111 111),(R (R Z7115 u74 74) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7552,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z938,(R (R Z5115 u32 32) u96 96),Z938,Z938⟩,⟨(R u15 Z1569 15),(R (R Z6700 u64 64) u110 110),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2458,Z7203,Z2458,Z2458⟩,⟨Z3424,Z7703,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R (R Z7731 u64 64) u111 111),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z5219 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1700 65),(R Z6746 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z7234 u110 110),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3761,(R (R Z7845 u64 64) u110 110),(R u65 Z208 65)⟩,⟨Z1135,(R Z5469 u120 120),Z1135,Z1135⟩,⟨Z1928,Z6906,Z1928,Z1928⟩,⟨(R u117 Z2743 117),Z7338,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4204 u32 32) u96 96),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1311,(R (R Z5637 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u121 Z2126 121),(R Z7036 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),(R Z7449 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4463 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6021,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2289 u124 124),(R Z7152 u74 74),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3233 u64 64),Z7621,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3593,(R Z7762 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R (R Z5314 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u114 Z1755 114),Z6791,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7252,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u78 Z269 78),Z3829,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1177,(R (R Z5513 u32 32) u96 96),Z1177,Z1177⟩,⟨Z1969,(R Z6929 u111 111),Z1969,Z1969⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7386,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4303 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1346,Z5680,Z1346,Z1346⟩,⟨(R Z2183 u110 110),(R (R Z7067 u64 64) u74 74),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3003 57),Z7474,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4563,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1496,(R Z6448 u64 64),Z1496,Z1496⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R (R Z7171 u64 64) u74 74) u111 111),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7655,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3689,(R Z7796 u64 64),(R u4 Z144 4)⟩,⟨Z1079,(R Z5359 u120 120),Z1079,Z1079⟩,⟨(R u4 Z1827 4),(R Z6838 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2662 u113 113),Z7276,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u4 Z346 4),Z3873,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1229 u96 96),(R (R Z5590 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u103 Z2026 103),Z6971,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7409,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u15 Z614 15),Z4386,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1376,(R Z5758 u124 124),Z1376,Z1376⟩,⟨Z2215,(R Z7093 u74 74),Z2215,Z2215⟩,⟨Z3072,(R Z7500 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z892,Z4672,Z892,Z892⟩,⟨(R u78 Z1534 78),(R Z6600 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2404,Z7190,Z2404,Z2404⟩,⟨Z3375,(R Z7679 u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3727,(R (R Z7827 u110 110) u111 111),(R u68 Z166 68)⟩,⟨Z1117,(R Z5413 u120 120),Z1117,Z1117⟩,⟨(R u68 Z1863 68),(R (R Z6882 u64 64) u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),(R Z7292 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z387,Z3939,Z387,Z387⟩,⟨(R u121 Z1271 121),(R (R Z5618 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2067,Z7014,Z2067,Z2067⟩,⟨(R u57 Z2926 57),(R Z7430 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4441 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1398,Z5795,Z1398,Z1398⟩,⟨Z2245,(R Z7122 u74 74),Z2245,Z2245⟩,⟨Z3177,(R (R Z7565 u64 64) u111 111),Z3177,Z3177⟩⟩,⟨⟨Z948,(R (R Z5120 u32 32) u96 96),Z948,Z948⟩,⟨(R u15 Z1573 15),(R Z6713 u74 74),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2465,Z7213,Z2465,Z2465⟩,⟨Z3465,(R Z7709 u111 111),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7718,(R u1 Z5 1)⟩,⟨Z961,(R (R Z5126 u32 32) u96 96),Z961,Z961⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6727 u110 110),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2477 u64 64),Z7221,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u68 Z171 68),Z3735,(R Z7834 u111 111),(R u68 Z171 68)⟩,⟨Z1122,(R (R Z5433 u32 32) u96 96),Z1122,Z1122⟩,⟨(R u53 Z1891 53),(R Z6889 u74 74),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2727 53),(R Z7303 u110 110),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4139 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R Z5624 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),(R Z7024 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2931 121),Z7436,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4450 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1415 u32 32),(R Z5815 u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2264,(R (R Z7127 u64 64) u74 74),Z2264,Z2264⟩,⟨(R Z3182 u64 64),Z7579,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3570,(R Z7745 u111 111),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R (R Z5239 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1735 u50 50),Z6758,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7241,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3787,(R (R Z7852 u64 64) u111 111),(R u65 Z219 65)⟩,⟨Z1157,(R Z5485 u124 124),Z1157,Z1157⟩,⟨Z1945,(R Z6913 u110 110),Z1945,Z1945⟩,⟨(R u117 Z2751 117),Z7347,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z529,Z4258,Z529,Z529⟩,⟨Z1325,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z1325,Z1325⟩,⟨Z2140,(R Z7043 u74 74),Z2140,Z2140⟩,⟨(R u57 Z2956 57),(R Z7458 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4468 u32 32) u96 96),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1471,Z6196,Z1471,Z1471⟩,⟨Z2295,(R (R Z7159 u74 74) u110 110),Z2295,Z2295⟩,⟨Z3244,(R Z7632 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3603,(R Z7784 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5343 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1790 u39 39),(R Z6805 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2635,Z7259,Z2635,Z2635⟩⟩,⟨⟨Z310,Z3839,Z310,Z310⟩,⟨Z1182,(R (R Z5519 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z1975 u110 110),Z6937,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2807 53),(R Z7395 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4320 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1358,Z5686,Z1358,Z1358⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z7072 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u57 Z3014 57),(R Z7479 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4583,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1505,Z6512,Z1505,Z1505⟩,⟨Z2351,Z7177,Z2351,Z2351⟩,⟨Z3331,(R Z7664 u111 111),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3707,(R Z7807 u64 64),(R u4 Z153 4)⟩,⟨Z1098,(R Z5379 u124 124),Z1098,Z1098⟩,⟨(R u4 Z1836 4),(R Z6862 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2672,Z7281,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z361 68),Z3878,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5596 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2042,(R Z6979 u111 111),Z2042,Z2042⟩,⟨(R Z2880 u64 64),Z7416,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4424 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1384,Z5766,Z1384,Z1384⟩,⟨Z2225,(R (R Z7106 u64 64) u74 74),Z2225,Z2225⟩,⟨(R Z3077 u64 64),Z7516,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z901,(R Z4722 u124 124),Z901,Z901⟩,⟨(R Z1548 u96 96),(R Z6672 u64 64),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2413,Z7195,Z2413,Z2413⟩,⟨Z3412,(R (R Z7686 u64 64) u111 111),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3498,(R Z7723 u110 110),(R u1 Z10 1)⟩,⟨Z968,Z5136,Z968,Z968⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6733 u74 74),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2497,Z7227,Z2497,Z2497⟩⟩,⟨⟨Z175,Z3741,(R Z7838 u110 110),Z175⟩,⟨Z1126,(R (R Z5438 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u117 Z1907 117),(R (R Z6898 u74 74) u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z7308,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z436 u74 74),Z4171,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1291,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1291,Z1291⟩,⟨(R u121 Z2112 121),(R Z7028 u111 111),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2937 121),(R Z7440 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z712 15),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1422,(R Z5834 u120 120),Z1422,Z1422⟩,⟨Z2269,(R (R Z7133 u74 74) u110 110),Z2269,Z2269⟩,⟨(R Z3205 u110 110),Z7595,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,(R Z7755 u110 110),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u114 Z1741 114),Z6767,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u114 Z2601 114),(R Z7245 u111 111),(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R Z250 u14 14),Z3801,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1163,(R Z5500 u124 124),Z1163,Z1163⟩,⟨Z1950,Z6917,Z1950,Z1950⟩,⟨(R u53 Z2756 53),(R Z7352 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z543,(R (R Z4264 u32 32) u96 96),Z543,Z543⟩,⟨(R Z1337 u74 74),(R (R (R Z5651 u32 32) u96 96) u124 124),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2154,(R Z7051 u74 74),Z2154,Z2154⟩,⟨(R u121 (R u114 Z2980 114) 121),(R Z7465 u111 111),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨Z758,(R Z4499 u120 120),Z758,Z758⟩,⟨Z1475,(R Z6224 u111 111),Z1475,Z1475⟩,⟨Z2316,(R (R Z7164 u74 74) u111 111),Z2316,Z2316⟩,⟨(R Z3260 u111 111),Z7638,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3637,(R Z7788 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z1803 103),Z6824,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2647,Z7263,Z2647,Z2647⟩⟩,⟨⟨(R Z328 u79 79),Z3859,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1195,Z5559,Z1195,Z1195⟩,⟨(R u103 Z2009 103),(R Z6942 u110 110),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2819 53),Z7399,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4356 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1367,Z5692,Z1367,Z1367⟩,⟨Z2194,(R Z7077 u74 74),Z2194,Z2194⟩,⟨(R u121 Z3038 121),(R (R Z7483 u110 110) u111 111),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z864,Z4595,Z864,Z864⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6521 u111 111),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2359,Z7182,Z2359,Z2359⟩,⟨Z3352,(R Z7670 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3716,Z7818,(R u4 Z158 4)⟩,⟨Z1105,Z5389,Z1105,Z1105⟩,⟨(R u68 Z1851 68),Z6872,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2684,Z7285,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z371 68),Z3882,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1244 57),(R (R Z5610 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2052 u39 39),(R Z6989 u111 111),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2914 57),Z7423,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4433 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1389,(R (R Z5783 u120 120) u124 124),Z1389,Z1389⟩,⟨(R Z2237 u111 111),(R Z7112 u74 74),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7537,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z911,(R (R Z5075 u32 32) u96 96),Z911,Z911⟩,⟨Z1566,(R Z6685 u64 64),Z1566,Z1566⟩,⟨Z2454,(R Z7199 u111 111),Z2454,Z2454⟩,⟨Z3418,(R Z7696 u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3534,(R Z7728 u110 110),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R (R Z5209 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1692 65),(R Z6742 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2501 u110 110) u111 111),Z7231,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3758,(R Z7842 u64 64),(R u65 Z202 65)⟩,⟨Z1130,(R (R Z5442 u32 32) u96 96),Z1130,Z1130⟩,⟨(R u117 Z1914 117),Z6902,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2739 117),Z7330,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z465 u14 14),Z4194,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1302,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1302,Z1302⟩,⟨(R u121 Z2121 121),(R (R Z7033 u64 64) u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2944 121),Z7445,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5851 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2275,(R Z7143 u74 74),Z2275,Z2275⟩,⟨(R Z3209 u110 110),(R Z7609 u111 111),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3587,(R Z7759 u110 110),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z5281 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1749,Z6787,Z1749,Z1749⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7249,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u78 Z262 78),Z3826,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1169,(R (R Z5509 u32 32) u96 96),Z1169,Z1169⟩,⟨Z1962,Z6924,Z1962,Z1962⟩,⟨(R u53 Z2763 53),(R Z7376 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4276,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1341,(R Z5668 u120 120),Z1341,Z1341⟩,⟨Z2162,(R Z7062 u74 74),Z2162,Z2162⟩,⟨(R u57 Z3000 57),(R Z7470 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4554,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1485,Z6344,Z1485,Z1485⟩,⟨Z2321,(R (R Z7168 u74 74) u110 110),Z2321,Z2321⟩,⟨(R (R Z3311 u120 120) u124 124),Z7643,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3647,(R (R Z7793 u64 64) u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),Z5355,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1818,(R Z6828 u64 64),Z1818,Z1818⟩,⟨Z2659,Z7272,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z340 4),Z3863,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1208 u32 32),(R Z5583 u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2022 103),Z6957,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2845 117),Z7404,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z595 u74 74),(R (R Z4371 u32 32) u96 96),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1373,(R Z5705 u124 124),Z1373,Z1373⟩,⟨Z2210,(R Z7083 u74 74),Z2210,Z2210⟩,⟨Z3061,(R (R Z7487 u64 64) u111 111),Z3061,Z3061⟩⟩,⟨⟨(R Z889 u50 50),(R Z4638 u124 124),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨Z1531,Z6549,Z1531,Z1531⟩,⟨(R Z2370 u14 14),(R Z7187 u64 64),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3359,Z7676,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3722,(R Z7822 u64 64),(R u68 Z163 68)⟩,⟨Z1113,(R Z5399 u120 120),Z1113,Z1113⟩,⟨(R u68 Z1859 68),(R Z6879 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u114 Z2696 114),(R (R Z7289 u64 64) u110 110),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u68 Z378 68),Z3886,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1265 121),(R (R Z5615 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u103 Z2058 103),(R Z7006 u111 111),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2920 57),Z7427,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R (R Z4438 u32 32) u96 96),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1393,(R Z5792 u120 120),Z1393,Z1393⟩,⟨(R Z2241 u111 111),(R Z7116 u74 74),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7555,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z940,(R (R Z5117 u32 32) u96 96),Z940,Z940⟩,⟨(R u15 Z1570 15),(R (R Z6705 u64 64) u111 111),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2459,Z7205,Z2459,Z2459⟩,⟨Z3427,(R Z7704 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R Z7732 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R Z5222 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1703 65),(R (R Z6747 u64 64) u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u111 111),(R Z7235 u111 111),(R Z2505 u111 111),(R Z2505 u111 111)⟩⟩,⟨⟨(R u65 Z212 65),Z3762,(R (R Z7847 u64 64) u111 111),(R u65 Z212 65)⟩,⟨Z1137,Z5471,Z1137,Z1137⟩,⟨Z1935,Z6907,Z1935,Z1935⟩,⟨(R u117 Z2744 117),(R Z7339 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z505 15),Z4214,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1312,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1312,Z1312⟩,⟨(R u121 Z2128 121),(R Z7037 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2949 57),(R Z7450 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4464 u32 32) u96 96),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1447,(R Z6028 u64 64),Z1447,Z1447⟩,⟨(R Z2291 u124 124),(R Z7153 u74 74),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3234 u64 64),(R Z7622 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3594,(R (R Z7763 u110 110) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5323 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1760,(R Z6792 u64 64),Z1760,Z1760⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7253 u110 110),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u78 Z274 78),Z3830,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1178,(R (R Z5514 u32 32) u96 96),Z1178,Z1178⟩,⟨(R Z1971 u110 110),(R Z6931 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2787 117),(R Z7387 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4308,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1347,Z5682,Z1347,Z1347⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z7068 u74 74),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u57 Z3010 57),(R Z7475 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4570,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1497,(R Z6481 u111 111),Z1497,Z1497⟩,⟨(R Z2346 u110 110),(R (R Z7172 u64 64) u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7657 u111 111),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3690,Z7801,(R u4 Z145 4)⟩,⟨Z1087,Z5361,Z1087,Z1087⟩,⟨(R u4 Z1828 4),Z6842,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2663 u113 113),(R Z7277 u64 64),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u4 Z347 4),Z3874,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5591 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R u103 Z2027 103) u111 111),Z6973,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2866,(R Z7410 u64 64),Z2866,Z2866⟩⟩,⟨⟨(R u15 Z615 15),(R Z4411 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1377,Z5759,Z1377,Z1377⟩,⟨Z2217,(R (R Z7094 u64 64) u74 74),Z2217,Z2217⟩,⟨(R Z3073 u64 64),Z7501,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u114 Z894 114),(R Z4699 u124 124),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u78 Z1536 78),(R Z6628 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u15 Z2405 15),Z7191,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3376,(R Z7681 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3729,(R Z7830 u111 111),(R u68 Z167 68)⟩,⟨Z1118,(R Z5414 u120 120),Z1118,Z1118⟩,⟨(R u68 Z1864 68),(R Z6883 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2723 53),Z7295,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3963 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R (R Z5620 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2071,(R Z7015 u64 64),Z2071,Z2071⟩,⟨(R u57 Z2927 57),(R Z7431 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R Z4442 u32 32) u96 96),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1403,Z5800,Z1403,Z1403⟩,⟨Z2248,(R Z7123 u74 74),Z2248,Z2248⟩,⟨Z3178,(R Z7566 u64 64),Z3178,Z3178⟩⟩,⟨⟨Z952,(R (R Z5122 u32 32) u96 96),Z952,Z952⟩,⟨Z1590,Z6714,Z1590,Z1590⟩,⟨Z2467,Z7215,Z2467,Z2467⟩,⟨Z3470,Z7710,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R Z7720 u111 111),(R u1 Z7 1)⟩,⟨Z964,Z5130,Z964,Z964⟩,⟨(R Z1601 u96 96),(R Z6728 u111 111),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2478 u64 64),(R Z7224 u111 111),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z3737,Z7835,(R u68 Z172 68)⟩,⟨Z1123,(R (R Z5434 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6893 u74 74),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2728 53),(R Z7304 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4140 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1282,(R (R Z5625 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u57 Z2095 57),Z7025,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z7437,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4451 u32 32) u96 96),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1418,Z5818,Z1418,Z1418⟩,⟨Z2266,(R Z7129 u74 74),Z2266,Z2266⟩,⟨Z3183,Z7582,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3572,(R Z7747 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R (R Z5240 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1736 u50 50),(R Z6761 u111 111),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 Z2598 114),Z7242,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z225,Z3789,Z225,Z225⟩,⟨Z1158,Z5486,Z1158,Z1158⟩,⟨Z1946,(R Z6914 u111 111),Z1946,Z1946⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7349 u110 110),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z535,(R (R Z4261 u32 32) u96 96),Z535,Z535⟩,⟨Z1329,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1329,Z1329⟩,⟨Z2147,(R Z7047 u74 74),Z2147,Z2147⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7459,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4478,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1472,Z6212,Z1472,Z1472⟩,⟨Z2297,(R (R Z7160 u74 74) u111 111),Z2297,Z2297⟩,⟨Z3246,Z7633,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,Z7785,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5344 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z1796 103),Z6816,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2639,Z7260,Z2639,Z2639⟩⟩,⟨⟨(R u103 Z311 103),Z3841,(R u103 Z311 103),(R u103 Z311 103)⟩,⟨Z1186,(R (R Z5520 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z1976 u110 110),Z6938,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2808 53),(R (R Z7396 u64 64) u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4330,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1363,Z5688,Z1363,Z1363⟩,⟨Z2189,(R Z7074 u74 74),Z2189,Z2189⟩,⟨(R u57 Z3015 57),(R Z7480 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4586,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1507,Z6513,Z1507,Z1507⟩,⟨Z2353,Z7178,Z2353,Z2353⟩,⟨Z3337,Z7665,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3708,(R (R Z7814 u64 64) u110 110),(R u4 Z154 4)⟩,⟨Z1100,Z5381,Z1100,Z1100⟩,⟨(R u4 Z1837 4),Z6867,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2673,(R Z7282 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z365 68),Z3879,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,(R (R Z5597 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2044,Z6980,Z2044,Z2044⟩,⟨(R Z2881 u64 64),Z7417,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4429 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1386,Z5769,Z1386,Z1386⟩,⟨Z2230,(R Z7107 u74 74),Z2230,Z2230⟩,⟨(R Z3078 u64 64),Z7520,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u114 Z903 114),(R Z4723 u124 124),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1553,(R Z6673 u110 110),Z1553,Z1553⟩,⟨(R u15 Z2414 15),Z7196,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3413,(R Z7687 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R Z7724 u111 111),(R u1 Z11 1)⟩,⟨Z969,(R Z5184 u124 124),Z969,Z969⟩,⟨Z1659,(R Z6736 u74 74),Z1659,Z1659⟩,⟨Z2498,Z7228,Z2498,Z2498⟩⟩,⟨⟨(R u1 Z176 1),Z3745,(R (R Z7839 u64 64) u110 110),(R u1 Z176 1)⟩,⟨Z1127,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1127,Z1127⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6899 u74 74),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2735 53),(R Z7317 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4175 u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1296,(R (R Z5630 u32 32) u96 96),Z1296,Z1296⟩,⟨(R u121 Z2115 121),(R Z7030 u64 64),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2938 121),(R Z7441 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1423,(R Z5835 u124 124),Z1423,Z1423⟩,⟨Z2270,(R Z7135 u74 74),Z2270,Z2270⟩,⟨Z3206,(R Z7596 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,(R Z7756 u111 111),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R (R Z5245 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1743,(R Z6776 u111 111),Z1743,Z1743⟩,⟨(R u114 Z2602 114),Z7246,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R Z254 u14 14),Z3803,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1164,(R Z5504 u120 120),Z1164,Z1164⟩,⟨Z1951,Z6920,Z1951,Z1951⟩,⟨(R u53 Z2757 53),(R Z7361 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4268,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1338 u74 74),(R (R Z5652 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2157,(R (R Z7052 u64 64) u74 74),Z2157,Z2157⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7466,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4502 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1476,(R Z6232 u64 64),Z1476,Z1476⟩,⟨Z2318,(R Z7165 u74 74),Z2318,Z2318⟩,⟨(R Z3261 u111 111),(R Z7640 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3641,(R Z7790 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1805,(R Z6825 u110 110),Z1805,Z1805⟩,⟨Z2648,(R Z7264 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨Z1198,(R Z5562 u120 120),Z1198,Z1198⟩,⟨(R u103 Z2010 103),(R Z6943 u111 111),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2821 53),Z7400,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4359 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1368,Z5700,Z1368,Z1368⟩,⟨Z2196,(R (R Z7079 u74 74) u111 111),Z2196,Z2196⟩,⟨(R u121 Z3039 121),(R Z7484 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z885,(R Z4610 u124 124),Z885,Z885⟩,⟨(R (R Z1523 u14 14) u32 32),Z6528,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2360,(R Z7184 u110 110),Z2360,Z2360⟩,⟨Z3353,(R Z7672 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3718,(R Z7819 u110 110),(R u68 Z160 68)⟩,⟨Z1107,Z5390,Z1107,Z1107⟩,⟨(R u68 Z1853 68),(R Z6873 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2689 u50 50),(R Z7286 u64 64),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u68 Z372 68),Z3883,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),(R (R Z5612 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2053 u39 39),(R Z6991 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2916 57),Z7424,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4434 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1390,(R Z5784 u120 120),Z1390,Z1390⟩,⟨(R Z2238 u111 111),(R Z7113 u74 74),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7538 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z917,(R (R Z5089 u32 32) u96 96),Z917,Z917⟩,⟨(R u15 Z1567 15),(R Z6688 u64 64),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2455,Z7200,Z2455,Z2455⟩,⟨Z3420,Z7700,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3536,(R (R Z7729 u64 64) u110 110),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),Z5210,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1694 65),(R Z6743 u74 74),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2502 u110 110) u111 111),Z7232,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3759,(R (R Z7843 u110 110) u111 111),(R u65 Z206 65)⟩,⟨Z1132,(R Z5451 u124 124),Z1132,Z1132⟩,⟨(R u117 Z1917 117),Z6904,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2740 117),Z7332,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z466 u14 14),Z4198,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1305,(R (R (R Z5635 u32 32) u96 96) u124 124),Z1305,Z1305⟩,⟨(R u121 Z2123 121),(R Z7034 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7447,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4461 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1444 u124 124),Z5852,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2279,(R (R Z7144 u64 64) u74 74),Z2279,Z2279⟩,⟨Z3211,Z7616,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R Z7760 u111 111),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R Z5288 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u114 Z1750 114),Z6788,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7250,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u78 Z263 78),Z3827,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1172,(R (R Z5511 u32 32) u96 96),Z1172,Z1172⟩,⟨Z1963,Z6926,Z1963,Z1963⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7382 u64 64),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4284,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1343,(R Z5669 u124 124),Z1343,Z1343⟩,⟨Z2164,(R (R Z7065 u74 74) u111 111),Z2164,Z2164⟩,⟨(R u57 Z3001 57),Z7472,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4556,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1487,(R Z6348 u64 64),Z1487,Z1487⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R (R Z7169 u64 64) u74 74) u110 110),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7648 u110 110),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3651,(R Z7794 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,Z5356,Z1070,Z1070⟩,⟨(R u4 Z1822 4),Z6834,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2660 u113 113),(R Z7274 u110 110),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u4 Z341 4),Z3866,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1209,(R (R Z5588 u32 32) u96 96),Z1209,Z1209⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6958 u64 64),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7405,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z599,(R (R Z4372 u32 32) u96 96),Z599,Z599⟩,⟨Z1374,Z5756,Z1374,Z1374⟩,⟨Z2212,(R Z7087 u74 74),Z2212,Z2212⟩,⟨Z3067,(R Z7488 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R Z890 u50 50),Z4648,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u78 Z1532 78),(R Z6568 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2374 u14 14),Z7188,(R Z2374 u14 14),(R Z2374 u14 14)⟩,⟨Z3372,(R Z7677 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3725,Z7825,(R u68 Z164 68)⟩,⟨Z1114,(R Z5408 u120 120),Z1114,Z1114⟩,⟨(R u68 Z1860 68),(R (R Z6880 u64 64) u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7290 u111 111),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3915,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),(R (R Z5616 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u103 Z2061 103),(R Z7008 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2921 57),Z7428,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R Z4439 u32 32) u96 96),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1394,(R Z5793 u124 124),Z1394,Z1394⟩,⟨Z2242,(R (R Z7117 u64 64) u74 74),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7556 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z942,(R (R Z5118 u32 32) u96 96),Z942,Z942⟩,⟨Z1571,(R (R Z6708 u64 64) u111 111),Z1571,Z1571⟩,⟨Z2461,Z7209,Z2461,Z2461⟩,⟨Z3441,Z7707,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3548,(R Z7740 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R (R Z5235 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1706 u113 113),Z6749,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2506 u110 110),Z7236,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u65 Z213 65),Z3763,(R Z7848 u64 64),(R u65 Z213 65)⟩,⟨Z1146,Z5476,Z1146,Z1146⟩,⟨Z1937,Z6908,Z1937,Z1937⟩,⟨(R u117 Z2745 117),(R Z7340 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4222,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1315,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1315,Z1315⟩,⟨Z2131,(R Z7038 u74 74),Z2131,Z2131⟩,⟨(R u57 Z2950 57),Z7451,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4465 u32 32) u96 96),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1450,(R Z6100 u64 64),Z1450,Z1450⟩,⟨(R Z2292 u124 124),(R Z7156 u74 74),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3235 u64 64),Z7625,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3595,(R (R Z7765 u64 64) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z5327 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1765,Z6793,Z1765,Z1765⟩,⟨Z2613,(R Z7254 u111 111),Z2613,Z2613⟩⟩,⟨⟨Z277,Z3833,Z277,Z277⟩,⟨Z1179,(R (R Z5516 u32 32) u96 96),Z1179,Z1179⟩,⟨(R Z1972 u110 110),Z6934,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2788 117),Z7390,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4309,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1349,(R Z5683 u120 120),Z1349,Z1349⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z7069 u74 74),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u57 Z3011 57),(R Z7476 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4574 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1498,(R Z6492 u64 64),Z1498,Z1498⟩,⟨(R Z2347 u111 111),Z7173,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7659 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3691,(R Z7804 u110 110),(R u4 Z146 4)⟩,⟨Z1088,Z5362,Z1088,Z1088⟩,⟨(R u4 Z1831 4),(R Z6847 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2665 u113 113),Z7278,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u4 Z351 4),Z3875,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1231 u120 120),(R (R Z5593 u32 32) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R u103 Z2028 103) u111 111),Z6976,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2872,Z7411,Z2872,Z2872⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4421 u32 32) u96 96),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1378,Z5761,Z1378,Z1378⟩,⟨Z2219,(R Z7095 u74 74),Z2219,Z2219⟩,⟨(R Z3074 u64 64),Z7502,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z895,(R Z4718 u120 120),Z895,Z895⟩,⟨(R u78 Z1543 78),(R Z6652 u64 64),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2407,Z7192,Z2407,Z2407⟩,⟨Z3378,(R (R Z7682 u110 110) u111 111),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3730,(R (R Z7831 u64 64) u111 111),(R u68 Z168 68)⟩,⟨Z1119,(R (R Z5418 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1871,(R Z6884 u74 74),Z1871,Z1871⟩,⟨(R u53 Z2724 53),Z7296,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4122,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2082 u120 120),(R Z7021 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2928 57),Z7432,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R Z4443 u32 32) u96 96),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1404,(R Z5807 u120 120),Z1404,Z1404⟩,⟨Z2254,(R (R Z7124 u74 74) u110 110),Z2254,Z2254⟩,⟨(R Z3179 u64 64),Z7567,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z954,(R (R (R Z5123 u32 32) u96 96) u120 120),Z954,Z954⟩,⟨Z1592,Z6716,Z1592,Z1592⟩,⟨Z2469,Z7217,Z2469,Z2469⟩,⟨Z3471,(R Z7711 u64 64),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z7721,(R u1 Z8 1)⟩,⟨Z966,Z5131,Z966,Z966⟩,⟨(R (R Z1602 u79 79) u96 96),Z6729,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2479 u64 64),Z7225,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3738,(R Z7836 u64 64),(R u68 Z173 68)⟩,⟨Z1124,(R (R Z5435 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u117 Z1903 117),(R Z6895 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z7305,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4143,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R (R Z5627 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u57 Z2097 57),(R Z7026 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2934 121),Z7438,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4452 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1419 u32 32),Z5821,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2267,(R Z7131 u74 74),Z2267,Z2267⟩,⟨Z3197,Z7586,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3574,(R Z7753 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R (R Z5242 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1738 u50 50),Z6762,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u114 Z2599 114),Z7243,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z228,Z3797,Z228,Z228⟩,⟨Z1160,Z5492,Z1160,Z1160⟩,⟨Z1948,Z6915,Z1948,Z1948⟩,⟨Z2753,(R Z7350 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4262 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1335 u74 74),(R (R (R Z5649 u32 32) u96 96) u120 120),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2149,(R Z7048 u74 74),Z2149,Z2149⟩,⟨(R u121 Z2978 121),(R Z7460 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u15 Z730 15),Z4482,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1473,Z6213,Z1473,Z1473⟩,⟨Z2299,(R Z7161 u74 74),Z2299,Z2299⟩,⟨(R Z3258 u111 111),Z7634,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3620,(R Z7786 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5345 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1799,Z6821,Z1799,Z1799⟩,⟨Z2645,(R Z7261 u110 110),Z2645,Z2645⟩⟩,⟨⟨(R u103 Z317 103),Z3854,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1189,(R Z5547 u120 120),Z1189,Z1189⟩,⟨(R u103 Z2004 103),Z6940,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2810 53),(R Z7397 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4336,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1364,(R Z5689 u120 120),Z1364,Z1364⟩,⟨Z2191,(R Z7075 u74 74),Z2191,Z2191⟩,⟨(R u121 Z3036 121),Z7481,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4592,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1509,(R Z6517 u110 110),Z1509,Z1509⟩,⟨Z2354,Z7179,Z2354,Z2354⟩,⟨Z3341,(R Z7666 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3710,(R (R Z7816 u64 64) u111 111),(R u4 Z156 4)⟩,⟨Z1101,Z5382,Z1101,Z1101⟩,⟨(R u4 Z1838 4),(R Z6868 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2675,(R Z7283 u110 110),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z366 68),Z3880,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),(R (R Z5608 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2046,(R Z6981 u64 64),Z2046,Z2046⟩,⟨(R Z2883 u64 64),Z7421,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4430 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1387,Z5772,Z1387,Z1387⟩,⟨Z2235,(R Z7108 u74 74),Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7525,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u114 Z905 114),(R Z4727 u124 124),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1564,(R Z6675 u110 110),Z1564,Z1564⟩,⟨(R u15 Z2417 15),Z7197,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3415,Z7691,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3527,(R Z7726 u64 64),(R u1 Z12 1)⟩,⟨Z970,(R Z5189 u120 120),Z970,Z970⟩,⟨(R u1 Z1663 1),(R Z6737 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2499,Z7229,Z2499,Z2499⟩⟩,⟨⟨(R u1 Z180 1),Z3749,(R Z7840 u111 111),(R u1 Z180 1)⟩,⟨Z1128,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1128,Z1128⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z6900 u64 64) u74 74),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2736 53),Z7318,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4179 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1299,(R (R Z5631 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u121 Z2117 121),(R (R Z7031 u110 110) u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2940 121),Z7442,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z714 15),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1441 u96 96),Z5837,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2272,(R (R Z7136 u64 64) u74 74),Z2272,Z2272⟩,⟨(R Z3207 u110 110),Z7603,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3583,Z7757,(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u114 Z1744 114),Z6781,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2605 114),(R Z7247 u64 64),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u78 Z256 78),Z3806,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1165,(R Z5506 u124 124),Z1165,Z1165⟩,⟨Z1954,Z6921,Z1954,Z1954⟩,⟨(R u53 Z2761 53),(R Z7367 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z545 u79 79),Z4274,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1339 u74 74),Z5664,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2159,(R Z7053 u74 74),Z2159,Z2159⟩,⟨(R u121 Z2982 121),(R Z7467 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4506,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1479,Z6301,Z1479,Z1479⟩,⟨Z2319,(R (R Z7166 u64 64) u74 74),Z2319,Z2319⟩,⟨(R Z3263 u111 111),Z7641,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3642,(R (R Z7791 u110 110) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5350 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z1808 103),(R Z6826 u111 111),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2649,(R Z7269 u111 111),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z335 4),Z3861,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1203 u32 32),Z5564,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2013 103),Z6944,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2843 117),Z7401,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4369 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1370,(R Z5703 u120 120),Z1370,Z1370⟩,⟨Z2198,(R Z7080 u74 74),Z2198,Z2198⟩,⟨(R u121 Z3040 121),(R (R Z7485 u64 64) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z887 u50 50),Z4614,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z6529 u64 64),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2362,(R Z7185 u111 111),Z2362,Z2362⟩,⟨Z3355,(R Z7674 u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3719,(R Z7820 u111 111),(R u68 Z161 68)⟩,⟨Z1108,(R Z5393 u120 120),Z1108,Z1108⟩,⟨(R u68 Z1854 68),Z6876,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2690 u50 50),(R (R Z7287 u110 110) u111 111),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u68 Z373 68),Z3884,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1253 57),(R (R (R Z5613 u32 32) u96 96) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2055 u39 39),(R Z6998 u111 111),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2917 57),Z7425,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4436 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1391,(R Z5785 u120 120),Z1391,Z1391⟩,⟨Z2239,(R (R Z7114 u74 74) u110 110),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7551 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z935,(R (R Z5102 u32 32) u96 96),Z935,Z935⟩,⟨Z1568,(R (R Z6697 u64 64) u110 110),Z1568,Z1568⟩,⟨Z2456,(R Z7201 u64 64),Z2456,Z2456⟩,⟨Z3422,(R Z7701 u110 110),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3540,(R Z7730 u111 111),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),Z5214,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1698 65),(R (R Z6745 u74 74) u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u110 110) u111 111),Z7233,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3760,(R Z7844 u110 110),(R u65 Z207 65)⟩,⟨Z1134,Z5452,Z1134,Z1134⟩,⟨Z1924,Z6905,Z1924,Z1924⟩,⟨(R u117 Z2741 117),Z7337,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z493,(R (R Z4202 u32 32) u96 96),Z493,Z493⟩,⟨Z1310,(R (R Z5636 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u121 Z2125 121),(R (R Z7035 u64 64) u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,Z7448,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4462 u32 32) u96 96),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5872 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2281,(R (R Z7149 u74 74) u111 111),Z2281,Z2281⟩,⟨(R Z3232 u64 64),(R Z7620 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z7761,Z35⟩,⟨(R u68 Z1016 68),(R Z5309 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u114 Z1752 114),(R Z6790 u111 111),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7251,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u78 Z268 78),Z3828,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1176,(R (R Z5512 u32 32) u96 96),Z1176,Z1176⟩,⟨Z1966,(R Z6928 u110 110),Z1966,Z1966⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7385 u111 111),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4298 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1344,Z5670,Z1344,Z1344⟩,⟨Z2176,(R Z7066 u74 74),Z2176,Z2176⟩,⟨(R u57 Z3002 57),(R Z7473 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z811,Z4558,Z811,Z811⟩,⟨Z1495,(R Z6400 u64 64),Z1495,Z1495⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7170 u74 74) u111 111),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7651 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3675,(R (R Z7795 u64 64) u111 111),(R u4 Z143 4)⟩,⟨Z1076,Z5358,Z1076,Z1076⟩,⟨(R u4 Z1825 4),Z6837,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2661 u113 113),(R Z7275 u111 111),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u4 Z345 4),Z3868,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1211,(R (R Z5589 u32 32) u96 96),Z1211,Z1211⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6970 u64 64),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u117 Z2847 117),Z7406,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z612 15),Z4382,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1375,(R Z5757 u120 120),Z1375,Z1375⟩,⟨Z2213,(R Z7089 u74 74),Z2213,Z2213⟩,⟨Z3068,(R Z7497 u110 110),Z3068,Z3068⟩⟩,⟨⟨Z891,(R Z4663 u124 124),Z891,Z891⟩,⟨Z1533,(R Z6597 u64 64),Z1533,Z1533⟩,⟨Z2402,Z7189,Z2402,Z2402⟩,⟨Z3373,(R Z7678 u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3726,(R Z7826 u64 64),(R u68 Z165 68)⟩,⟨Z1116,Z5411,Z1116,Z1116⟩,⟨(R u68 Z1862 68),(R Z6881 u111 111),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),(R (R Z7291 u64 64) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z384,Z3935,Z384,Z384⟩,⟨(R u121 Z1270 121),(R (R Z5617 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u103 Z2065 103),(R Z7012 u110 110),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2922 57),Z7429,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R Z4440 u32 32) u96 96),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1397,Z5794,Z1397,Z1397⟩,⟨Z2243,(R Z7120 u74 74),Z2243,Z2243⟩,⟨Z3158,(R Z7558 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z945,(R (R Z5119 u32 32) u96 96),Z945,Z945⟩,⟨(R u15 Z1572 15),(R Z6712 u64 64),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2463,(R Z7212 u111 111),Z2463,Z2463⟩,⟨Z3460,(R Z7708 u110 110),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,Z7743,(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R (R Z5237 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1712,Z6752,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7237 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3784,(R (R (R Z7850 u64 64) u110 110) u111 111),(R u65 Z214 65)⟩,⟨Z1151,(R Z5478 u124 124),Z1151,Z1151⟩,⟨Z1939,Z6911,Z1939,Z1939⟩,⟨(R u117 Z2749 117),Z7341,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z517,(R Z4243 u124 124),Z517,Z517⟩,⟨Z1316,(R (R Z5645 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2136,(R Z7041 u74 74),Z2136,Z2136⟩,⟨(R u57 Z2952 57),(R Z7452 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4466 u32 32) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1469,(R Z6164 u74 74),Z1469,Z1469⟩,⟨(R Z2293 u124 124),(R (R Z7157 u64 64) u74 74),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3237,(R Z7628 u110 110),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3596,(R (R Z7767 u64 64) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5340 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1779,Z6800,Z1779,Z1779⟩,⟨Z2623,Z7255,Z2623,Z2623⟩⟩,⟨⟨Z281,Z3835,Z281,Z281⟩,⟨Z1180,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1180,Z1180⟩,⟨Z1973,Z6935,Z1973,Z1973⟩,⟨(R u117 Z2789 117),(R (R Z7392 u110 110) u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4314,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1351,(R Z5684 u124 124),Z1351,Z1351⟩,⟨(R Z2186 u74 74),(R Z7070 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u57 Z3012 57),Z7477,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4578 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1499,Z6497,Z1499,Z1499⟩,⟨Z2349,Z7174,Z2349,Z2349⟩,⟨Z3317,Z7661,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3692,(R Z7805 u111 111),(R u4 Z147 4)⟩,⟨Z1090,Z5373,Z1090,Z1090⟩,⟨(R u4 Z1833 4),Z6854,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2666,(R Z7279 u110 110),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z352 4),Z3876,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5594 u32 32) u96 96) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6977,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2875,Z7412,Z2875,Z2875⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4422 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1379,Z5763,Z1379,Z1379⟩,⟨Z2223,(R Z7101 u74 74),Z2223,Z2223⟩,⟨(R Z3075 u64 64),Z7506,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u114 Z897 114),(R Z4720 u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u78 Z1545 78),(R Z6657 u110 110),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u15 Z2408 15),Z7193,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3380,(R (R Z7684 u64 64) u110 110),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3732,(R Z7832 u64 64),(R u68 Z169 68)⟩,⟨Z1120,(R Z5428 u124 124),Z1120,Z1120⟩,⟨(R u53 Z1879 53),(R Z6885 u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),Z7298,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4137 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z7022,Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R Z7433 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4444 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1409,(R Z5812 u120 120),Z1409,Z1409⟩,⟨Z2256,(R (R Z7125 u74 74) u111 111),Z2256,Z2256⟩,⟨(R Z3180 u64 64),Z7576,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z956,(R (R (R Z5124 u32 32) u96 96) u124 124),Z956,Z956⟩,⟨Z1594,Z6719,Z1594,Z1594⟩,⟨Z2472,Z7218,Z2472,Z2472⟩,⟨Z3472,Z7713,Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41698 ok41698)
