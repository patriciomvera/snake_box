import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s26737 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 86870479077406) (lf 90119) (lf 90119)) (node (lf 10773348921001831055364) (lf 9298122885732774887482) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436416071) (lf 1153035863212032012) (lf 5436416071) (lf 5436416071)) (lf 958547)) (node (node (lf 7379454317793767374980) (lf 112159112298572) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12685025445) (lf 1117012562409160794) (lf 12685025445) (lf 12685025445)) (node (lf 14027432137) (lf 1044923084547358742) (lf 14027432137) (lf 14027432137)) (lf 13872496543862660726840)) (node (node (lf 14161207443) (lf 6862999530218191224862) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 1022420479572934678) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384921) (lf 6789194543922755797030) (lf 14564384921) (lf 14564384921)) (lf 3293449)) (node (node (lf 8043618172539877081226) (lf 9298077843139431333934) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980091061) (lf 1022421581634715708) (lf 16980091061) (lf 16980091061)) (lf 1099005867797004452) (lf 3457357))) (node (node (node (lf 1335431) (lf 981880385204600878) (lf 1335431) (lf 1335431)) (node (lf 11342766243) (lf 9298194943326812946490) (lf 11342766243) (lf 11342766243)) (node (lf 14564335817) (lf 882793497424855054) (lf 14564335817) (lf 14564335817)) (lf 2023603)) (node (node (lf 1206973497100812292) (lf 1144031962157006934) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 91277957943850287122169870) (lf 1135033558256894048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564352149) (lf 891800697484918810) (lf 14564352149) (lf 14564352149)) (lf 9445854497302812360888)) (node (node (lf 1253525) (lf 9297996769550045495326) (lf 1253525) (lf 1253525)) (node (lf 16577405079) (lf 124806382223408) (lf 16577405079) (lf 16577405079)) (node (lf 1126020317460381850) (lf 1153029268558086192) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293461)) (node (node (lf 14832607393) (lf 9371972905825460846638) (lf 14832607393) (lf 14832607393)) (node (lf 105015911243935) (lf 140754334236734) (lf 105015911243935) (lf 105015911243935)) (lf 66527500755045) (lf 3375457))) (node (node (node (lf 1351813) (lf 981883683873701940) (lf 1351813) (lf 1351813)) (node (lf 7046832169) (lf 9371927886321861476428) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688581) (lf 1153042460416114702) (lf 51132458688581) (lf 51132458688581)) (lf 2040053)) (node (node (lf 10671497359) (lf 136348368306272) (lf 10671497359) (lf 10671497359)) (node (lf 1369121227842846736) (lf 1022408384273760268) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1098999269854691476) (lf 882806692772347960) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 14020088513050675347516)) (node (node (lf 1677910037) (lf 8412697169198452523038) (lf 1677910037) (lf 1677910037)) (node (lf 8120639541) (lf 124809335013468) (lf 8120639541) (lf 8120639541)) (node (lf 6510305367) (lf 8560145037491505184828) (lf 6510305367) (lf 6510305367)) (lf 3162407)) (node (node (lf 2080595983) (lf 8043744285419708792884) (lf 2080595983) (lf 2080595983)) (node (lf 4765294659) (lf 140754334384208) (lf 4765294659) (lf 4765294659)) (lf 9150634525732254580904) (lf 3285391))) (node (node (node (lf 79791760605869320014184452) (lf 981886982408585274) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 9298140915524447191126) (lf 3959775243) (lf 3959775243)) (node (lf 14027415695) (lf 8117423157731438084116) (lf 14027415695) (lf 14027415695)) (lf 16712130791)) (node (node (lf 11879456911) (lf 1144040758250029158) (lf 11879456911) (lf 11879456911)) (node (lf 1466515) (lf 1044959917650018318) (lf 1466515) (lf 1466515)) (node (lf 135804116066455) (lf 1044942876427747396) (lf 135804116066455) (lf 135804116066455)) (lf 140204511772862)) (node (node (lf 7969822190145161576596) (lf 9372080983420424912926) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150620029098) (lf 140754334023716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827491) (lf 8117540274411494113342) (lf 827491) (lf 827491)) (lf 3506491)) (node (node (lf 720663361889681550) (lf 9298185932829023305780) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8412634141899923931268) (lf 792721504743063564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8389501029) (lf 3506557)))) (node (node (node (node (lf 286731) (lf 1116979578067157022) (lf 286731) (lf 286731)) (node (lf 12148056227) (lf 8486484160886587736122) (lf 12148056227) (lf 12148056227)) (node (lf 5973286981) (lf 1153002877996924942) (lf 5973286981) (lf 5973286981)) (lf 974899)) (node (node (lf 2885902347) (lf 1035940073541779532) (lf 2885902347) (lf 2885902347)) (node (lf 103365905563812) (lf 9298185953719744233562) (lf 103365905563812) (lf 103365905563812)) (node (lf 5839151171) (lf 7010609507207108591638) (lf 5839151171) (lf 5839151171)) (lf 141303956299961)) (node (node (lf 1220629) (lf 810734800788160542) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1022435872735952918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711884953) (lf 1153022670817132582) (lf 16711884953) (lf 16711884953)) (lf 3244301)) (node (node (lf 14832378011) (lf 9150548926545760272430) (lf 14832378011) (lf 14832378011)) (node (lf 4228341791) (lf 1022435875286089788) (lf 4228341791) (lf 4228341791)) (lf 1892455) (lf 3342673))) (node (node (node (lf 1597579) (lf 1035923580733145134) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 8043744298613848326220) (lf 15503515811) (lf 15503515811)) (node (lf 6107537483) (lf 140748226936846) (lf 6107537483) (lf 6107537483)) (lf 1859795)) (node (node (lf 9731940491) (lf 1035947770123173978) (lf 9731940491) (lf 9731940491)) (node (lf 97318524477583) (lf 1144052852273938528) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832836805) (lf 7010609509406131847194) (lf 14832836805) (lf 14832836805)) (lf 9445854496202495295672)) (node (node (lf 84023517438318590189256710) (lf 918821191845249054) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819161239) (lf 124807187529788) (lf 12819161239) (lf 12819161239)) (node (lf 68725718605901) (lf 1153042462697816112) (lf 68725718605901) (lf 68725718605901)) (lf 3227927)) (node (node (lf 14832607373) (lf 7527109350565335220276) (lf 14832607373) (lf 14832607373)) (node (lf 17114325151) (lf 1022435875822960708) (lf 17114325151) (lf 17114325151)) (lf 136904835916005) (lf 3375461))) (node (node (node (lf 188423) (lf 1035926879268028468) (lf 188423) (lf 188423)) (node (lf 12416524455) (lf 1135019264605683788) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140365) (lf 1153003977911222292) (lf 51132727140365) (lf 51132727140365)) (lf 16980549813)) (node (node (lf 11745222795) (lf 139646903238752) (lf 11745222795) (lf 11745222795)) (node (lf 11879702673) (lf 1022431474018287628) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 140749837697080) (lf 1761367) (lf 1761367)) (lf 141304224522429)) (node (node (lf 5972893717) (lf 9371927861033094037534) (lf 5972893717) (lf 5972893717)) (node (lf 12416622745) (lf 17181728928) (lf 12416622745) (lf 12416622745)) (node (lf 6510272543) (lf 1153030368875036732) (lf 6510272543) (lf 6510272543)) (lf 3326247)) (node (node (lf 4228112407) (lf 9371909858729212428340) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1044959922884509788) (lf 14161600707) (lf 14161600707)) (lf 892971) (lf 3539315))) (node (node (node (lf 1384583) (lf 1035930177802911802) (lf 1384583) (lf 1384583)) (node (lf 1400971) (lf 1117010363385905238) (lf 1400971) (lf 1400971)) (node (lf 114362766901390) (lf 1153049057888632852) (lf 114362766901390) (lf 114362766901390)) (lf 17114783959)) (node (node (lf 14026940557) (lf 1144050653854679160) (lf 14026940557) (lf 14026940557)) (node (lf 29140480991253) (lf 137999447916564) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076770979996205891734) (lf 140751448309840) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249050873)) (node (node (lf 10404368998033136959498) (lf 7527109347266800336942) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9224227823600260169882) (lf 1044959919260631078) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859779) (lf 1153035866970128452) (lf 1859779) (lf 1859779)) (lf 3408193)) (node (node (lf 855771350710796430) (lf 9372062981116543303732) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027736542807803314182) (lf 1153011673955860492) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7449927727) (lf 3408255)))) (node (node (node (node (lf 548899) (lf 1144001175831429150) (lf 548899) (lf 548899)) (node (lf 15369314469) (lf 1026922976333529146) (lf 15369314469) (lf 15369314469)) (node (lf 7047159881) (lf 1153003977508569102) (lf 7047159881) (lf 7047159881)) (lf 2023669)) (node (node (lf 13624254603) (lf 1144026464464650316) (lf 13624254603) (lf 13624254603)) (node (lf 103365905514636) (lf 9298276025712291807322) (lf 103365905514636) (lf 103365905514636)) (node (lf 1728659) (lf 8560145016600784257046) (lf 1728659) (lf 1728659)) (lf 141303956283577)) (node (node (lf 1243022085866012676) (lf 9371756724247253647390) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9002857885867424645268) (lf 137999447965722) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107586587) (lf 1153042462026727462) (lf 6107586587) (lf 6107586587)) (lf 3211535)) (node (node (lf 12684845197) (lf 9150566940944269787182) (lf 12684845197) (lf 12684845197)) (node (lf 8523341855) (lf 1130531062436134972) (lf 8523341855) (lf 8523341855)) (lf 135805324288199) (lf 3227993))) (node (node (node (lf 7158066364012550996100) (lf 1135002772669693998) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 9150548943038434689100) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 1153022669206519822) (lf 13758980235) (lf 13758980235)) (lf 8389599349)) (node (node (lf 13758505101) (lf 1144034160575987717) (lf 13758505101) (lf 13758505101)) (node (lf 855780697969082534) (lf 9372063008604333998182) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14564237461) (lf 1153025968546758682) (lf 14564237461) (lf 14564237461)) (lf 1007707)) (node (node (lf 10671562903) (lf 8043744273325080887326) (lf 10671562903) (lf 10671562903)) (node (lf 855785096216887446) (lf 124807724400708) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14832853197) (lf 7231979461982978293816) (lf 14832853197) (lf 14832853197)) (lf 3162395)) (node (node (lf 990895282853200012) (lf 8412553066105004310580) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228325425) (lf 140754334285892) (lf 4228325425) (lf 4228325425)) (lf 136904835915945) (lf 3506533))) (node (node (node (lf 1237127) (lf 1135006071070359604) (lf 1237127) (lf 1237127)) (node (lf 15637749925) (lf 9298194953222417596492) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 140748226986004) (lf 114912724033677) (lf 114912724033677)) (lf 2023543)) (node (node (lf 1140973581) (lf 1117018059967332359) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 1022399588314824718) (lf 3959857203) (lf 3959857203)) (node (lf 5839151175) (lf 990895282852692028) (lf 5839151175) (lf 5839151175)) (lf 1139548161054572732)) (node (node (lf 12416393367) (lf 1134993975838244894) (lf 12416393367) (lf 12416393367)) (node (lf 136901614280857) (lf 1022418281489170468) (lf 136901614280857) (lf 136901614280857)) (node (lf 8523571231) (lf 1153042463503122492) (lf 8523571231) (lf 8523571231)) (lf 3375413)) (node (node (lf 105014166282395) (lf 9150566944242804670516) (lf 105014166282395) (lf 105014166282395)) (node (lf 11953832472922519257092) (lf 720654015100207116) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 614443) (lf 3449251))) (node (node (node (lf 1384581) (lf 1135009369605242938) (lf 1384581) (lf 1384581)) (node (lf 12550758563) (lf 9371972927815693402198) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 747685509140365334) (lf 1712209) (lf 1712209)) (lf 2023639)) (node (node (lf 1204243) (lf 6862972508620426952734) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 1022424877485293588) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 6789194542823244169252) (lf 66526963769431) (lf 66526963769431)) (lf 3416479)) (node (node (lf 14698143899) (lf 8412553062806469427246) (lf 14698143899) (lf 14698143899)) (node (lf 68723570860085) (lf 1022424879364341808) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162274341) (lf 1153042464845299792) (lf 59930162274341) (lf 59930162274341)) (lf 3195205)) (node (node (lf 2617548835) (lf 918836585008037946) (lf 2617548835) (lf 2617548835)) (node (lf 14430052551) (lf 7010609501709550452748) (lf 14430052551) (lf 14430052551)) (lf 15638077617) (lf 98964972404743)))) (node (node (node (node (lf 1335429) (lf 837765197262700590) (lf 1335429) (lf 1335429)) (node (lf 10846892702916925472774) (lf 1144016568389992506) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638012103) (lf 747685508603494414) (lf 15638012103) (lf 15638012103)) (lf 2007219)) (node (node (lf 11476885643) (lf 1117010364392734806) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994319) (lf 1117018059967332448) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569923) (lf 1153042460952985622) (lf 14698569923) (lf 14698569923)) (lf 141303956185273)) (node (node (lf 12147925139) (lf 837756398552432670) (lf 12147925139) (lf 12147925139)) (node (lf 12819308711) (lf 140754333941786) (lf 12819308711) (lf 12819308711)) (node (lf 1126020867820241098) (lf 8117414165925346115632) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3178773)) (node (node (lf 12684894357) (lf 1035923578652721198) (lf 12684894357) (lf 12684894357)) (node (lf 69823216607263) (lf 1130517868430622782) (lf 69823216607263) (lf 69823216607263)) (lf 1108013067185963174) (lf 3490139))) (node (node (node (lf 303109) (lf 837768495797583924) (lf 303109) (lf 303109)) (node (lf 3288670245) (lf 8412697194487219961932) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 1153025967741452302) (lf 14698504387) (lf 14698504387)) (lf 8389566517)) (node (node (lf 9961376916589078724614) (lf 125353251864672) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 855780147877691534) (lf 1022401787203895308) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443482261) (lf 140748629737510) (lf 16443482261) (lf 16443482261)) (lf 2056411)) (node (node (lf 14429642899) (lf 9150548917749667250206) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974287171734) (lf 124808529707088) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 16980353229) (lf 7305766440476973973564) (lf 16980353229) (lf 16980353229)) (lf 3178789)) (node (node (lf 17044242358287) (lf 918833286473154612) (lf 17044242358287) (lf 17044242358287)) (node (lf 175926021685304) (lf 1130522267685158992) (lf 175926021685304) (lf 175926021685304)) (lf 136904835899593) (lf 3211625))) (node (node (node (lf 335879) (lf 918836587491065914) (lf 335879) (lf 335879)) (node (lf 8560118009301034123428) (lf 981902372954128470) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 990906280989769868) (lf 7231979442191768993812) (lf 990906280989769868) (lf 990906280989769868)) (lf 8523800679)) (node (node (lf 5435957261) (lf 1144039658738401380) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 1022408384407977998) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 990896382364319806) (lf 119311441748119) (lf 119311441748119)) (lf 14093884496544902529086)) (node (node (lf 14563877013) (lf 9298194927933650157598) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 1022425978070679588) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321745) (lf 1153030369009254462) (lf 6510321745) (lf 6510321745)) (lf 3359035)) (node (node (lf 87421577519247) (lf 1035926877187604532) (lf 87421577519247) (lf 87421577519247)) (node (lf 15369543875) (lf 7010438364923710062604) (lf 15369543875) (lf 15369543875)) (lf 2056395) (lf 3391869))) (node (node (node (lf 1646737) (lf 963882479369502796) (lf 1646737) (lf 1646737)) (node (lf 11879669901) (lf 9372062999808240975958) (lf 11879669901) (lf 11879669901)) (node (lf 1712333) (lf 855771900197453846) (lf 1712333) (lf 1712333)) (lf 66527500640313)) (node (node (lf 5570256915) (lf 8486285987109820284958) (lf 5570256915) (lf 5570256915)) (node (lf 103916265447603) (lf 140752723279892) (lf 103916265447603) (lf 103916265447603)) (node (lf 103972048137830297584074776) (lf 7010609514903689986084) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3178761)) (node (node (lf 14698111115) (lf 9371783754641110941742) (lf 14698111115) (lf 14698111115)) (node (lf 1548475) (lf 1022435875017654328) (lf 1548475) (lf 1548475)) (lf 107598678076771388835266596) (lf 3211591)) (node (node (lf 8338730055520019054755) (lf 8043744288718243676218) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503909063) (lf 7969849200743446724620) (lf 15503909063) (lf 15503909063)) (lf 15570960560) (lf 810734803405406238))))) (node (node (node (node (node (lf 155655) (lf 1026907585385365534) (lf 155655) (lf 155655)) (node (lf 88255274414891845003001860) (lf 9371909862027747311674) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 1153040261258608652) (lf 5973286983) (lf 5973286983)) (lf 958515)) (node (node (lf 1006739467) (lf 112159246516300) (lf 1006739467) (lf 1006739467)) (node (lf 11879620749) (lf 1135026961187078234) (lf 11879620749) (lf 11879620749)) (node (lf 14027432081) (lf 140748227002390) (lf 14027432081) (lf 14027432081)) (lf 13872496542763149099064)) (node (node (lf 12013756563) (lf 7527082316872943042590) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 1022424877619511318) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762043081) (lf 8560081975002093977638) (lf 136903762043081) (lf 136903762043081)) (lf 3326217)) (node (node (lf 10805797013) (lf 9371864819434403758126) (lf 10805797013) (lf 10805797013)) (node (lf 2072765) (lf 1022424880169648188) (lf 2072765) (lf 2072765)) (lf 1044961022799544484) (lf 3490125))) (node (node (node (lf 1597575) (lf 981880385338818606) (lf 1597575) (lf 1597575)) (node (lf 11745435815) (lf 9371981919621785370682) (lf 11745435815) (lf 11745435815)) (node (lf 15638077641) (lf 891800696679612430) (lf 15638077641) (lf 15638077641)) (lf 2056419)) (node (node (lf 9887797105876965343236) (lf 119855827910746) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943850287122137102) (lf 1144040757645852768) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832787653) (lf 1044923084815794202) (lf 14832787653) (lf 14832787653)) (lf 9445854497302812229816)) (node (node (lf 12147957909) (lf 9371783745845017919518) (lf 12147957909) (lf 12147957909)) (node (lf 12819259559) (lf 138000521756720) (lf 12819259559) (lf 12819259559)) (node (lf 1810525) (lf 1153030368069730352) (lf 1810525) (lf 1810525)) (lf 3326229)) (node (node (lf 12684796045) (lf 9371981913024715604014) (lf 12684796045) (lf 12684796045)) (node (lf 140200551866527) (lf 1022425980218163268) (lf 140200551866527) (lf 140200551866527)) (lf 13282196222757367775272) (lf 3408225))) (node (node (node (lf 1613957) (lf 98965106982964) (lf 1613957) (lf 1613957)) (node (lf 7046897705) (lf 1026932871938179148) (lf 7046897705) (lf 7046897705)) (node (lf 42336231399437) (lf 1153049057485979662) (lf 42336231399437) (lf 42336231399437)) (lf 16712114357)) (node (node (lf 11745239183) (lf 136348502524000) (lf 11745239183) (lf 11745239183)) (node (lf 11879702673) (lf 1022418279878557708) (lf 11879702673) (lf 11879702673)) (node (lf 1098997070428668052) (lf 936849888300892216) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 14020088513050675216444)) (node (node (lf 3825410071) (lf 8486484145493424947230) (lf 3825410071) (lf 3825410071)) (node (lf 8120639513) (lf 138003474546780) (lf 8120639513) (lf 8120639513)) (node (lf 8523620443) (lf 1153025970828460092) (lf 8523620443) (lf 8523620443)) (lf 3211559)) (node (node (lf 4228112411) (lf 963869282746941492) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 1044959922616074328) (lf 5570617411) (lf 5570617411)) (lf 909421) (lf 3482023))) (node (node (node (lf 1106053) (lf 102263641866298) (lf 1106053) (lf 1106053)) (node (lf 1433771) (lf 9371927891819419615318) (lf 1433771) (lf 1433771)) (node (lf 14027382927) (lf 1153025968144105492) (lf 14027382927) (lf 14027382927)) (lf 16712130775)) (node (node (lf 14026940559) (lf 1135043454465704056) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 140752723230734) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270019068102) (lf 140750643003460) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 141304359002361)) (node (node (lf 1269787) (lf 6862999539014284247086) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1130506871703568422) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843875) (lf 1153040264614051902) (lf 843875) (lf 843875)) (lf 3522875)) (node (node (lf 855771900802187414) (lf 9371972909123995729972) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1630279) (lf 828750301762093068) (lf 1630279) (lf 1630279)) (lf 7315693645) (lf 3539325)))) (node (node (node (node (lf 548875) (lf 1134993976442454046) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 9150566947541339553850) (lf 15369281699) (lf 15369281699)) (node (lf 7047028805) (lf 5682272792713718054926) (lf 7047028805) (lf 7047028805)) (lf 811059)) (node (node (lf 9597722763) (lf 1117004866700378188) (lf 9597722763) (lf 9597722763)) (node (lf 96768433094796) (lf 9371972930014716657754) (lf 96768433094796) (lf 96768433094796)) (node (lf 1761491) (lf 1153024868766679062) (lf 1761491) (lf 1761491)) (lf 136905775325369)) (node (node (lf 10182836929063844724740) (lf 8486313008707584557086) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 1044959918186889238) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117012018962432152) (lf 8117414160427787976742) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3260685)) (node (node (lf 10403094669) (lf 9371909855430677545006) (lf 10403094669) (lf 10403094669)) (node (lf 8523341883) (lf 1130522266342981692) (lf 8523341883) (lf 8523341883)) (lf 57731273252903) (lf 3424599))) (node (node (node (lf 1335443) (lf 1116988374025961518) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 963882476886474828) (lf 15503581351) (lf 15503581351)) (node (lf 1679563) (lf 1153011674090078222) (lf 1679563) (lf 1679563)) (lf 1859763)) (node (node (lf 1155211) (lf 1117012563415990362) (lf 1155211) (lf 1155211)) (node (lf 105015240155279) (lf 9371981942711529554020) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443482329) (lf 1153024869035114522) (lf 16443482329) (lf 16443482329)) (lf 2056315)) (node (node (lf 10256777027746147745798) (lf 9150503881753393463326) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454247) (lf 138001327063100) (lf 16577454247) (lf 16577454247)) (node (lf 68725987057741) (lf 7010609525898806263864) (lf 68725987057741) (lf 68725987057741)) (lf 3277079)) (node (node (lf 846764701211852940) (lf 7896044232040197341236) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1144019321196232862) (lf 1022438074846249028) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 16712016103) (lf 3391845))) (node (node (node (lf 319495) (lf 1035926879402246196) (lf 319495) (lf 319495)) (node (lf 15637749927) (lf 1144026463994642508) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 7010456383720266088468) (lf 51132458639373) (lf 51132458639373)) (lf 2007269)) (node (node (lf 11745353871) (lf 139647037456480) (lf 11745353871) (lf 11745353871)) (node (lf 1450153) (lf 1044959917515800588) (lf 1450153) (lf 1450153)) (node (lf 5973401671) (lf 855787294031331388) (lf 5973401671) (lf 5973401671)) (lf 1153060609606975708)) (node (node (lf 5973155865) (lf 1026907583170740254) (lf 5973155865) (lf 5973155865)) (node (lf 16711622837) (lf 17181925536) (lf 16711622837) (lf 16711622837)) (node (lf 8523620383) (lf 8117504244514963456060) (lf 8523620383) (lf 8523620383)) (lf 3408175)) (node (node (lf 4228112399) (lf 981883681256456244) (lf 4228112399) (lf 4228112399)) (node (lf 14161633475) (lf 140754334482524) (lf 14161633475) (lf 14161633475)) (lf 909411) (lf 3252619))) (node (node (node (lf 1646727) (lf 1035930177937129530) (lf 1646727) (lf 1646727)) (node (lf 11745452195) (lf 1135024762163822678) (lf 11745452195) (lf 11745452195)) (node (lf 13960298638) (lf 720660612841160726) (lf 13960298638) (lf 13960298638)) (lf 2089207)) (node (node (lf 11879587985) (lf 1144052852743716988) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286629) (lf 1022407285298987028) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270018969750) (lf 140751985180760) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141304291885304)) (node (node (lf 10671579283) (lf 7896044228741662457902) (lf 10671579283) (lf 10671579283)) (node (lf 1548349) (lf 140752723427366) (lf 1548349) (lf 1548349)) (node (lf 1859747) (lf 1153042464039993412) (lf 1859747) (lf 1859747)) (lf 3440961)) (node (node (lf 10805829785) (lf 9372080995515052818484) (lf 10805829785) (lf 10805829785)) (node (lf 98531217821732469624815622) (lf 1153012773467504652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8523735087) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810743599364210734) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 1035930175722487866) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 720660612304289806) (lf 13490512069) (lf 13490512069)) (lf 2056437)) (node (node (lf 10403045515) (lf 981902375571374166) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 9372063002007264231514) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 1153025968278323222) (lf 14698602707) (lf 14698602707)) (lf 136905641238713)) (node (node (lf 1243022086067363844) (lf 7527109338470707314718) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12819308723) (lf 1022424877887946778) (lf 12819308723) (lf 12819308723)) (node (lf 6107521051) (lf 8560118009296671146032) (lf 6107521051) (lf 6107521051)) (lf 3244303)) (node (node (lf 14832328845) (lf 9298140893534214635566) (lf 14832328845) (lf 14832328845)) (node (lf 34638576082975) (lf 140752723607612) (lf 34638576082975) (lf 34638576082975)) (lf 128108608413863) (lf 3277145))) (node (node (node (lf 1089541) (lf 1144009971790233646) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 9298122895628379537484) (lf 3288670247) (lf 3288670247)) (node (lf 1663171) (lf 8117414147233648443406) (lf 1663171) (lf 1663171)) (lf 8121131109)) (node (node (lf 1679501) (lf 1144034161046044762) (lf 1679501) (lf 1679501)) (node (lf 792729753094504590) (lf 9372081023002843512934) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16443449493) (lf 1153042461221421082) (lf 16443449493) (lf 16443449493)) (lf 1007675)) (node (node (lf 14429659287) (lf 963857188119035934) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974287270054) (lf 107762877947972) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16980353243) (lf 1153025970560024632) (lf 16980353243) (lf 16980353243)) (lf 3195163)) (node (node (lf 990895282450497676) (lf 9371783757939645825076) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4094107697) (lf 1022435875957178438) (lf 4094107697) (lf 4094107697)) (lf 16712016101) (lf 3408231))) (node (node (node (lf 1368199) (lf 1135006071204577332) (lf 1368199) (lf 1368199)) (node (lf 12416589993) (lf 9298276018015710412876) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 1153018271562596372) (lf 121509793800333) (lf 121509793800333)) (lf 8523817079)) (node (node (lf 3288473615) (lf 1135032459349426276) (lf 3288473615) (lf 3288473615)) (node (lf 3959840803) (lf 1022401787338113038) (lf 3959840803) (lf 3959840803)) (node (lf 5839052823) (lf 140750106132540) (lf 5839052823) (lf 5839052823)) (lf 2089087)) (node (node (lf 14563877015) (lf 1144001175227203614) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424494424216) (lf 1022420480512458788) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523538463) (lf 1153049060572987452) (lf 8523538463) (lf 8523538463)) (lf 3424565)) (node (node (lf 88521357582479) (lf 9298140896832749518900) (lf 88521357582479) (lf 88521357582479)) (node (lf 11953940561512800755716) (lf 1152999579327774732) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 109412288176133264657432618) (lf 3187075))) (node (node (node (lf 1646725) (lf 1135009369739460666) (lf 1646725) (lf 1646725)) (node (lf 12550758539) (lf 9150621006130030886998) (lf 12550758539) (lf 12550758539)) (node (lf 12396644407632368042000) (lf 792721505414152214) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2039929)) (node (node (lf 1543675923) (lf 7895990176750040891422) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 1130511268542185492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769369) (lf 8560081973902582349860) (lf 66526963769369) (lf 66526963769369)) (lf 3514795)) (node (node (lf 12550627475) (lf 8486340039101441851438) (lf 12550627475) (lf 12550627475)) (node (lf 8389107765) (lf 140754334122032) (lf 8389107765) (lf 8389107765)) (node (lf 64328208785445) (lf 1153042465382170712) (lf 64328208785445) (lf 64328208785445)) (lf 3227973)) (node (node (lf 11208532131) (lf 8486421110491804434490) (lf 11208532131) (lf 11208532131)) (node (lf 15503794375) (lf 7674692288364302270476) (lf 15503794375) (lf 15503794375)) (lf 17248690353) (lf 138547391594503)))) (node (node (node (node (lf 1597573) (lf 918829990421299246) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 9298185936127558189114) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 792721504877281294) (lf 14027399365) (lf 14027399365)) (lf 2056439)) (node (node (lf 13624369291) (lf 1135024762768031830) (lf 13624369291) (lf 13624369291)) (node (lf 34637770711055) (lf 1135032458745249888) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569875) (lf 747685509408800794) (lf 14698569875) (lf 14698569875)) (lf 141303956054201)) (node (node (lf 1220755) (lf 8412553054010376405022) (lf 1220755) (lf 1220755)) (node (lf 12819308695) (lf 124805576917028) (lf 12819308695) (lf 12819308695)) (node (lf 1126020867820241050) (lf 1153024870511509552) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3195157)) (node (node (lf 14832378005) (lf 1116988373153349678) (lf 14832378005) (lf 14832378005)) (node (lf 12819325103) (lf 1130522266477199422) (lf 12819325103) (lf 12819325103)) (lf 1044962122311188646) (lf 3342685))) (node (node (node (lf 565253) (lf 918833288956182580) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 8486484170782192386124) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 1153029266276384782) (lf 14698504331) (lf 14698504331)) (lf 7852564533)) (node (node (lf 9961448974183116652550) (lf 125353386082400) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1450033) (lf 124805308317708) (lf 1450033) (lf 1450033)) (node (lf 16443285653) (lf 990888685782925360) (lf 16443285653) (lf 16443285653)) (lf 2056379)) (node (node (lf 14429708439) (lf 9298122870339612098590) (lf 14429708439) (lf 14429708439)) (node (lf 1107989973884518550) (lf 138002669240400) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1810637) (lf 7674701321951836094524) (lf 1810637) (lf 1810637)) (lf 3195173)) (node (node (lf 34636696870935) (lf 8412634130898297126964) (lf 34636696870935) (lf 34636696870935)) (node (lf 175926021685296) (lf 1130524466708447312) (lf 175926021685296) (lf 175926021685296)) (lf 136904835899561) (lf 3260777))) (node (node (node (lf 598023) (lf 918836587625283642) (lf 598023) (lf 598023)) (node (lf 1400875) (lf 8412697199984778100822) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 7305766418486741418004) (lf 990904631520952460) (lf 990904631520952460)) (lf 8523800663)) (node (node (lf 5436219409) (lf 1135033558861054054) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 1022424877082640398) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 140750240350270) (lf 119311441649815) (lf 119311441649815)) (lf 141304358953151)) (node (node (lf 12416458905) (lf 9371981904228622581790) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 1130517866685792292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288977) (lf 7969930293024530235454) (lf 6510288977) (lf 6510288977)) (lf 3391803)) (node (node (lf 105014032031895) (lf 1116991671688233012) (lf 105014032031895) (lf 105014032031895)) (node (lf 13758963909) (lf 1153003977374351372) (lf 13758963909) (lf 13758963909)) (lf 2056363) (lf 3416479))) (node (node (node (lf 1384601) (lf 963882479503720524) (lf 1384601) (lf 1384601)) (node (lf 12684976293) (lf 9372081014206750490710) (lf 12684976293) (lf 12684976293)) (node (lf 14027432081) (lf 882793497961725974) (lf 14027432081) (lf 14027432081)) (lf 13872496543863466164312)) (node (node (lf 10134659219) (lf 9150368773764572102686) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 140754333892628) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900407449987383320) (lf 8117414159328276348964) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3211529)) (node (node (lf 14698373275) (lf 7896125293534955274286) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 1044959920468590648) (lf 16980091067) (lf 16980091067)) (lf 134705812644005) (lf 3227975)) (node (node (lf 1351717) (lf 963872581281824826) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 8117423153333391573004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17181573296) (lf 837756401169678366))))) (node (node (node (node (node (lf 548871) (lf 1035914784640122910) (lf 548871) (lf 548871)) (node (lf 11342749859) (lf 981886979791339578) (lf 11342749859) (lf 11342749859)) (node (lf 7047028807) (lf 1153042460281896972) (lf 7047028807) (lf 7047028807)) (lf 974947)) (node (node (lf 1812045835) (lf 1026932874152804428) (lf 1812045835) (lf 1812045835)) (node (lf 12685025421) (lf 1144034160576036954) (lf 12685025421) (lf 12685025421)) (node (lf 1728595) (lf 1153018271696814102) (lf 1728595) (lf 1728595)) (lf 141303956300009)) (node (node (lf 14161240211) (lf 7896017198347805163550) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 1022425977131155478) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762043033) (lf 1153018272770555942) (lf 136903762043033) (lf 136903762043033)) (lf 3178765)) (node (node (lf 10805797005) (lf 8043744282121173909550) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 1130512370738184252) (lf 1564735) (lf 1564735)) (lf 9003056068993060733092) (lf 3211601))) (node (node (node (lf 1204363) (lf 95666437881902) (lf 1204363) (lf 1204363)) (node (lf 15503532199) (lf 9372062984415078187066) (lf 15503532199) (lf 15503532199)) (node (lf 15638143177) (lf 990879888481943566) (lf 15638143177) (lf 15638143177)) (lf 2056403)) (node (node (lf 1207006482449645572) (lf 1026940570734198874) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 97318524510351) (lf 1135043453861691488) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832787605) (lf 140748227035162) (lf 14832787605) (lf 14832787605)) (lf 9187586568371679461560)) (node (node (lf 1482901) (lf 7896125284738862252062) (lf 1482901) (lf 1482901)) (node (lf 12819259543) (lf 124806919094328) (lf 12819259543) (lf 12819259543)) (node (lf 53332555817037) (lf 1153035865627951152) (lf 53332555817037) (lf 53332555817037)) (lf 3162391)) (node (node (lf 14832279693) (lf 9372062977818008420398) (lf 14832279693) (lf 14832279693)) (node (lf 12819226783) (lf 1022431477776384068) (lf 12819226783) (lf 12819226783)) (lf 13282196222757233557544) (lf 3490145))) (node (node (node (lf 1105927) (lf 1026919680013271092) (lf 1105927) (lf 1105927)) (node (lf 11342766245) (lf 1035940071327137868) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140421) (lf 720658413683654676) (lf 51132727140421) (lf 51132727140421)) (lf 16980549861)) (node (node (lf 96217938911371) (lf 138547391594592) (lf 96217938911371) (lf 96217938911371)) (node (lf 1450159) (lf 1022424876948422668) (lf 1450159) (lf 1450159)) (node (lf 1098999269451923604) (lf 990893083829436472) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 14020088513050138345532)) (node (node (lf 5972893719) (lf 9150566932148176764958) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 127558583844968) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510305311) (lf 8117450201319434911804) (lf 6510305311) (lf 6510305311)) (lf 3227943)) (node (node (lf 34636696838159) (lf 9150548929844295155764) (lf 34636696838159) (lf 34636696838159)) (node (lf 13356277955) (lf 140752723837016) (lf 13356277955) (lf 13356277955)) (lf 893027) (lf 3359091))) (node (node (node (lf 1187975) (lf 1026922978548154426) (lf 1187975) (lf 1187975)) (node (lf 1400995) (lf 1026938369496318038) (lf 1400995) (lf 1400995)) (node (lf 13624729743) (lf 1153040261795479572) (lf 13624729743) (lf 13624729743)) (lf 2040055)) (node (node (lf 10805715085) (lf 1144050653720461432) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 140754333843470) (lf 12550824083) (lf 12550824083)) (node (lf 972895731106496662) (lf 1044943975939375174) (lf 972895731106496662) (lf 972895731106496662)) (lf 17249067261)) (node (node (lf 50031738740763) (lf 8043591159733843034158) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150619963546) (lf 1022424878693253158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876195) (lf 8560280146579838173246) (lf 1876195) (lf 1876195)) (lf 3350935)) (node (node (lf 855771900802187406) (lf 9371981916323250487348) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 56630687899719) (lf 855771899526365196) (lf 56630687899719) (lf 56630687899719)) (lf 8389501005) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 1134993976576671774) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 9298140900131284402234) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 720658413281001486) (lf 5973352521) (lf 5973352521)) (lf 679987)) (node (node (lf 10403029131) (lf 1135019265209892940) (lf 10403029131) (lf 10403029131)) (node (lf 103365905563788) (lf 9298194960918998990938) (lf 103365905563788) (lf 103365905563788)) (node (lf 1794259) (lf 7969849206241004863510) (lf 1794259) (lf 1794259)) (lf 141303956283625)) (node (node (lf 1243006692703223812) (lf 9150395795362336374814) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9002839869819446395028) (lf 140754333909014) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 1153024869840420902) (lf 1794139) (lf 1794139)) (lf 3326221)) (node (node (lf 12684845205) (lf 981880382721572910) (lf 12684845205) (lf 12684845205)) (node (lf 4228243487) (lf 1130524465366270012) (lf 4228243487) (lf 4228243487)) (lf 108203214782563847118798918) (lf 3178841))) (node (node (node (lf 1597587) (lf 1116988373152940039) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 8412679180088710447180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 1153012773601722382) (lf 13758980291) (lf 13758980291)) (lf 1728691)) (node (node (lf 13758472331) (lf 1135026961791287386) (lf 13758472331) (lf 13758472331)) (node (lf 105015105904783) (lf 9372063007504822370404) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832836757) (lf 7305766421785276301338) (lf 14832836757) (lf 14832836757)) (lf 1024123)) (node (node (lf 10256777031044682629126) (lf 9298077834343338311710) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577454231) (lf 124807321747518) (lf 16577454231) (lf 16577454231)) (node (lf 1567305453124927564) (lf 8117414170323392626744) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 3293463)) (node (node (lf 990879889287708812) (lf 8043618184630142189620) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4228358201) (lf 1044959921273897028) (lf 4228358201) (lf 4228358201)) (lf 15638257865) (lf 3424613))) (node (node (node (lf 581639) (lf 1116991672560844852) (lf 581639) (lf 581639)) (node (lf 11879653541) (lf 9150611993433217990732) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947140) (lf 828750302298963988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443547829)) (node (node (lf 6420178585566483398790) (lf 1035953267547095140) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1450129) (lf 140754333827084) (lf 1450129) (lf 1450129)) (node (lf 5973401623) (lf 936852087324147772) (lf 5973401623) (lf 5973401623)) (lf 1153060609606975676)) (node (node (lf 10268893333) (lf 1035914782559698974) (lf 10268893333) (lf 10268893333)) (node (lf 16711622825) (lf 1022408385884373028) (lf 16711622825) (lf 16711622825)) (node (lf 8523571287) (lf 1153035866433257532) (lf 8523571287) (lf 8523571287)) (lf 3457327)) (node (node (lf 88521357615255) (lf 8412697181293080428596) (lf 88521357615255) (lf 88521357615255)) (node (lf 8338874188302428700867) (lf 140753059471464) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 909355) (lf 3408249))) (node (node (node (lf 1187973) (lf 1116994971095728186) (lf 1187973) (lf 1187973)) (node (lf 12550791339) (lf 1144031961552781398) (lf 12550791339) (lf 12550791339)) (node (lf 13960265870) (lf 7010456384819777716246) (lf 13960265870) (lf 13960265870)) (lf 16577781975)) (node (node (lf 14027071633) (lf 1144052852877934716) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286613) (lf 1022418280415428628) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108003719927611542) (lf 140752253616220) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227907)) (node (node (lf 10671579275) (lf 8043618181331607306286) (lf 10671579275) (lf 10671579275)) (node (lf 4094124085) (lf 140754334040102) (lf 4094124085) (lf 4094124085)) (node (lf 1876069) (lf 1153040265150922822) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 10805829777) (lf 7896125300132025040954) (lf 10805829777) (lf 10805829777)) (node (lf 12027736550504451858438) (lf 1153018271025725452) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 17248886993) (lf 3473791)))) (node (node (node (node (lf 1138821) (lf 810743599498428462) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1116994970223116346) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 7010456380421731205134) (lf 14027399367) (lf 14027399367)) (lf 2007267)) (node (node (lf 11476787339) (lf 117656804655190) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 9372081016405773746266) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 1153030366324899862) (lf 14430134467) (lf 14430134467)) (lf 136905641107641)) (node (node (lf 99516071190675) (lf 7896044219945569435678) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416606375) (lf 1022425977399590938) (lf 12416606375) (lf 12416606375)) (node (lf 104576584816600607743361050) (lf 1153022671488221232) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260687)) (node (node (lf 14832607387) (lf 9371927869829187059758) (lf 14832607387) (lf 14832607387)) (node (lf 69823216705583) (lf 140754334220348) (lf 69823216705583) (lf 69823216705583)) (lf 135805189808295) (lf 3342681))) (node (node (node (lf 106501) (lf 1144009971924451374) (lf 106501) (lf 106501)) (node (lf 3825541159) (lf 9371909871923351961676) (lf 3825541159) (lf 3825541159)) (node (lf 1794251) (lf 1153024868229808142) (lf 1794251) (lf 1794251)) (lf 8121131061)) (node (node (lf 1171471) (lf 1144034160575987719) (lf 1171471) (lf 1171471)) (node (lf 855780697969082510) (lf 9372081032898448162936) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 16443482309) (lf 828752502127525924) (lf 16443482309) (lf 16443482309)) (lf 2072827)) (node (node (lf 10671546515) (lf 8412679154799943008286) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974287270038) (lf 138001863934020) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1810651) (lf 1153042463234687032) (lf 1810651) (lf 1810651)) (lf 3244315)) (node (node (lf 990895282853150860) (lf 7896125296833490157620) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1441185969646010416) (lf 140752723689542) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 15638241481) (lf 3424615))) (node (node (node (lf 1630343) (lf 1144013270325116980) (lf 1630343) (lf 1630343)) (node (lf 15637815465) (lf 9372062994310682837068) (lf 15637815465) (lf 15637815465)) (node (lf 990906280989769924) (lf 1153022669609173012) (lf 990906280989769924) (lf 990906280989769924)) (lf 8121147495)) (node (node (lf 5435957263) (lf 1135032459483644004) (lf 5435957263) (lf 5435957263)) (node (lf 1482931) (lf 124805308334094) (lf 1482931) (lf 1482931)) (node (lf 7986667543) (lf 882809991307231294) (lf 7986667543) (lf 7986667543)) (lf 8523800687)) (node (node (lf 10805780629) (lf 9298185920734395400222) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 1022421580024102948) (lf 1531963) (lf 1531963)) (node (lf 1576312652178309150) (lf 7969885257028256448574) (lf 1576312652178309150) (lf 1576312652178309150)) (lf 3277113)) (node (node (lf 105014166282391) (lf 9371927873127721943092) (lf 105014166282391) (lf 105014166282391)) (node (lf 13758931139) (lf 1153002877862707212) (lf 13758931139) (lf 13758931139)) (lf 1859787) (lf 3219847))) (node (node (node (lf 1253521) (lf 1144016568860000314) (lf 1253521) (lf 1253521)) (node (lf 11879669925) (lf 9371981935014948159574) (lf 11879669925) (lf 11879669925)) (node (lf 1513254010118275088) (lf 828750302433181718) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 66528440295481)) (node (node (lf 1812111379) (lf 8043564129339985739806) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 1022425976996937748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691792317210438467608) (lf 1153018272636338212) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3547567)) (node (node (lf 14698111123) (lf 9150422825756193669166) (lf 14698111123) (lf 14698111123)) (node (lf 12685107381) (lf 1022420481854636088) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280644) (lf 1153049062720471132) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342661)) (node (node (lf 12013838499) (lf 9298077849736501100602) (lf 12013838499) (lf 12013838499)) (node (lf 14430036163) (lf 8117414146134136815628) (lf 14430036163) (lf 14430036163)) (lf 17181769936) (lf 783713205641134110)))) (node (node (node (node (lf 1138823) (lf 963865986695086126) (lf 1138823) (lf 1138823)) (node (lf 10847144904496058220550) (lf 9371972912422530613306) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270277) (lf 828750301896310798) (lf 14564270277) (lf 14564270277)) (lf 2023651)) (node (node (lf 7453250302387237781643) (lf 1135024762902249558) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91276186993368266130636814) (lf 1144039658134208608) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14832836819) (lf 846764701211131930) (lf 14832836819) (lf 14832836819)) (lf 136904835801273)) (node (node (lf 12147925139) (lf 8486340030305348829214) (lf 12147925139) (lf 12147925139)) (node (lf 16577454265) (lf 124805711134758) (lf 16577454265) (lf 16577454265)) (node (lf 1126020867820175514) (lf 1153025970023153712) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3227925)) (node (node (lf 12684894349) (lf 1135002771931267118) (lf 12684894349) (lf 12684894349)) (node (lf 12819325087) (lf 1044959920871243838) (lf 12819325087) (lf 12819325087)) (lf 1108012517094375590) (lf 3244383))) (node (node (node (lf 1155205) (lf 918833289090400308) (lf 1155205) (lf 1155205)) (node (lf 7046766629) (lf 9150566957436944203852) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 1153030365788028942) (lf 1679437) (lf 1679437)) (lf 16980582645)) (node (node (lf 9961448981879765196806) (lf 126452763508832) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3288719401) (lf 137999447851020) (lf 3288719401) (lf 3288719401)) (node (lf 1098999269854691524) (lf 140749300826160) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 2072701)) (node (node (lf 7895918115861830975622) (lf 9371909846634584522782) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 124809066578008) (lf 1515577) (lf 1515577)) (node (lf 2072797) (lf 7969849227131725791292) (lf 2072797) (lf 2072797)) (lf 3260709)) (node (node (lf 2080595991) (lf 9298077846437966217268) (lf 2080595991) (lf 2080595991)) (node (lf 175925887434800) (lf 1044959922079203408) (lf 175925887434800) (lf 175925887434800)) (lf 16712016073) (lf 3359083))) (node (node (node (lf 204817) (lf 963872583764852794) (lf 204817) (lf 204817)) (node (lf 3959808043) (lf 8486484176279750525014) (lf 3959808043) (lf 3959808043)) (node (lf 990906280989720716) (lf 7674701299961603538964) (lf 990906280989720716) (lf 990906280989720716)) (lf 7986798679)) (node (node (lf 9731956877) (lf 1135033558995271782) (lf 9731956877) (lf 9731956877)) (node (lf 1532083) (lf 1022425976594284558) (lf 1532083) (lf 1532083)) (node (lf 135804250415255) (lf 891820489096872004) (lf 135804250415255) (lf 135804250415255)) (lf 140754603163894)) (node (node (lf 14563942553) (lf 9298275992726942973982) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 1044959919126413348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555800657) (lf 8117504245614475083838) (lf 53332555800657) (lf 53332555800657)) (lf 3440955)) (node (node (lf 105014032031887) (lf 1135006070466150452) (lf 105014032031887) (lf 105014032031887)) (node (lf 15369576645) (lf 6493947545257412608012) (lf 15369576645) (lf 15369576645)) (lf 1663147) (lf 3441021))) (node (node (node (lf 1646745) (lf 981896877879017548) (lf 1646745) (lf 1646745)) (node (lf 11476967565) (lf 1026940568519573594) (lf 11476967565) (lf 11476967565)) (node (lf 1712329) (lf 891800697216483350) (lf 1712329) (lf 1712329)) (lf 13872496543863466164280)) (node (node (lf 10403094675) (lf 9297942726354516951070) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 124805308399638) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384969) (lf 1153024869706203172) (lf 14564384969) (lf 14564384969)) (lf 3227913)) (node (node (lf 102815008776339) (lf 8043699246124900122670) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548469) (lf 140752723574840) (lf 1548469) (lf 1548469)) (lf 128108474179749) (lf 3260743)) (node (node (lf 55528894308389) (lf 8486466146488078221370) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 1153025967607234572) (lf 1646665) (lf 1646665)) (lf 140753059315888) (lf 963857190736281630))))) (node (node (node (node (node (lf 155659) (lf 1035914784774340638) (lf 155659) (lf 155659)) (node (lf 125905424130211) (lf 8412697184591615311930) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436416069) (lf 720657313769357326) (lf 5436416069) (lf 5436416069)) (lf 974931)) (node (node (lf 1812062219) (lf 1035940073407561804) (lf 1812062219) (lf 1812062219)) (node (lf 12684927117) (lf 8486529214475047567450) (lf 12684927117) (lf 12684927117)) (node (lf 6107619411) (lf 1153022669743390742) (lf 6107619411) (lf 6107619411)) (lf 141303956299993)) (node (node (lf 7748434236364146507923) (lf 8043591150937750011934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 1130517865746268182) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711885001) (lf 8560118003799113007142) (lf 16711885001) (lf 16711885001)) (lf 3195149)) (node (node (lf 12684894363) (lf 963865984212058158) (lf 12684894363) (lf 12684894363)) (node (lf 4228341807) (lf 1130517868296405052) (lf 4228341807) (lf 4228341807)) (lf 1099004218327990436) (lf 3244369))) (node (node (node (lf 1335435) (lf 1026916381478387758) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 9372080998813587701818) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 1044923084010487822) (lf 1663051) (lf 1663051)) (lf 2056371)) (node (node (lf 1207006482650996740) (lf 1026940570868416602) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 105015240155303) (lf 1144050653250650208) (lf 105015240155303) (lf 105015240155303)) (node (lf 14161584277) (lf 1153018271965249562) (lf 14161584277) (lf 14161584277)) (lf 9445854497302006923448)) (node (node (lf 10256524826167014998022) (lf 8043699237328807100446) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12013854871) (lf 138001058627640) (lf 12013854871) (lf 12013854871)) (node (lf 68725987057755) (lf 1153040263674527792) (lf 68725987057755) (lf 68725987057755)) (lf 3211543)) (node (node (lf 14832607381) (lf 9372080992216517935150) (lf 14832607381) (lf 14832607381)) (node (lf 17114325167) (lf 1130517868833275972) (lf 17114325167) (lf 17114325167)) (lf 15638257893) (lf 3514795))) (node (node (node (lf 122887) (lf 1026919677798285319) (lf 122887) (lf 122887)) (node (lf 11879653543) (lf 1117004865827766348) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 7010438369321756573716) (lf 44535388872717) (lf 44535388872717)) (lf 2072821)) (node (node (lf 10671480971) (lf 138547525812320) (lf 10671480971) (lf 10671480971)) (node (lf 11879702697) (lf 1022425976460066828) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854576788) (lf 1044936279357980728) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 114852565098911132447113276)) (node (node (lf 3825410069) (lf 9298140884738121613342) (lf 3825410069) (lf 3825410069)) (node (lf 12416622761) (lf 138004279853160) (lf 12416622761) (lf 12416622761)) (node (lf 8523620439) (lf 1153029269363392572) (lf 8523620439) (lf 8523620439)) (lf 3309863)) (node (node (lf 2080563215) (lf 9298122882434240004148) (lf 2080563215) (lf 2080563215)) (node (lf 13624713411) (lf 140754334449752) (lf 13624713411) (lf 13624713411)) (lf 893003) (lf 3424627))) (node (node (node (lf 1253511) (lf 1026922978682372154) (lf 1253511) (lf 1253511)) (node (lf 1532075) (lf 1035945568885276758) (lf 1532075) (lf 1532075)) (node (lf 13960298694) (lf 1153042460818767892) (lf 13960298694) (lf 13960298694)) (lf 17114783975)) (node (node (lf 11879456909) (lf 1144050653250650119) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 124805308383252) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068054) (lf 1044949473497514064) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17249067257)) (node (node (lf 10404224882845061103626) (lf 810743596881182766) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9224218816401005428890) (lf 1022425978204897318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892579) (lf 1153042463637340222) (lf 1892579) (lf 1892579)) (lf 3375425)) (node (node (lf 855771900802154638) (lf 9298276004821570879540) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12027664485213765386246) (lf 140748226920460) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 8523735143) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 1144001175697211422) (lf 548883) (lf 548883)) (node (lf 12148088997) (lf 9371927876426256826426) (lf 12148088997) (lf 12148088997)) (node (lf 7047094345) (lf 7010438366023221690382) (lf 7047094345) (lf 7047094345)) (lf 111830139851395718072385586)) (node (node (lf 11476770955) (lf 1135019265344110668) (lf 11476770955) (lf 11476770955)) (node (lf 103365502861452) (lf 9371981937213971415130) (lf 103365502861452) (lf 103365502861452)) (node (lf 1728707) (lf 8117423158830949711894) (lf 1728707) (lf 1728707)) (lf 141303956283609)) (node (node (lf 10182836929063844724740) (lf 9297969747952281223198) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 124805308432410) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241869851) (lf 1153025969352065062) (lf 6241869851) (lf 6241869851)) (lf 3162383)) (node (node (lf 14832328853) (lf 8486484154289517969454) (lf 14832328853) (lf 14832328853)) (node (lf 8523341871) (lf 1044959920737026108) (lf 8523341871) (lf 8523341871)) (lf 108203214782563847118798886) (lf 3211609))) (node (node (node (lf 1597603) (lf 1135002772535476270) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 8486466156383682871372) (lf 1384489) (lf 1384489)) (node (lf 14698520779) (lf 1153018271159943182) (lf 14698520779) (lf 14698520779)) (lf 9224480056518695862450)) (node (node (lf 1187981) (lf 1135026961925505114) (lf 1187981) (lf 1187981)) (node (lf 105015105872015) (lf 9372081021903331885156) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443449541) (lf 7969849208440028119066) (lf 16443449541) (lf 16443449541)) (lf 1040507)) (node (node (lf 10268893331) (lf 9371864810638310735902) (lf 10268893331) (lf 10268893331)) (node (lf 16577257623) (lf 138001461280830) (lf 16577257623) (lf 16577257623)) (node (lf 1567320846489067610) (lf 1153024871048380472) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3326231)) (node (node (lf 990895282853200020) (lf 837768493180338228) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4228358193) (lf 140752723673156) (lf 4228358193) (lf 4228358193)) (lf 15638257833) (lf 3457381))) (node (node (node (lf 1171591) (lf 1116991671687872519) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 9371972922318135263308) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301381) (lf 882793497827508244) (lf 121510062301381) (lf 121510062301381)) (lf 2007221)) (node (node (lf 1187857) (lf 1117018060839911524) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1022398488803180558) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 972880884343177276) (lf 48934106488855) (lf 48934106488855)) (lf 1153060609606779068)) (node (node (lf 10805780631) (lf 1116979577060327454) (lf 10805780631) (lf 10805780631)) (node (lf 16711622809) (lf 1022413883442593828) (lf 16711622809) (lf 16711622809)) (node (lf 6107619359) (lf 1153040264479834172) (lf 6107619359) (lf 6107619359)) (lf 3309873)) (node (node (lf 88521357615247) (lf 8486484157588052852788) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 140754334580840) (lf 1613893) (lf 1613893)) (lf 811051) (lf 3424633))) (node (node (node (lf 1253509) (lf 1116994971229945914) (lf 1253509) (lf 1253509)) (node (lf 11745452171) (lf 9150611998930776129622) (lf 11745452171) (lf 11745452171)) (node (lf 13557612686) (lf 1153006177068728342) (lf 13557612686) (lf 13557612686)) (lf 2023655)) (node (node (lf 14027202705) (lf 6641611579735509680158) (lf 14027202705) (lf 14027202705)) (node (lf 31339638464533) (lf 1022420479438716948) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 140753058922600) (lf 1777753) (lf 1777753)) (lf 3293443)) (node (node (lf 12550660251) (lf 837765194645454894) (lf 12550660251) (lf 12550660251)) (node (lf 8389107771) (lf 1022418282294476848) (lf 8389107771) (lf 8389107771)) (node (lf 57731139018789) (lf 1153042464174211142) (lf 57731139018789) (lf 57731139018789)) (lf 3547567)) (node (node (lf 88521290481808) (lf 8043699252721969889338) (lf 88521290481808) (lf 88521290481808)) (node (lf 13490512067) (lf 1153022669072302092) (lf 13490512067) (lf 13490512067)) (lf 17248886961) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 837765197128482862) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1135009369001033786) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 1153006176531857422) (lf 14564270279) (lf 14564270279)) (lf 2007251)) (node (node (lf 13624270987) (lf 1035945571099918422) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 1035953265466703968) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 1153040261929697302) (lf 14430134419) (lf 14430134419)) (lf 141303956185305)) (node (node (lf 10268876947) (lf 8043618172535514284062) (lf 10268876947) (lf 10268876947)) (node (lf 12416606359) (lf 1130517866014703642) (lf 12416606359) (lf 12416606359)) (node (lf 121510733373595) (lf 7010609521500759752752) (lf 121510733373595) (lf 121510733373595)) (lf 3326223)) (node (node (lf 10805747853) (lf 1026916379263762478) (lf 10805747853) (lf 10805747853)) (node (lf 69823216705567) (lf 1022424880303865918) (lf 69823216705567) (lf 69823216705567)) (lf 1108013067185963206) (lf 3359067))) (node (node (node (lf 172037) (lf 837768495663366196) (lf 172037) (lf 172037)) (node (lf 7046766631) (lf 981896875395989580) (lf 7046766631) (lf 7046766631)) (node (lf 1663115) (lf 8117423154432903200782) (lf 1663115) (lf 1663115)) (lf 8389566565)) (node (node (lf 81604190059559036492267526) (lf 1144034161180262490) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 855780697969049742) (lf 1022398488668962828) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832672917) (lf 140748495519780) (lf 14832672917) (lf 14832672917)) (lf 2089211)) (node (node (lf 118208171532435) (lf 8486466131094915432478) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107986675349635222) (lf 124807858618438) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14832853197) (lf 7231979464182001549372) (lf 14832853197) (lf 14832853197)) (lf 3277083)) (node (node (lf 1302559) (lf 8043699249423435006004) (lf 1302559) (lf 1302559)) (node (lf 1441185969646010416) (lf 140754334302278) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 15638241449) (lf 3457383))) (node (node (node (lf 204807) (lf 1144013270459334708) (lf 204807) (lf 204807)) (node (lf 15637881001) (lf 9372081008709192351820) (lf 15637881001) (lf 15637881001)) (node (lf 936861435992506508) (lf 1153024868632461332) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121147479)) (node (node (lf 3288473613) (lf 1144039658604183652) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 87970460688398) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 972881983854805054) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8523800639)) (node (node (lf 12416393365) (lf 9371972897029367824414) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399003) (lf 1022424878559035428) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321753) (lf 8117459209618201296958) (lf 6510321753) (lf 6510321753)) (lf 3309881)) (node (node (lf 105014166282383) (lf 1026919677798645812) (lf 105014166282383) (lf 105014166282383)) (node (lf 125907840311491) (lf 720658413146783756) (lf 125907840311491) (lf 125907840311491)) (lf 1859755) (lf 3375485))) (node (node (node (lf 1384593) (lf 1144016568994218042) (lf 1384593) (lf 1384593)) (node (lf 12685025451) (lf 9298276023513268551766) (lf 12685025451) (lf 12685025451)) (node (lf 12396644407632368042000) (lf 846764700942696470) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 66528440164409)) (node (node (lf 1812127763) (lf 783713203023888414) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 1044959918052671508) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691900403601495359512) (lf 8560118002699601379364) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3383707)) (node (node (lf 12550627467) (lf 9297996778346138517550) (lf 12550627467) (lf 12550627467)) (node (lf 12685107381) (lf 1022424879901212728) (lf 12685107381) (lf 12685107381)) (lf 107598678076773038304280612) (lf 3162439)) (node (node (lf 12013854883) (lf 9371864826031473524794) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 1153024868095590412) (lf 15503777987) (lf 15503777987)) (lf 17181769904) (lf 810734803271188510)))) (node (node (node (node (lf 1204359) (lf 963865986829303854) (lf 1204359) (lf 1204359)) (node (lf 10847144907794660253702) (lf 9150620990736868098106) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638012101) (lf 846764700405825550) (lf 15638012101) (lf 15638012101)) (lf 2023635)) (node (node (lf 1155085) (lf 1144031962022789206) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 1117019159478976608) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564352197) (lf 855771900465889306) (lf 14564352197) (lf 14564352197)) (lf 9445854497302812360920)) (node (node (lf 12147957909) (lf 9150422816960100646942) (lf 12147957909) (lf 12147957909)) (node (lf 12416508055) (lf 137999850668070) (lf 12416508055) (lf 12416508055)) (node (lf 9224362949183415074970) (lf 7674728336952530599984) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277077)) (node (node (lf 14832377997) (lf 1144009971320225838) (lf 14832377997) (lf 14832377997)) (node (lf 17114325179) (lf 140752723623998) (lf 17114325179) (lf 17114325179)) (lf 1908841) (lf 3318163))) (node (node (node (lf 1220741) (lf 963869285229969460) (lf 1220741) (lf 1220741)) (node (lf 3825606697) (lf 9298140910026889052236) (lf 3825606697) (lf 3825606697)) (node (lf 44535388921925) (lf 1153040261392826382) (lf 44535388921925) (lf 44535388921925)) (lf 16712114405)) (node (node (lf 9961448981879698046982) (lf 126452897726560) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3288719377) (lf 1022407284762116108) (lf 3288719377) (lf 3288719377)) (node (lf 990910679371776148) (lf 855785095008075832) (lf 990910679371776148) (lf 990910679371776148)) (lf 14020088513050675347548)) (node (node (lf 1253401) (lf 981871586628550686) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 138003206111320) (lf 3825639449) (lf 3825639449)) (node (lf 16980353229) (lf 8117423179721670639676) (lf 16980353229) (lf 16980353229)) (lf 3309861)) (node (node (lf 34636696870927) (lf 9371864822732938641460) (lf 34636696870927) (lf 34636696870927)) (node (lf 1597507) (lf 1130531063778312272) (lf 1597507) (lf 1597507)) (lf 16712016041) (lf 3457387))) (node (node (node (lf 335889) (lf 963872583899070522) (lf 335889) (lf 335889)) (node (lf 3959775267) (lf 9150566962934502342742) (lf 3959775267) (lf 3959775267)) (node (lf 14027415751) (lf 7969849205141493235732) (lf 14027415751) (lf 14027415751)) (lf 17114800375)) (node (node (lf 10805715087) (lf 1144040758115811430) (lf 10805715087) (lf 10805715087)) (node (lf 1466531) (lf 1022438071222370318) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 936856485370658884) (lf 118211661586583) (lf 118211661586583)) (lf 1153061709118619838)) (node (node (lf 14564139161) (lf 9372062969021915398174) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276715) (lf 140752723410980) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401323098192) (lf 1153035866567475262) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3473723)) (node (node (lf 105014031999119) (lf 1144013269855109172) (lf 105014031999119) (lf 105014031999119)) (node (lf 15369609413) (lf 1153006176397639692) (lf 15369609413) (lf 15369609413)) (lf 137454121730218) (lf 3473789))) (node (node (node (lf 1646761) (lf 981896878013235276) (lf 1646761) (lf 1646761)) (node (lf 12684976269) (lf 1035947767908532314) (lf 12684976269) (lf 12684976269)) (node (lf 1712273) (lf 990879889018814486) (lf 1712273) (lf 1712273)) (lf 13872496543863466033208)) (node (node (lf 10403111059) (lf 9371729702649489375262) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 137999447932950) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711885015) (lf 1153025969217847332) (lf 16711885015) (lf 16711885015)) (lf 3260681)) (node (node (lf 102815008776331) (lf 918829987938271278) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091061) (lf 140754334187576) (lf 16980091061) (lf 16980091061)) (lf 1099005867797004484) (lf 3342663)) (node (node (lf 10773132748219717271556) (lf 9150548933142830039098) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4899528773) (lf 1153029266142167052) (lf 4899528773) (lf 4899528773)) (lf 974965) (lf 981871589245796382))))))
set_option maxRecDepth 524288 in
private def p26737 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aec39d886b11c20dbc1c583b71c921b0239dcbcf16da162c5db43519d32188c30d86130e760d4446a85b30bee17d42bf86a10b02094c07780430102379450d86bb172a0dcc1b782131071286e311861b0b32015435d88dd10e6286c1b6821310a5286e5c88b630b162e1246ace991436235412985bf0bed3a6630d86130b7a3a4e2fa8b7f88421a7a46ac3510e76176c5bf85fb1d26234c46a808101d20a32749c6bb172a0dbc433886516963a3e076808096ff0d4439d86bb16fe2e541b7886710ca3a2a5bfc35111a623547454a1b86a21cec30d86130d4216fc2de8b9516fe0ecc5a58b730be23a4a4f0c0af05190d4639d861b0d76184c4528b9506a23a1c35143518b660d447478a1b06da2782747c3510b6626c61b9836f1361229630d86130d3e057c350473b8c36184c39d86a3114a3a1e0ae8b4a914b184c30d873b0d4216f42df8e8f1d0e2d2c74988a503422f2a749c5d90bf63a4c0758e989d3b184c30d86a10b7a16fc74dc5d9059a3a660408de1009e11a274bc7070faa1c9a45cc54314b5229635c88a50a4e11fc45c48a5914a29f4241852b147122ee28486a2914b229c4528080917322e445d80809d2b377437d473b8e761a745a581990342189430984c08dff1bfc08687c10e3d380e0d48e02877b1f643ed876907793a4e5e085d9008600f422b8bb1159a111c442473b9d1e1adc30d86130ce617dc2fa869f04a603bc210815f1d222f3c162828505022b345b08035047a3a4c2d287b90faa1cec10081f116da0c646f28ba1071e209a749c40508162edc5d8805500860202748c8d711b20202747c6230c2616cc2fb82810b013a3607180809d170b340404e8988fe0202743c6b7155e1ae4544854315353a166c383b69d07057c0404e5f858a0ad2263c6b51cbd12fe25f8617098d147e735851f0bbe126c24c82691d0309940184e7f82de36561bc8d949cfb1adc33386de9cf703ac0f7478b8fa21e2a73cc15f04a639de07780809ceb1dbc3b14e738f861eda705c5d31c161d7a738c3f90b2d1f963f287590db31abc36c860906b139be6e787d69bb31acc1c481651b120d6c2e88dd89b130e246c44e6d84560aca735c5d50c52147a734c3d50061399e12983529ccb11e42344e63883e02026bfc42f091a14c428f4d7d8d7635f41b38d7f05c60b947124e6186f61aec72fc53d1b011cc63e987309bef37dc0304d7d8d76177413882731af91d5e3cf87569cbb164c2e04e5b8f7e174a72cc4350bbd395e33486dc88631aec31682e305ca10c429046f18de21f6272ac2dd1c25364635d8d908def1bdc3eb86c09ca7032c2354e5182de3902727c6190c5a1302726c0b305191e5e3f387969c970fe46bc4e498fb21f6c3b447a59c7a177a379c6f30f49391e24584e69c8b09cc0bf8e209c8705bc710c39d0d763882704c6bb05ba3822720c6bb05ba0e741b14e3f891e124401844eb8ce204ec19d44e589d6187c2724e3d886e10cc0184e3b8d5e1afc71cce111c6f1abc32c85e70db138d62b383f90cda1672719c42b1bd138c637286de9c5f0e9c36f4e2d849609142c04e2b8ace15ac11647bd8dee1ef42e94e298ba61f5c3f387bc9c4f338414482c504591e6637987989c4b10ec218c439006110b6218842d0061388e0c9828c8797026c1e5810500611ed63da87ea9c430b741b44e1f8ad215ac01847818f861e0270ec6af0db137fe16e86bb073a09b46ff46458aca19142c04e1b873a385a70cc3790511385e13382dd0d7637fa70ac5651bd1384e338813b066938466fd87e49c1f18b427647b58fa21ed2706c25d053d382e3e187be9c130e741b04e0781660a3a702c4930ce204ec2764e0383461302700c15f06a537fe0b783689bfb1e5c6fdc7e70fad37e63e1874c9bef1f0437f4311808209140f98214860f0c1c30c83109beb124c28d4df385ae0d826f8c671027937be16a83349af319bc6bc4ded807e055c0404deb8c9e0c2a673c05304c609941164ce58aca15a41f04ce1848e09141444cdf99be33842038ce699bb337467283ff19c13376202840b19b9337e207840b19bd37a635d82670bbd379e21585de9bcb014c12480809bc7098c21785de9bc3015420c80809bbf065c0ce830e9bbb1f5439d4ddb82b607ba3bbc7d30eed376630685149baf1ad432286cc9bab108c0404dd39ba61b1c3eb86f70eb21f141ac85cf0c1d374e2e285c91ba3183c1ac87c70fa21d726e7c7e70eb1373609d81e89af735ec2904dcb87ea00c26e4c13b09cd36f635c85351b79371e16b830e9b8b191c6e14d9d8d6a36726e1c6b5070636726dec1711b7937062b2857e9b7f19c43174dbd891a146a6ddc6b9085e147a6dcc125035d363e0b88d8e9b6f0eec37ac6f50ed936d620e869e9b671b142e48358841f083c0404db18d72124c21a85189b5f1ae46c74dad842636ae2b283df0b0d36a635d826706cd369e1338da58d760b741b04d9786b6180c6cb4da38fd236863ed875a9b3f0b441ac4d9d8a7a1b426cdc6470d9936661a083b89b2f0d742e486c09b2b099c1b24d938b3e19f26c8c26706f20b741b34d8f886a124c2904d8d8c6217943604d8b89e2195c31a83410cfd3626358816506b9361e3b38d858fce1f926c1c1250615360632386d09aff147c31683669afb147c6bdc499093600c26bcc567045616726bbc66b0dc1) (q (ReplayFast.packedGroup 6 0x17ec32082a11d7221441a8882f1d7a22042d588db0bd201c40318019045a010c39d88d30ac200f415d801b0fe60b3c16e88710d6609741b683590ebe1f0c3df82e98ba6109c22b85df111a09dc221843f17e5006e75c88510cca236c2b0803f00861a74174801b0c5a130a00dc6df11d602d40388063003208b403780170c5e0cec00d813d09be11b200dc8db0d5e02d441785e900e2018c00c822d003601cc27583fb09a2177423444d1807a01042ef828f084e0dac73f887104ba0b44705835885d33ae44288665016a20bc2b087a110162f04475846b086a154445642a19d72214433280b506a220bc75e88810b56236c0388063003208b42cf80430e76234c2b0803d008217c475d828b0ebe1d742ee87c30fa21edc3e382a10fe60ba436f88eb0cb22db41f1846e85d318b41338325170a1daa150ceb910a2099c43882d10d6619944178ebd0b56236c2cf869d16661b7c475865916da183c26883e3090a138c44d41fd83fa17ec021873b11a61a4c3208eb910a215cc1a8882f1d7a22042d588db0bd201c40318019045a158415d82a10fe6336c332882f0bd23ae442882a10c5e1214036803f002a018c3d08bc1019a23ac6038ad70cb23ac4174876d0c1e1dbc3e447f39d72214433286a31d8e0cca150c2cf05ba21c4359825d06da0d641508df90ebd1e861898ebf090a18ba0fec0430e76234c34986411d7221440fe86650ae615c41a8882f1d7a22042d588db0bd2158401e804108e217c475d828b05221d643af825b04ce1f9c3e188710f421d343df86b30542174c15f87f30d4613bc23c888d118a11042af4b8584b60ea46e888eb0c0e2db426883e309da226a3f9ceb910a221c41688665105e3af42d588db0fe600f4019833d0d3a331c5998be519ae110c0a484091d652cce41783130c5e121475f876b8dba0eaa349c351105e3af40388063110216ac00c822d11b6010c39d88d30d263adc2fd882f05763ae43b5863b10a11dae2cf8561007e010c3328eb910a231646278b3319aa2f0475882e9062623ac3b5862f0cb21f442428b8498b33ae44288665007e010c3518ec318b20bbc6984ec390a2158401e80431d8e0b3c16e88710d6609741b683590eb21f9c3d485750bc63b0a763c06f002e018c3178337090a136475f813c9d8b10347514ebf873a374412e88709ba30e741d4887111d61acc1b682d10cb2374275bc69300861cec4698eb910a218ec75b882e8d27220432186931d7e214275bc3511d7a22042cf80430e76234c2b0803d008217c475b4eb9807e010416a8eb89d872234760c42b08ad3afe01f8043189e0bbc6604ebd871e363c32f88ea9d7700fc01e804105160a4412d826706d621c43598359059e0b444288eb986960c3275bc28b0522096c133836b10e21acc16883590eb21f9c3d485750bc611e44464eb584622da2751cea300c1220632088809d67018475180a69d630bbc17883b49d5f0de443846ab84ce1aaa6c7c385071e1b7c4754cc786d60de417a88710ea21acc12e87e70eb20d6265ac041008632d4663856f198122061a8888111d6197c35085f70dbe0aec5e0c385067a0e7c1d3834b10e220bc42886b304ba0b441b683b506b2221e6e7876691030d44462854b0a86151c40588ad1b1e226a39dc5650e7521f616e83328e7718fc2d9857e8d570de414743518bb61cec3558041007a0d44757803d0086176422b8bc111190d46355803d00861cec2d583510bb2178431b8eb108ae00f402186b710fa2f04448487d807a010c35c86bb1782221c42c887d11020e2c2938e3a9d631aac01e80410e76176c757c5f105153ab627f84e28f5f1f0c3d74bc197822ec42238acc9d331adc35d82ab07552ede1ca8b9896db179c2c646fd8f961bf403046ab8c26186c74c873b0b7e1aac2fd8b6d176e2d2a74ac0611d2a07fa755c6370bc21584186830b03f60dac2bb86c11d531eb43e887dc9d43054404042a7854e08b2743c34f01012ede50d88d50d451e363c687258fa61c9246ac15b11a92db62ec88a5809e015423446ab86a2229439d85bf0b3e3a642f88e871d422db430d86130d4618dc2f085610d5618946f684c309820f3c29185750f5a1f443ee86be8dff1bfc0304b6d978e2dcc312861b0bb60144027805300aa2c345728b6d05662edc2748297099e207a753c78f0e371f5438d4ea58a52292a751c7070df53a1e7438ea181da2d2a743c69d0b7e3a1a74fc5290a4e220a743cb631d0e02025b1c05300a2186c313833696c303cc09448a58e7616fc74c86270c36184c5b085fb16c61a8c452847f0a12020274ecaa9150615345354e9b96da2b9414b8b729d130fec2374bcf80a2014c19d4b638e762d842fd85bf06a215b474c85db069e2f3c074828d16c60a2a5e7c69d0d721adc312861b0102378402888af11da13a42a6889c97231f445c2c7c70c1d2d8e17f821500423a223c8c7cb0f211c3e3e9870e96c31cec74c861b0c262d84351834f0b7e17c474d47858f0a1c1e3ea870696c31cec34e85f10a123a7250dc15d11ab03ac04048a580a2014c19b473b86a23a64311861b0c2617dc2fa86a1114a094c07788d5143602046f280550b321cec46e48d591aa286e0208043179e2d842b78bb091ab03bc309861b0d42094c15d88a501023794311861b0b32015431b85e10c261a8419e86b70d56) (ReplayFast.packedGroup 6 0x1c0239ec7c10e791c2e3e0870a8f4f1f043dd47158f821c523bec7c10ef91bb63e586ec8ee71f2c3b947458f961d12394c7cb0e511c763e5871c8ef71f2c3bd47838f4e1e0a3cfc7c31cb51e6e3e887ce8ea71f443a947958fa21eb23b2c7650f351dd63b287748f131d943ca477f8eca1e223b8c7650efd1d3e3cf874e8e8f1e7c3a3473f8f3e1cfa3a0c7d50ee11cce3ea87328e071f4c3a0460f8f92183a380c7c50c1d018638180608df71c0403046f98df60182377c6f900c1004e37780128ddb1bb400943598d660d621adc6b306b51afe35686be8d8f1ab436346c58d5a1b126c6c6ad1b19145635885148aef15842bb45798ac215e2213c6b7084d233623c88cc9b2b1aec6ca4df384c6397a6f8c6b71cad37460288df09b031ad46c04d9b8d6a366a6dac5651c59367e35c8df49b1f1aec6f9422d80a608b21fdc05507f51b7e35b86de8dbb1adc36e46e18d6e1b826bbc6b71aed147635c851c8a371ae428d43698d760da2290c6b90a41146635c851883f315ac0fc43cd8ad20f322cec5670b3904f6028813c819b013c06645818aca16022c2c5650b09166e2b3859a8b33159c2cc45978ace165a10ac04104290f8602183e086c31aec1b043638d760d8a1b2c6bb06c90d9e35d83668b0715942c145878aca161a368c6b50da11b3e35a86ce8d9b1ad436646cb8d6a1b2a627c6ad189d35fe35c8d7e804301040104d878d7239aa698c0531c5533960218ce4812f033404a80970bbd042e030810b0e361bea687c3fb0ad20f243174cfd8c5e041c04e4cd7892a125c018409d8bae175404e8e1e8b1f179c2c74cd5809e014c15947598ace08ac3ac4cc78c7e16cc34f4cb985ba0e742754c5998b2152c2a1894698b32a0c2a88950989f1ac43578a9497e7198c2b385ab1ce12f9602a84e4978315ac2eb8215051522ee32088ba973f0b343db4b8598720a5c68748ad869e22b22bfc63f1b6a15fa5aac6630c822cce27f86a295af00a421b8e888d53099c1bc818505191a9e35386110d5126c621b80c70139234e0a981510d452336215846a918b1904246862e915b0d34040488d8cca16fc1a686a0804301a40108214910311e42fd47d98c823a4a3dbc47f0bf51dbe332834f02620cd23b1c5bd08fa17d21dac7630ede0ed237bc6ad0ded1e8635687a08edb18dc2f086c18d5a1b023adc5670eb11d36133828a884f197c36f401b8ae6006a1a8c3910ae1018e67e8c5705de34ba00dc01b00861cec1a8874d1102109c30e856700de01b40fe8845102620dc3db85e10c6e0e1c42a86df075207bc0314427803618e4440874d0c3a159c021873b00de01b41a88373084e209c41485e10eda20cc36f83a903de2d22213c01b06e622043a6861d0ace010c39d804106a21d6c36f87d911be21d41c38b55172e235c2b784268fb30e3c5cf475b8e9a175c020803d1102006c1b9828b057618e435680430e7600fc1c28af916be0bbc1db87690fb61f643ad86c10ed6178443248818e9a0de42eb880b807a0104147474d8036010c39d83510e9a202c35581fd0f6f110c3568845102620dc2f086370bd60dbc3db480b8cca07f436e885480c720dc1b7801500da018c06688130d5a0064038822d0d8230a43ec87db0ed232e414b83ba8fe7361c1dc47e58e62059a361c6ad0d851dae12e8d9e8eb316ac33085988e9b0b9c00d86ad00861cec332876b0d561d6441388651362110c3a647598036178431c86ad007a01041b984430eda1b043eb87d90fce1f6c3ac876907760aec14587c704b6367c434476b86a2199436e80430e76235c1a886650dba006c1b986ab0bc218e4356883310ea097416883870ed51d362f580430e76097416883590ebe1d8c3e1876f0e9a1fbc71b88cd0b5616643e3829f842e0aec14f47c78b5617da3dfc6410d411ede12e87a18d8237ec3f24441888235023b6c57108870e3c1c58816888315bc69b44278bc2158431c86ad007a010c43a8443106609741688359084e1d643f387a90fae15d436385230882116c448476b86b21bde37b87588ba71f8c37a83b68ae31ab471c86c0888721d4419825d05a20d642f48e0a803715cc00d443f8d3a130a00dc01b0c3a22042d588db00861cec4698351105e363c0fe8851105e17a42ea85d70b3e00f4020804305160a3c2f8836b08ae223475785e30c761584359825d05a20d643ac875f0fce1f0c3d487bf0aea174c221843f1591006e2b9801a85d30b44179401b80360ba4021873b11a622042cf882f0ac20d4475e81fd10a218ec01e80410d5621c4359825d05a20db41ac87590fce1ea42bb85e3111a15c414582910bba068422d45718086220401e80410be2115c22e85dd03420a3a174c1fd05d10ed63f78e3685d3010c39d88d310a20d444178ebd110216ac46d85e90036158401f803d00821aac43886b304ba0b441b683590ebe1f0c3df82e905160a442ee81a108b622342f185d3085222b4320848d09890ba61a8882f1d7a21c4359825d10a20db416883590ebe1f0c3df87590fce1d9c021873b11a618ec44085ab11b617a40388063003208b42cf8561007a0aec2f883b5067a190462c857105d11aae01e80410d551a4e16b8377061d006e00d8573807a0104268c2c504c60a2a150c85103fb190c75c401b8036010465b401b83fa010c39d88d30d2615cc2b886410542))) (q (q (ReplayFast.packedGroup 6 0x3d6a7d9c29b04313ec617781fe9f5f1a74345831f0b311c5e3b887169f4f3e9c3774fad81e6043a7d5c2e304e20d9a7d4c20b0b011d2600080a28437162c10d83ed0ee21d227d3c7250e06049c10c81b7052603327d2c5dd08b11d3e0ad80df15e50b0637d874f05813e8e1e887750e193e8603d850a9f3f19ac7cec3a90dbd3e6e03a850a9f331c4438380a09d9b14dc7664f978c22187c2604c9789a6325a7cac44f09813e4e0ae850a9f2305247b74f8f9a52066c6294f8d9b9e3e2e3b383b89f1306741454f87880a1bf2707c6710276383c2754f858cde08ac2cc46498bba0a2219cc6490da10cc619c862106613e0e0a480f3099e04aa257c6790689127e24f84af0c5d3e06081862e9eff19bc2cc4f7d81e604327bdc269006107d60fa82149ef3043c00380a09eef3d9c0ff4f7586420c5c3174f73864e18ba7b8cf11021908060f882009edf03d40864f6d8f861c9c7b5c71b02193da600380a28e731c0c39c4f678e7e1c827adc0831eb53d9638387109ec7043c78a81289ec30b6c0184f5f810602ea7a6cf4d0e253d6e05c8f5b0e213d7607b816902521ca439a4f5b8e0e028a7acc08501423d5e0b487310e091b666c28dcf0db13d56315861d066d182e302860b1e83387479bcda306b13c8621a85209b97335c79884e3026e372a78ec24d0429398e0758dda9c8f1c4c394812895e7010c7314591806e00ec579409588f23c742fc86991e4211e42158467012a0c747238f3685f31e6c33e409588f210ac2358f410bbe119c78e85f904ae1a642c882f9012a397a799c54313093cae3278e3f0985025604a82ad01ba033422983a90dd609fc6c044578a8e153453e42fb8b86387217cc2ad012a115c22c8539094612d4375862f1e660bec17c82909e3b11e42158f410bde3c742ef827908ae11e4215846b01c2119c18e8f531e562b5a78ecf1d1e431ad435b86ea9e3b11e4215846b01c2119c02a8f1d1e412e1e2ad8b869ea70c7418c85989ea303dc093430182ae0c041a94f4f810e02e27a6c729024d3d2e13182b29e9308cc10f4f478cde16727a0c42b08f2159c2b28f410d323d1612b85c10832119a7a0c61d0ace15ac23c842b1e3a17e47a088cd009e031c0ef84671e623cda7a1c5eb04ba1e827a0c42b1e7e11ac30e8567085603841558f2b019a2b5c04584569e7f10ac2334f3d968a3cee58e858b166d3a6607082ab1d32025a79cc73f0df53cde56b8e5e9e6b13345834e478636391a799c353075201d40664f3199ae139a3e0c6591c6e1ed43e04f2f8c4218b42734f2d820e00c256bc41315ad3cae129805508563c741f8808102a2391a794c6591c6e38bc3cd87ea9e4f07c40ff4f2595ee0bc45ae4f238c722732790c8ad0826397a45cca711172299278fc53b09813c76021803d08ad3c6e35d82dd1b7d3c66114859c9e2f043c78ac71b0e4d3c4e31886c29e231c2c38f4f0f85a20db41ad4f0d8f1a13da785c2dd07363ba2784c22b06753c1e3c280a29e0b17943624f0381fe04f2774c26d1dd238b2780c2dd1dfd37ee1a58dfa9dff099c1bc83609dfb0b743174efb8c9e18ba77cc66d07f2165a77bc3710d6537ee16a8dfa8ed719ac3b54ef58caa2e42779c26305193bc613185de9ddf0e7c33586de9ddb084c1874ee586ee3b92775c1251bd53ba60ca83689c5719347154ee784261602772c2d706c53b8e327812509853b8613983649b5b192c6d64edf8c721b0a380c7010fad3b763188dd29db717741464ed980f207ba76bc64f024a130276ac4c1097e192c1f04ed387ee00c2768c2d7061536a61bc8da89d9f084c2c34d7d82f635f2766c42f1d613b2e3cd875c9d9313140ae841d0a153b1e13383609d870b5c3174ebf87123aaa75ec5e10c6e1afa29fc53f0da1363e1338d8e9d7709c475cc2731c7d3ade1fc84669d67199c36e4eb181661162708ce110d8135ee298848d1c1635ec1ef84250a1605642624e69824a0b6473484c49d571b04749ce6f06b53a260cc84be9cff122c25e4e71891618ba735c3d10eea018272fc53b08a915fe2dc857e9cb7024c0664e578c82141c3514e398de21f32718c15f0a1538be31985a10cf938b6136836099df33bc6758679199138ae10983089c4f10d424685350a31382e246853107be12f26fdc643061537d63258dc09ba714ac6d9c5e50d7d1b2e323853f0d95365e3258d7b87be37025e0c5e50a5638ea5b6c4f10cf52d8632f86dc95af0f141fd48d58b4219ea462c0351d651f9e3568eaa8a3f1ae428f47db8d5a374a3eac6ad1b65025e02780968fa715945e047d1803a2b5a3e7c0531c4d1f2e35c8d7a8f931ab46cb457f8aca15fa2c7c5630b1d1f1635c88c48ed71adc71746b38d661daa3e1c04916c11f062b18b6c854f014c15347bb84a623523d6c6b71c610d76359835c8aeb15842ba458d8ac61632100c0390401080e01c820283ff00e40ff43d180760f42052c0350149028601a80a0814700d405140a7806a029a095c049025504a60248128825b012409641278092049a087c037021d02de02380b68177011c05d40b9808e02e205fc047017d02f602380bc8437012c10d421d8096087210cc04b0431044e01b811287a700ec1e9421f8096087a088c0370221043601b810c87d301341f443eb809a0faa1f3c04d07cd0fb602683ec8f571f6c3d547018fce) (ReplayFast.packedGroup 6 0x3d6a802c141200941460688f5aa09f03442238f5a9e070734781504d8106034405c504b82ba03b4824c1b703dd411e2d985f6a08b0c94196862ea00b043438c87252009109e3738426a0870f0426983e6a08303ec0ef813ca07f0c74189862ea07b09446f0503b891a146a408c811101e02027d1c25706a53e1e210850a9dcf01347c3400f8e0e3b9a003c00f000e112c7d180a2a073112c051503780ea01e47e443c7878e0f827b4cf69021d40d602683c11cd5024612b85c0811f023c04885dea06715f41f05031853602da817c1b91e9d1bfe01b86fe83bb077472d502d888e028a815c03d01ca0202783c40701aa111c0418f0708e940a623085de8e830ffc1e083e707a21d043bc502786da0e1c35950258c621b0219cc37f0671408e23285de854b0a942ef5021899e04a280fc0f505de043a2bdc57b06211cfe0f8873f03fd1bee02584050b161bec3a3821ca03b03d4753c149021a3a9c27a4ed982ba3b647c94203846207c4101501b84ae093c2c05019891613fc32084c2a02f050407981bd1ed937560778dd4a02b021c05b501399c20a9c19a50118126387a806c5d72019403e1a58c3c96a301440298f5495db2bac5a88b7505e22bb2806c28f1e3a0a326e1c6151b85402e0c9819f161d40261768147021d401e0a0900581e6049a801c61d0c560cec5e79001826a02727bcc61d0c56075c0e9833a9d6b3de45d6840717792d365a68eb516b93ffe00681fe9e4f0bc47934ffd81ba022c0664faf810a028278ec5650ad63c7229cc53907c12bae7d78aef05d62baa7d7c2ed05de2d4a5a6c23d046e2d327bcc40f08162e927b9c1f11d293b9e38d8f789cfb0c0c61e4e5d8e5604a272bc07700ea0d4a672c07d00fe0d4a621c1290f1a13d261fc5650ace095c2e0807d06a530f62b2856b0ead30ee6e78750986315bc5984c2b82a2187431484e6978b2f1433c8b7c981310942e04b7f818211aa4ddc34113752dee2b2856b04a208525aac2cd0bf51b2e3658ce48fa701b403b80e901de1f4a572c0e90bf50b0614b82c0889f113c468c41b07c11dd616582570bed137e01f84de87a72d7457b82ef16f50186030877507a50ed61ca83b50d65213e0e98334908f057c0408253049e0a2a416c61d0c2a108c5bf4757849e08522cacb2516360bbc5734585858a17da26fc0fd011a387a257c6e50db90cbe0bc817500610c9e3268ee685fb15342a189fa80b727e42a38a0480b3106472e405780923044026804b187a30b402c85930b2a016c02b869f1f5e1a8202bcae315ca012c616804d187a01642ca805b0b26015c17e8c3f064e127c6e042fd809630b418f8c3100b20ca461c8e7d1059015e02b804b185a0c7c6188ae315ca013461e80590b2a016c2c98c43062230ac17e8c3f095e19e442782ef1812129c7b942fd809630b402b831118562b8c572804d187a01642ca805b0b26310c193862f093e128417e405b809a30f40258c2d00b2164c621859500ae2b9457186190c960c7c1888c311856016c61f849f09660bf661d90011811016602b804b185a013461e805115ca2b8c1978327063e30c402c84db09be2d5461f864b06220bf4615805b18850166618804b185a013461e8ad718761614320864b062230ac17e8c4300b615bc61f88470966016217ec24b05f916160268c3d15ae30c40258c2d15ca343c20b84191cae30fc25784e19b820c42257cc43187630ac2c288d085fb10642e0405b8c96190446886791876213c25d805985de302202bc04b185a013461e8ae515c6193c02b832709bd015e327804b185a013461e8ae515c6016c02b815102a63ff46188c3f0b2619e4621405780b6015c02c864f009630b40268c3d00a22b941978327063e343c6188593188619e42858c3e80b7015c02c864f009630b40268c3d00a22b94194832f064e30e4687822b1cfa138202bc0590c9e0b9c0258c2d009a30f4001805715ca2b8c33982fd1812043c39187891ffe013461e805700b6132426d84f7187d0bf63278fff0c9e137c17e8b5480b304940268c3d0832310c20b8c3f05ce012c616800300ae0164604810f0e421d5c18f84af186139761258e5c91a319e42b788d0a0030bbc2b788469fff01441978327063e1a842c98d0e91cf10d4235482d809630b40268c3d0b2608ac621867909c3239c1c7882c89bf137c270862e9ffb01f41fd83c9065e3dca1b0c2e304e20d827fdc3d70b0d3fe634486910c5d3fde07284589feb037c72d4ff380a2013c0f444318c5a10c27f8c5dd04e209cc3e54fef873e35da7f6c4c308a613027f5c7150e6d3bee2458efa9fd3199419a4fe7829e04f27f2cdfd0a293f8e35f8e390cf53f862c6867b07c613bc27144318a4210ec2184fdf87f219b42714fdd8cca3bf27edc5331b013bf635d8efc9ec309941348f609b57192c6d54fd98dca1b327ebc13b09c91ec670e85cd06b10ba61a082e88f0715d422687830f613f560b28f0e910f221c1db4fd38d6e19ac7e8c2d50c5d3f3e1ef873a9f9b19bc3174eb98c5a3eac75c83669f97084c1444fc98916142a3d5c7ab0f993f1e0ae8fc581da07ba2dcc2db02320c2a22ac45508b6370407485bb0b7202027bdc291051a08247bd4fc3891a14d476b4fc1824a0c1a7dfc61f0d493ef60928dfa9f7718e41b886c09f73162c6ba4fb78b7e006c0404fb58372)) (q (ReplayFast.packedGroup 6 0x24ca8a9c395226941ee217907aa17b14dc85e46b386e21aca8a8c2d10e023eea8a7c1af036a02340c0514d872641fa8a5c2dd229305ec6d451478ce2124c6e450e785be439a6cfc1711b3d4516334862ea28714640ca8520a28305ec6d7513f808200fc18750c7829a431a89ec38f226937361d28dcca277032c15b51398aa62962859c3a5216544c689889af06e6285a357c4790bf1172e35785caa26f032c46651358bd63872899c553127d43be122822c8c1f1bc436145cf8eba173a2e5c5cb0c1e2e4473a85cf8fd61ec22e5c5cf0b95428e8778a19071e25ba359d0a30d6544c61b7836d13b944be0b58106a25b106427250ef87160e1c4cf449789ce13943128629092e125402a90eea25706845ca4de38d6e378a724ce49077144a661a81c719153f561c48fd4a24f169c2fc512582e235fa891c38906b943be87785de9ddb11e47764ec188f23b02890c2c504c6393288fc47908563ac278bc0f302823c5a88ec2671d01446e16a811f06920c2a88cc38706da0d0488bcf8d204d0e8e1d18ee4a22b19a42714e178746385a889c389070e23fa888c2d51c55443e09c8497020d44362d38f849deb158c77a510b8c3a0b741ce8e2102fe2f3c0be8e1ea2130c9c2f7864ca20f01dc2e04ee582de3b92882c5d50c5d1d9e16c8766a20726541158a8e9c570df471546438cca190c1a586a4a20300f401f81ac9f7f185c7df50ff83f60a2a87ec6610b2d43ee30c86210d49167602980550b391e160bd90b488e71e1423950f983e608b287bc39f1b1d43d61d88cd89e2f3c5c09350f381ea043a878c6550cf9437e2b190de80271d1c00950c585be4312877c26f04d600c2876c4351ca543ae21d84390a3e00c410483089e130e9478450e9870e09741ae501b892618ba326c37d0c9a3b3c193821318fe38ac80d841f052202bc6f650e785c200c2872c67d0caa29d22e8c5150ba20d72174c36d05d1438e337822b066d438612482b6a1bf19745c850b985b242e286ecc27038e320285cc2652171436e2ee828ea1b3010401e8290a1af0e9c6bb4eed88561162016c02d03010416082818098ff19347764c7b84120a3a610cc21038e31ea63bcc1f038e31da612cc25038e31fa7f8cc75038e3072603cc45038e301a5ebcbd1038e2f5a6c7c3751b1d10c67f8843106cd435633184e69c5b0e6c71650d385ba384c65c90d1849208b2784c66f1e11433e028804f03cd36d66da822c84db09b41d08368853f17e414f8598a19b054409e50cb845619bc7c283330b3e0cf433e50c9818211b2863c0fb02794316135822703f1430e3b687d71b9e361431b85e11d560d7430485cd1c3938962f086370aed1d9e31682db1c4a148217dc6530c621da43b386f11b0a0bec36050c189320cbc28d851d093642fe21d80308933126421c8518a17b10bc85dc0b308b542e610481f8a16f05bc85ac2d71b511eb63d686110d9942ce13182c505620c441444ffb8fae17347fd50b1886a37a2857c2dd06cd38467088e1ca0ff3eec7378ef69f6f16f47db44558c7e115239fc23b0e7d13de0a484f6a06b0ffc81a46fb846e1bea687c0551a1d221e1b688869c0f0df47034fcd837241fa7dacd311f99016e17e805a8c1703447da45cb8b96182a6bdc64b1af50f4620883d0a133051c84c50978836425a747c0511d1d41f61c1907ca03f051c80f50ad81aa3d3a810c14520413c9e1188f268e9f095c3a74fb184763ec2717c6551c5d12ee12884baa15705747c34f2b823a3caa820c14d208140ce20f90329e3319bc78c4f5f81a23d7a705c64b1c15163e32c858e8f8705043e142a7848e0a9a02bc04700ad42a61d48d76a14f199c3704ecf8c9a3b3a847c0cb05713a061cf8da48a3f0b6c84742e98c6a0ba21ebc0b30aca10bc28f845b0bbe05d40bc83d71d01221e1c38887204d42961628ef2a14739d43f186c2a11b197c84650a183da07ac0404ffb9b9e0d62703c64d0426381c7fd826904ca00c416d8119061d3a0e2e185c91e8115f61298e828977107c2be44a7894e12ec317509f8092051437e47738c7e16021e8c14b0cf213ea002c03b0ee61bf400283d0a13b038472d509b8bba11ba84cc2ef0225425e02180e908a2020484ac02307c1424e38e8f6e9bab09546ea409b813602642ef50918c961602847c2d9006111362f284290a521132747c14f1d1d423637386dc9d871aec761508b86e60d043b68e391c5d42266d48de9210f05dc0b98e1ea10b10ac4669083854a42060708096a0ff40bc07b8f4c9f3701e47cd44d7837a135a2d4c5a91f0941f677f86190da115e63ef87af0af138b616e8e2ca0f7124c28c50438c320cd2802c7310e313e0607990049efb101c8214f7782823df23bcc77907cd3dae7bb810e8ef33dac3bc421b819a0a4c10d4105820a3e0283cc44920ef020c06880a2a0eb0b84083427d84fa177a2aac5590a1e1552839c1f1043141c62108080a0df105c0404ea3810a0364751902c8907120c1f0506d88f20f82795c025003e005c0158f2aa0d705748154fcd805608b41708fcc89ef13dc7b5878e8afb15f42e0506982be3e8a833c3c107cd41966e082148af7193c2bd506381e605042648f6ca0c31c74086502d81b240b282fc0850145417633486e0a0b7095c04050598a6a147282bc15d20ab037c0f7505382ba07ba7adc0d10896) (ReplayFast.packedGroup 6 0x5e42f083d7153105e646088c3018a2a0429085370dee36ec0bc81751c3e371455285c3224a253c8a4853f14291bde062848d150114fe29f8de313b645344cd4521818a2a042469149142a371455286f713b60dc431c82d1148e17940628a81086a14844f981631d7e253a37bc7671182230c0628a8102ea05e470f864f1b8a2a9437b85c28ecf371455285c30cd6230446180c515021d9c327848d0d7244142904cf9886e031c23740c5818a43b25bfc4911c7e10b4553c0ad08b52a7e2b085e11c521db2062c0c5129e42a42e140c5a29228541c481650b860314523836f0a7e276c16886391d5617844b98a98818b452450a836f0a52179421480c50f32452450a90a9129e059428a8cf90c0218341c28eaa8a7f0df40db8a9f150214fc890899a953f42f4766841b0a6e0df405981251f8606d47c985011f8914fe327837d0a7e2a9446088c31c0e2a648a48a1504ba05941b791c3224529a62b385650b811bde2468fd28b87230c46086f70bca17845238a990b86381c4ed45c3a292285437b85c90b862a9c1b7838b0c0e178454c86bd05a218e42e583590ca219643af8a9f1bf244342d391b913351bde8a48a1506de2a9c8a48a1507162a9c79b85e7153e17ac4cd9149142a1bdc460910d1f0a392c54c8a690c6e196c2e5854d0aa60b3c5bf4f37954e452450a87a104ba266c79b87d7154e36148e48e1c9e6f452450a825d13363eec8ea47a18f4247343018f36a39b38742ff87a0a39338dc32d91c9153d031606290ec8f630b443d840c58ec21f848a48a1506de474c3b68a9923ae266c7e589db05a20d641c2838907160ac46f9894f154e03148e651d7a29228541b787e10eda2a643b088c31182409c1c3917913b6180c70386c10bca291a8e9d149142a09744cd836f0fc2474c8eac9db1f961db454c51d3a29228542e487e11f7547462f18637239f14a43634b7f929e2dfc54051cd9182230c11382630c96159433586b71c7e18bc17087a4a2d70b4477b83710c7245aa8e5c2e304e20da267cc6e10cd233e28e4ce4b14d1452670d894f05ba0de488e8aa72292154454051c7a16a05dc0b98e1f06ea363c16b864f0d76468c092830f041238fc81f50ed9b8a2a9280dc6b920351bde30686010b9a170c37b83588c0f1834303860106de3fee1c58dd59d0645cc7fd86c096ff19bc2ce822b074a032c8768f09056e04c46ea447b88f62dfa8c8c42b232147160258f72a38739bc3b64b6d8cae2db22c6c5e90b193f8632a8fe0a1c7438c1d551c184b638828dfc36b0ed946f61b7838b0ae146ee1b7838b1c2146e62cc91a91c1b085c70643998bd60e628dbc22b056146d61fa8466a36319b41fc8eb71e3204e471e4cf98a8a153c5344441888233e28b0c73d0ea9430e1c590c29da708a42358467018e3b4a7a1c36f1e85416e1b790e91cde4092823c3f509d9383615d8e0c8fcb1f9438c4f1185620b1411185f70bf6108c2e042fb85f60ee273cc33d066d331e31f865f198d284e2338a09882e0fea48ec6630d4921ae4358e27141121ae509886b0a8a247272fc4bd0336130a663c5b3208e331c2bf85f51cf21a82082c09b0209373629d911e94473c447bb4a218846416a50fc3410c6a19f24fec6650d4921ae509886b13fa15046de8a0893e705c4790497388560f7c23c8e5e90d721a443590a90ce204ec511809912e6284c6e689f30916139c27f8a1f0ca644f43f486f11dba28826e6d0a90a7636c45048a230a86284a510cdc51441079e6e286ea813304ec33880cb074a37340f391612362089c11191b31e623f5c273809907e218b415a87bb066946ce0ae8081082e108423651b1874a383c275908f07ea09bc8735161819603b40759160a35f0fc423651ad891613fc2734f7384623dca05bc083016d46ae20e8043009e03842be410b829203d408551a98dd617da8d3c42b21754696327830ea3470ddc0928ed18c9e3b428cbc4790be93d862cf8ea99c4a3aa475e4c7f821213121ecc37d024a3b3c8cb8c7f07b23d828d0c0f30dfd3f2e13182c506fa3f2a8cfc4290f3d131e1c084c6a33b0c9c538519b9c721db272cc6b91cb11b7e33486dea217175c88547ad8dca1eb23a7c04f0e9d46666f08081009e11b27d3c04b1f4d39a630c8e68843708dc10d519786fa04947678213051e31fc1ec80ab0a3d46561c18d80a327169c6cb4e2f81660b14131828b08ba12ec2fc47ab8f5638ba333c6670b2d464623c8466a31f094418345c58b8a3eea8c6c5a70b05462e065846ea307021c8c14f6381e63d8a8bcc25d06b13a4e1b78e930d8519b63369178a313032c13182c505651afe75486bea30f0b142fc518586da0bca1e2c3c507c1460e0dc8f5ca30314d481d4c43828a310a091c64f097a13041ed8122a2d745ac3ae517f883a13128bec16303c1048e0918080a2f718cc2f185769b3f14d46cf42b184c60b14158517987f213b213ac2750bbd45de77c891ca2eb099c14651739d0638428b8c4350a3145be12e83591cde1b1a8b6d07f121145ae3a982f2a20f01e4883516984a637b2380c5610e023af28b3c3f507994596337859687330e6470e516385a2194c7a0c3950bd609747a051619ca6177415a515f8b4e17da8aecdb1031236ba8adc62d21ce10e429050bf893242fc28c51599b0a373c3d8515782f210ec29051558a9a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d448c588e90dd617d457c8bc501de053483848e98ace083c2ea862b050223a41b791d891d31bac5c948d98402120c315861511b23c741408d8291b323642b38aaf040218ac2b2861511d20c245a983731d1923a610084830ace083c46f82010ace083c5a890d291b308045a888d90ace083c86948d983f62abc10084830b42159c8c5820f16a228941b788d911bf2d4430e862b058a0b2c1428d3103be0cca46cc1fb0ace083c2eb862b0aca18541848b751d1a2bac07d9011051d083e46f85a111c902a670f85691ef602a410744838b3e46a2100c59f040217dc375859f040217dc34d834b201e2abc46c85f90c5218545b587d71b9e2d7c24188e9007e130a241c04309052dae2eb91be91d308041a5900f0fae373c4748b5f8bae215c66a8835204e386443b48e991d2167c10085f70d3617e445680e901c618a430a84c3097a063c08d809c9557148c1978ea491d3167c100847d0bf123662cf82010bee17e4557856511ae2364474834b0d362aac241c5650ad2106c24188ac955715944f1863906e60cf431485d70c56185426184bd0212148c0c786c30fba1f8c3a986f505ea0b4450e8369070a0ee2474c59f235208061008aaf23922aac2b388e90b3e17d4077825316be2dac5c94b5f81de094c31485650ad21854140830116be15bc5d7804308360f842be8f9496d7167c2fa86290c5615942b3861506d60dcc7468349227e0204210841b1dc52aae2cf91c90bea094c2b285670ad62aac6158bb50b162dac2c2822c9857159446c88d701de094c30e862b0c46159c30a84151d2215f46158d0ea39308043754e878aca236446b85d50c560dbc8448a1c91d323842d088e884030aec19e8aaf0c5218541a585d30402010c01f801b0f731a6c26145d38c3a18ac2b2885711b22f3c1b983850b4b174c3b642018696403c2cf867304a60aec19e85651d0e01e41fe82c51a622d348e489e31342169444387b9143a37748858ddb1636080458e51c9955e0d2c19e85d50c56178431b9089077b0aec8e489b306e60ef28e4c2bb06de0ef61de86c09d0f0b344564aeda04e267a416c5f5105a03bc4564aaf8b3e18742b285670c2a2abc47688eb1566168455a8aed0bea17dc44686a1105a03bc743518b8c3a18ac2b3856b066a0a9c7aa4aed8b3e159455785671566168455a8aed13d623b4475901386fa380a618cc311635380e321834b0c2a187431585670ad60c2c18481591c06093414182c520260b3411680fb01020ccc28190412316431a701c62b0c2a0c2c87691c90b722e060cb818301392bb62b28aaf0ace2acc2d08ab50b3e175c1738e0315da0cf461e834f051223ac15d91e31cf6442c8ef8a2695db185430e86a517020b9c78e8aed23d2478e8f18a2706da2ca28f4c2e71e37065c8064b8191d623b430e85d70c5617e421090ed02ba4724076808103de3c6c88589a7144e0e1c1b68b8119c2478685e83369c07159455782e70ace2acc2d08ab50c2a167c30e862b0ad6380c35291e123d23c7410a83110bf201dc03d8337217a47ac29a8aa9152a13fc2a08a7aa3d72aa447588ed065e2d0454a852508f2295a8f4caa923c223ac47691e303be02cc0d4819d1682295c19791238a4a2a520efc61d0bae18ac14591e7058a0b2c19b83ab224604d40ef809ca3c30b9c30e862b0aca0ccc18891e123cf175c14582c5059634c28f0c2e70aca18ac30e83330622068c0ce85949c07159455785671566168455a86150c521a6c8f18e0323c147960d484c0a3c723ac47690d2a3c30b9c61e833d0bae289c14582bb23bf0b1444389a6a3bb148c293832f15153a968ee85271d494776542852b14812a9e2ea8aa6a3b72a8c2938a8e865f15ac2b4832e8d7f1afc2ba51d9a11221aa8ebc41308cd475606e8080a3a7092c69851cd8c3a18a431586230c2a07540e88cfca37f46fc144432f865e361a8e4c15d01be213e30e862b03de075c42751c38a822a2a8dcc18d0236068c04e518b83b602728a4c28916fb068c1454af98c56185418685650ace2f345af8b7d15f20bbc7465125a1120eaa891c61d0c56159c2b5822d066614841d550138c3a175c31585670ad6404a882c61d0c560aac1548332a1fb18ac30a837d0616175c146819721db2ca459283b31641434e2ea862b211142f60ea81eea027404c7aa506f8c52185481ec41d098140460558e1e9e6f03fc8084f1b8bae088c1594ecd884629a2746c9e913c616844f2494f9972253a72ac4211d190be617c87dc8f6b122c3da4cb980de00fc0218cb9073a395412490b720320d4a4a7c39d0ce20b745e7816f04da253a75fc4ff0d3d39961b786c49b7f439c6df4e298b7a16fc0404de39bc6218a703c59f1b81378e6f18a9910ed378e6f1854710bd378e02a80511b77122c33884ec954b10d42374a9980ce01ac846850b0cd2122c4614a8180aa013c2158e6491ab195446a4a47882e10842334a159ca605e48c549db8b5643f24cdc0412079253e09d839d1c42472c13990d319ae19b2461c05100aa13b2460c67105be18ba3dac6411e351e8633287c48ecf112482846f780aa41ba2e1c5351b61163e24390de854714ec0da429d8546173414e41e5874a079229fc5eb0f4114de2948db28a430ccc0ed833687af38dc3da858e82f310541fd40c5818a2a0435c88c31182371455285210a6e) (ReplayFast.packedGroup 6 0x3c945c782850bf217dc84b87b8861f0464054834b13d623b40ef814d09be068c2eb862b171e0d9c180c36d144d04660ef80a9029a175c315830f02320d2c0c58301077a174c21f8285171e0d9c42bc37306de26ca2e9c06b007a120455581a517910ef61a681570c52159430a81a5077a17e42fb90970d3612f21dec34b007a0cf415d80e70ba622b2180c0a9029a077c1878119069a055c01e86290aca15a430a85bd0d3a069425e909707c210fc0738a811c5104662b285670602095c61f85c100d60462180caf702ae175c315830106a62e3c1b7811910ee062c1b34119807a02ac08c8e1e861f077c05483bd10ae293c1878acb15622bde12991a8959718a430a841d23c92ac605483bd10ae293c187836b03be00f419e861d0c5218ac2b285690c2a0f847f691a902be0aec073857d1d2216941c28bce949f15942b3825716b9215e1de81df015218a42b285690c2a0d341a79097087e0a14187841f0d3a120e7f683e0887f17e434c85fa877b0ef418781df0c5218540d484c4861f077c01e80a9029a18ac30a8b8f06e60dbc21f834b061e0a0c8d4443f8baa18ac4d9885721110f4e314861509850ef605482570c5215942b3861507a602a43148615087d077e054856703be0ef4558834715960c0c24184bb15ed120e52780a903be0ef45588acb05fe07ec19e814d0ace2e3c1b78e8710d6120c5124af78c5215942b3861507a70f4c2e04a4f8152077c1de8ab115960bfc852830305ce05342b38a27134e0e1c57b84bb149d2bde57b8b9d06360eac58581b71e2d293e0ef80a9077a2ac456582ff0bae0a341a488ed149e0c0c314861507a52d7620f85c096ab18a47714acb83be0ef455885d706fa0a3a558c0a9029a18742eb862b187a30fc147828b23ce094c73382c50602054457b833b16160eac3d5c1b71f010ef605481df201e0d2c3d5833d0bae0a2c15d82c515620ef451389a7110e27aa558c0a90baa0cbc2f888a4877b077c054834b0bae403c0a6828f05160aec8f3833d1596174c5ae8b4d105a1a6c2f98bc3077a05245a2819915ed0ef60a68bc3177a103406c8b69009600d4054833d238a231431c85e5077920b600d882c92af3a9455447ab859a2aba241c7ab1c490f4e21284c2865f0d3c34c8fb6856703b42fd41df86f2077c054815b0bae382473d828c83bf18ac2eb8367015205345a2828f0aca159c020900f210e01ac048412f85fe0a32054c1df056602a48768b510c5618544ab830d156200f40d4832f168204bc4f589d5016614a44df412f829a02a40ef82b321da2d245a88957156200f42b5856907a6120c05780ab006204bc71486ea95d719548454ab181520acc557c5d70515255e87688d38bae2df23e9c24b0459120e31485d70c5615ac2b4828b034602ac0c88f2c8567077c0a68b450bde2d22107c42514d1077e2b3856b041e255c107918b01522d4430e85d50bae18ac19981d503be0acc1d5880b21110ace162820e83bf462c0ea8b51033a061c6c883ab0ae6077a107c0a90bae083c14442a785660eaa107c0a915d5080603b807b03dd02a605482011e3a2dec8d4420180822d4430e85d50c5643f48c5824d058a34c419982a702764492054c61d0c2a08043528b7b01520df430a911a8153187430a82010d461a942f785bd16f601045a8862b06fa0c2c08c80a8840308040208b51041e17e478e82811c05083e0208b510c3a18542de85bf0d2e2d542fd808111a6462a100c20f16be0802107c61d0c2a1a942f686a2840305345a285ed1691053630e85d50c52159c30a859f155e08040a686a50d4213bc107848308e217cc55887d315462d7c5928b2107661db43f086f30abe148c28c91da96bf01042108b510c3a18ac076815d010209145a9d1e106651f4e30a859f0c3a1a940208b512026108430e862b0aca15ac10a83110fa601ec199833711be42f479d4af986fa0c2a558c61d0b3e080430a814d09061a842f985d722922ac430e859f040218540a686a1090617cc2eb828915d7175c7c44ab18c3a18542cf8201029a083c3528ab1095230c2558c61d0b3e080430a814d0d4a120c21086a10be6175c2b28569051623a4556c45107c123a631486150989120e107814d0c3a18542cf82010d4a2d442ea85650ad217e48c581530906293c474804307c212a422c80e705960202527c041049a3a2a474c59f0bf2159c2b588e912af091c162822c91d3462c30e862b0666148461848df8ace15a426d83fa8a4303ac85e44838c3a167c1008615029a141c35242a78ace15ac153918b16a2187431586151e3a0a04141830b01f6431c82085210139083e0a6861d0c2a167c10086a50a0e08042b2814d0c3a18542cf86a5041e17e48c581530596120a107caaf04022d442b2814d0c3a18542cf8a9d11be235c35284ef08e2083c8858a1d06de157c3d186f10d8a179423c8a4e91bf159446b91dc841f0534100820e91b3179429586c4841f18742cf86150d4a1a842b28a9d0be6255c28485d50c5211fc0f790ed0a8a450c545414d8b3e46a40a68aaf1d0e083c2b2814d0402235c5568b510baa18ac46c867916ea0a0484488de91b315942b38b7917120d0414088df06ea3a32107c565029a167c100918b02a60b2c1078483859a3a42107c4210dd617d20a6c4830596159c46c8ab10b3e08041078483155e)) (q (ReplayFast.packedGroup 6 0x3ac456dc6290aca15a430a903d07c12b162ea85650ad211641f0806b20de1ee608d87b89563178431b8570955b15942b4841b15591afe31b85e10d7d231646284cb099a2c12462cbb309a62c223aac14f1e051d0e31485650ad2185420f8482875f17542354345882e237a160c05100aa13a2154c0f702510a1e45488bf0a4e237210cc6290c2a12f20eec1591f0d05e62ea90ba8007000c578812502f240340cc8b3082f3000c578819716610466092900c81fb013c07e409f8ace15a40bc400d8e0e3eba001c003013e2ddc084823f04762dc45558b56800704645d2809f16ee051c0018b0301e607745628219021e003406d918b16e1086604f8b7705de0bb45ab8287170507760018b0301e604645d2809f16ee051c2b280d9001a043c17382ef16ae0c447aa400d81e601245d2809f16ee051c01b85670ad21c6438f87251bee0ff42008ba307f61324095400382322e9404f8b77028e00dc0ee82190e3e0aa40018adb008e1be46ee800d16ae0bbc7ff810e801b04645d282a9006e077404f8b77028e000c56d80470df21c1c10c871f00a20424315856b0ad21854020800d05ce0c2c08780f101ea00c4589808d158a1d5483b400d813e04245558b71008e2ddc0a380370aca0c441608b64800704645d282a904321c7c0ee8051013e2ddc0a380370aca0d145b8800316ae010479b8b1301ea043c17382ed06222dec5c18b65175a0a1c4768ac50e0e20b2001c2190e3e04645d282a903ba027c5bb8147006e0bbc0878003001a3a521a2c09f16ee04245558b57203e2c4c0ec910521390aa604f8b77028e033c06d80d501b22dc456d8ac516620d1404581d316ca0aa4066421982322e9439e821901b603541d78b7115b62d94197c24705570aa4698421982322e940ee809f16ee051c01b8df7009a012c0238ba316ca2b6c10c807f083234c415485f8843300dc08c8ba503ba027c5bb81471bee01345d180030ace15a41fd88df09922ea42ad8ea683bb0ff4206840115622ea208cc09f021218ac30a8af91662027c5bb81470baa159c2b5856901da04641a28b65048e462c116814f03de04ec50a411982322c4c07a809f16ee051c0ee810f0e3e1c2c5b88219105a2b1210ccb71013e2ddc0ce83b31705077608c8b13013e2ddc0ee8147021200dc30e86290c56188c2b2861505de0bb45ab8b8300822aac5bd802106220a1c5b88bad16ca2b1406b804b1f5e1c2437e8ee7065e2e8c2318cfc8233046459841dd848608fc5d685f116e1027e598809f02330424314861515c9044615581dc813f027c10c870716260464562882d16e204442f887431759044610c8b1301ea1c6c088474384321c1c5898119158a20b43a18b70905b035c7d7474396620b9c2cf809f02b62c4c08c8ac504321c1c7338faf01a22b6c0278dc30be620b208ccb131662046446280f504321c6c08782e705e230f45ab411982b6027c074803d043237740a4814117522c0c2108de51d1e2d94127874316ad027e04f8b30817b1124053409f8432377405e8b65075e1c1c08486290c2a027c562819f0989027e04f8faf014e2c4c08c8189175526ce04180a08eab04640ca8baa8e8706747938b82875f2e9406d80d916e22b14598819d05062e0c7938b56817b0ebc5d282491a6202f406d80d516e20aa456d43af87fa1d0a05ec0bd063e2c0c0a082491a620c643aa80370bae37dc39589b3200e2c2c15a81b720aa2cc205ec2491a620a4c18c8b97063e2c0c5a9872b0e2a0ebc5b882a915b6071405e43af86322e5c2b2823916ae0c4417f83af17052d4e18c8b97063e2c0c0e490068433042431486150e4e086418f831916062e5c80381bb16622c4c572c18909892b2e12b869d1d991d0e2b28567174a103475a8ba90d3a02421f2c1d303dd08665b287430c3a0f9418d86e1175e2b2c5d6823715ca08640f88b57201e370c3754af781b21be2572cb970c3a1b841c780a895972ebc2ea85650ace1a642f68f4487cb2d9402587430e4e00dc30e862b0c46159c30a8b03028203cc803812b09922b945b8823316162bdc03c80cf1596343c37c8adb17460a5c1f28f4896170504079812b0992187431586230ace185403e815f1a1e2ea47c18ba29597187431586230ace185403c80cf01c6343c56586f895ef06dc0f78b3095cb06dc7318b309367094c18c8d31063e0aa45cb8b0315b6071480348ed809608dc37c4755809601245b2831f16050d16075833d042e0d144d98bad0cf22ea40ae861d0c562d4a1a2c75516ae07c411a88ed068a45840ff4755846a012c1418f1d158a0b9c1a28755175e00d42f785f3174a3ad406c8df695972e942008ba2865f0ff419784051563237c5d14aab8c561854140830b1e3923b61738f1d16ae0bbc47649b38bde2eba476c2eb15e206645c148c5833a2e0a43bc16d1c3d1ee601f8b808ba700fc8dc40fd807e15ac2b4809301fa00c22bccf610bf1137e34d86ea889f035c462443f8aca15a422743bd8bc218dc2bc8ebc865f102c2088ba8861f112c46241df83ae376a0a6c42504aa29a2054cdc30151046656284491749039e1a088868153039c37580a9029a2f32054c0e70152095c2b385650b8210945278b55187d039e08c88ed03be02a41878699065e039c572430f823202a41a589eb069e0d3480781df029a18a42b28615061e) (ReplayFast.packedGroup 6 0x3c607b8c42814f000c30584bb001e0294053841f0aca15a41f086290c2a3c7a053c41f01fa15a42b283e10ace12c4254815d0d2e3e4c567874f0b82132412581ef014e07540e88ad1202e2b4a053c61d0c560cca052c003083e15942b483e1001e010c2ea80df014a029c07884a902ba116436581ee81e3000c00780a515c1029e20f84b115bd02962f684ba801f12ec30580030c52185456a800f014a17bc07e80f1087e029c26040fd8d32293a078c0030976182c56a80a515ce2c940a38b39006e15942b4800f083e0f8421e8b2101b608fc0788a690d2e2cf43a1840d157603f458d8b7b05ce048c58e804b0df21c1c38d8f6882472c9459091d3055e0ec459640fd8bae43fa078cb2516722b9c0a385690aca107c1f0804f008617542b5824b04a22c7458d859501fa2cf42548459011600c4078810f0e7e1c8207ec04b1642036c5738037081a3dca052c5650ad2003c20f83e1009e010c2ea856b096212dc59e80a51672116420680dd011600c407880fb022e047457e8af316f60514117824b04aa2c6c58e8b21007207c406d8fa6814b17b4007c04f01fa106c0718123001e45a42588b45014a2c92007c00f163603f4091832f163a07c42b384631e7a2d1459b840501c62ab421f804f00861754314862b0c2a13048d58595061a276428c81ad10ee273c04985410435048e556812281fb2d140078b1b047a00e402780430bae2ce420780fd09622cf40d88b2101b60a1484f8afd01f6387c045828a850b036c2588b3d009e010c3c384b71682157408d84771c3e11240458aba836303f459c804f008615ac2b481b101b22aec045803101f6462c07e804f0ad215ac0218b390362036455d808b006203ec57e84b1167a12dc5a0855d065e038430e86290ace094c6f68413166e3cf427484cf14cd06c60078b1b065e2c740f880e101fa12c459e8b451672103c11e8039009e010c2b5856903622aec045803101e203ec57e81451f4d06c658e804b09622cf45a28b39081e2c6c11e8039036237dc3c98285164a12dc1e8855d16810a165a28b1b163a00e40d881f104a637b420986fb166d06c62588b3d02962c941298ded08263cf41ed84b1167a159c25b8b410892157452240fd968a2ce42078ae701fa2aec06c81b1050a051c0a48b2523562cf2142c00f16360cbc58e81f100962d1411e803900861be438d82851ede2c3a142c32f163a0384027856b0ad2024c79b803115fa03c47d341b181fa048e0078aae81fb2b9c07e814702922c9459e91ab0bf103f602785690ad6010c045803101e22b9c59c8b45001e2c6c11e80fd01b62c841978b1d03e23dac5738b1b05e20a1459440fd968a003c58d823d1672103c07e804f0ad215ac021808b006203c437f8ae6821718a430a84c081fb18a42b285690c2a01340248b3715fa104c46f8482801f2d14091800f01fa2aac2fc40fd82162d1409180fd0bf20a0c14081b082172d1400781230bf212dc555400f968a048c59c840f0aca15a41278c3d1cfa0b9c17f8ae7006e113c59e81490f22003c229828307c22c84209900b01b6090459b804d0215003e01b840f0bae2aec14680d9001e23b41558b1c8f231754572444f809e010c2ea85650ad21074254815f07c2475422c4123809e010c31485650ad2106c21f80e307c2113c1278c3d0102057c091444f964a090c2318b37080a01342b2856908360f8421e8aad157602942588ae71556051c2278b20814b15942b4841b07c210f45568abb087e2d043148615167a130407e8b0f010a029438487910aae0f4225dc60b09762d22565c2571bd90c161828b7a814f2ab420d85f115762c8406b85650ad20f8421e84b115962b9c5928147014e1c2438e811305ce2dec2ca4adb87c21d3e2ea80ed1fed1b2e2b58569009e022c58a44bb8006010c30e85d50c52175c2b386150e9e107425486cb09762b6c0768aad15c613fc3508ad70a320a1c4234ae395b603b40ae90ab03de2b8c30e862903a6118c2764adb883a12a42588adb008617545848458962b2be40184b098baa18a4315856b0ad22b8c027808b0062061408388df08cd2be6314862b03a6073c0834ad9809e18a431581ef15ea074c08344bb89762be2427cad708cd12ee2f88aad0bae159c42784bb0515213e565841d01da1b2c0ae8b511f6d1d3e0018ad915c2213c3a78ae2909f159420f86290c2a10fc260815501da18742b386a30b8201a442787b895c3107c56f4ad995b217d256fc5d50c5215942b4861507c23c7c29d8b0895b3000c20d85650ad241b2143c567009e014c56e8ae115be2b642c58286962714d46c34b09832e116257cc5650ad210741f084a915f12c160a08f6295eb21dc0f74ac783320462305c0b50006010c31485650ad21854589860b166e015420983e1087a2d5421f8aad157641440e38afd11be3c7c76b91b92019182e00185650ad22d5420d8aad07c210f45848ac720a206dc076860b160a053c0f7460ba0ee1c2438e860b1eee2c540c18af49613106c55680ed087e02d40218b09013b015430e86290c56188c30a809d0236130446f8cfc96130154584887782d621da5aac0b5075d2b160cb819b15892d4e0a091a0962702d45894b318a1e134c7ae4b1387c617542374b0b829e42f2584c6290c2a07bc0c18b0382ba130257cc5d51d612bc60768dda95cb))) (q (q (ReplayFast.packedGroup 6 0xb4c33e867b06861cfc712857503fe102479c403f802e005401f8850807b005c00a8851007a00fe2f0873e807b1aac00b80150ae6204c41b838710a20dbc8128db70fc500660fe801510aa005c00c801b8036213200cc017002a21442cf8019108a17840fe88550ae6204c2d088490cce42a41f187f7071a00fc3b6803d0fba1f5c33a86790f16373c7f7883720b645e430684d71df220fa01fc015002e21440fe885506d60dbc88e8836807b00542b98813071a0064422801710a239243b64015802e07f42b9806f00da01c4039803f002a20cc4758373007a167c00c8e910eda1f5c6e790270d5621d201ec1fd11ca00f446b86cb096e006201ec01703fa23ac1b983410c7215cc419876d0fba1f5c3cd8dcf0cfa409c32b8875113e00f44a782bb101e0e342d2403d807a01043a640198082010c2c140158082010c25d8583007e01c403783530706005429980190ae608b441588cf0bc215b4436838720fd15b6335839f10f914ce2b9882b06e61b2c467876d0fae373c8138fef10d912ee01f857300e201bc1a98383002a20ac1b9803d008212ec467876d0fae373c813886d04ce3bbc2f7828a802b0dcc0388073068200542b6876d0fc61bd429985c107720e14853453386820054037806d215207bc65a40158082010c00a858306820dcc8548573104e01bc03681ef10060e3465f83b90ed23684813839f10c900561a090a90ae601bc036803d002a010c06681ef198233245f18c1d0bda3c1c66144b780e201cc25d85c0887f0aec4434383807e005c47183410ae620bc355887106da0e1c88b437b85a2409c61d9184807f005c0fe803f003623aa01fc017007e006c02181fd007a3b04448403f802e07f42b9803f003620ca01fc017007e006e373801a807f010c01f901903fa227c0fe8373015218e4464852b0d861f5c6e78541204e22cc8588874802f005c6cd86e50705005e29e843f06f60e0c32f86e31f3a01bc03681ef002e005425b81810a7a440221fc6470a650e0e0fe8573106602a401e80410706436486d82bb1bd218f421f887511ca039c42a44438892347a150c2d11e8107f6349844303fa0a846e288e321b20aec405843f04ce21440738870854307f4221863d21b2006c40585ef0be60a841338870854318f422182a10d2609741ca85eb08860b441b690271e821d7c32886591bf20a7c46d463d8c7a1b320fec69308860dac1c186f911c61c840fe885105a23d0432d865911362fcc46d472188863aba37cc36b0d26110c01e80410ca61be4438826706ea0a2c428838f227a0aec1a08e848df3194c1b5869308863d04168837d10a11b3637486cc8d2715cc2218dc5105d182e1b8853e8b0f0dbc29fc3950e9d110e01f80410df2193c34986f900863b3c2c385e50ae61c84221881710ca17ac1c786371c22194c0fe886c8887161c2f2857308860df40218ecf0ae6202c305825b0a7e209a390c36b087d1be62c385e50df21d0c3c38f430e420dac405826706e620da390c7870e8617ac37c85870bca1b0470887d70ca61aac390886c8f0f18dc31c873e8e871be42c385e50ae6204c31c84bb104e0dcc3b685710fae20a46c28dcf0ace1d0c3d88817216220842a188248e8715cc01f80430ca6196c415901910391be61c58573071e1aac40b45878ae61bec2c3881b10760e3c25d88850bc218e42b9881b0bd641fc42c83730eda38443eb86530cb636143a186f910f11d3e12e853e8e8700f40218ec111151cfe25d88448e4336142b984431c6e17ac89e865b0e4209741b786d88e4321a45f9885c8df70df421f46f98df2196489e46f999721be45f988048df3152c5f988bc8da30e5477b46cb8082010c8c6460b807e010486c830705760cf42d2459580922d4a2c3c03d00863b02299c06f007e010c03984bf1f92131225dc0410086192c2c344b7891a00fc02186470a661312241c1bd181911de065909b211d116604180d11f3202da1e8c3d10ae60202229ce390d05113e338864f05aa406a1cbc39705a20dc48b9443f8c9e0b5489f43d1a1ae013c02a83d108de10d41e988b7074a20442a288ca87a7014c02785dd05710f4602a8053009e0144237843521360ae41d28dbb07a2154c2a8889287a31ff42a687fe878b104c1e242ff80fe0fcc11642ab82fa0b9413642879f623d9c80f4285837e405210dc391071225e210cc4a1096618ba0d8c003079e23a20d6cf1d024a2aaa097c003079e0862091d05309cd044600183cf07a5042e02e812681fb000c1e786290c2a046c26240e18482090c11e8b6f0bae2d3c0978c3c814f038408840a584ae2bca04ec04d00962d9a007c22f1a622d32001c003001e027405380a501fa06640cb86291dae403207ec10b014b037c0ae81ef009e010c25885d70ad615a40e786cb15f20292053c00f000610fc254809d0312067c0cd8adf00fa037c02780430bae15ac2b48ad903de02964d88030813b0294007860b0006027421f83ae813b029c0d680fd0086048c02a8413075e2bd4556809c835b18a430a8b02824703f456781ef036e048c0288f8115a1048e07e81ef00861874314862b0c46185457a8123033a400467e41238baa06cc5568468814f066c05340fd8aca15a403c8ada814f010c30a8ac50332060c589819708361b443dc809d050d029600784bb0006029405385ed1589) (ReplayFast.packedGroup 6 0xfc2359127018214e4040403f8d6a11fc04081151392409c31a83410eba00fc29c411586920dfc08a8dea853b0e1c1f9866f0b3a16ac3ad87c70bf20894374846308fe29ec04085e51cca005c1b781310fae27246e7864321d205748be4075857602a41498279098e01d4114875b14f242e46f489c901ce280a03ac66f022e0fdc2ce80750062085e13480ab02da26c203ac2170cde0a74054829304f2131c08b83f30b3a04d417085a5010210fc6f48075140510fe312843e8b4b03042f1429d84aa091c2cc407585c204d4054829304f2045c1f9866f0b3a01ec03a8645016a118c81185a504ee366c53d4217857602a41498279098e045c1f9866f0b3a17bc2f9859908d620a410b8225016a030417080811bd2280c1c385a5053a29ec3a586b51b42177c81382770d962722263c11707e619bc2ce8465098e166411482250f2604d4322c16b107607822f1c0eb02d6078229cca350a4a29c41e285e30a7229e43b786e9070a0e7453d8a03002e27242848f2a8a7302a433986eb0c8e1e4431744c78cde167408b83f7086e2084054829304f228d429283f30b2616ac2d38a71078a11ec2858a790b3e17742ec84290a4a02a429c81350f2607e40fd8ea922f629ec3d486470f2e373c31784850a2a058c7108a03204e131c4e44539866e3e8c79590b90f2511ee2f1813106760cdc1c2839d0692280c4e4801707f3371453d411781520a4c13c866f0b3a459478c8f4719f2092c1fc85ab0b4e16b453c8a71232228d429284290bc611ec2ec84330f263ed441081350a72432441281170c8e041c53d816302fa416c5014539826a11fc21f808088f7464451a85e30c66167c67c846f08ce030423880810f0604c41e783cd0062208421fc117225d0fe667c8f190cde16743c842798cde167471a83f9045209e421586250fce10dc75b846f01c6025a215cef91c6a092c11483f90cde167441784e30cda04e40a98793002a11ba13cc13b085509d62a285430a8209d4337859d04f2262c47f8e3507f204ec114842b99f21f9c27642798456392c8c4893c84eb268c53a88e10132256a009c04b002608c201fc79b0ea6197c0fd803f0c8a29e42cf85a721c9025621584791ca6262c46680c7016a119c23d88a101520fdc1f9866f104237a450185a514f61ad46f38265006204d413a85930b5e0cec19b8081067a057c1a48095139210fc2fd42758d6a379c23c842b0bf2191c13a82790b023bb429c8ec08b4b0e1c1b785a5042e164c2fc82bb053a1d2c378863d0eda46744e445a58d7a19bc450875b0b321bac2d385af0bf629c404082bb0b4a04c473c46b18d62467a426c5b3064d1f561b7838b1c3a1fa46d086f10d86180c3ea484986e60dbc4d4484781ee06ec0b346f99e4e0bc439e871f0df1005600a8e54908b00548e6483f802a38a241dc01521411bde00a86f6906f00546df4833802a35f2417c015236120ae00a8cc68133005404c4829802a3b4a413c01523650f6600a83d8904b00548cc47a5802a1e92218c0150861208600a90e6903b005485f481b802a456a24bc015092d205e00a910a902700548754811802a430228fc0150a3d15f600a857c901f0054801480b802a211a402c0151d75200e00a8eb888ab005422a47f7802a372a3f8c0151e611f9e00a8cd68f97005467e43cb802a0f2a3ddc01511591ee600a87ba8f27005471e442d802a10b23c8c0151c7d1e2e00a8e1e8f0f00543e54761802a37923a7c0151bc100c600a80308103005404044438896110a3a6c6b722890b8e00a862705ca0b8c13387a48e8700548e3473f802a108473b47219852071464141278286049a01ec40d007912ee0ad84ba802f0b4400b47018d5a2a7a33dc6370cf5077e06f81de8df715ac460447b885611ea37cc1411f591bbe07a90088dc70ffc8334231846241ca24ac49522cd02de06880b68d9b0b8488746cb8c9e446a359c64f1d8516e632785b88d57193c7e943098c9e0c22349c1cf1fe919ee35687008ceb193c3f346678c9e377a32fc2d12309194631c86b2807743d465d4019807640d2005c015084a095450d4001888e001438480a30002002c00c4343838e050407984d30686397201ec55b007918f63788da105a23eec2e4835886eb005485a83750c9e04940bb8dc7041238fa2e3c64b07be36ac0fd820b05ee31fc00a83df16fd160e32d8ffa8af30054320910b1c8a05bc7ee91cb1c7d0cce19d8333020243322b9c2c519a915b624584ff057d14ce033806503dd135e20f83df0b810a1e0f88286861b193c18644bb9cae07ba25bc919122614ac490438385aa0e0a204c01514410e0e3388efa86871c543be80b900160f9a185c03501a21bba169c48b0cc63ab215fc641098107f61d391b6817f37144d340938cc6190475f4073852207ec2bc407199b60ec4664406f8312061c07f81cd0eaa3fd40498e2d1b620602036c1450251010e3b08e750f321f8c28a85c70d8901063cb8dcf1bb100fe2d98772807b052426681c709ea1e343e1400985363ecc00480be806700540288ea08037005429d81250c9e0c2c2dc862d1cd1006601d8447080e39aa00ac6fb0029005e31c837122dd005600b801503fa215400d80150ae6204c3558837070e005c428836f0c6200643f88033007a0af415f803f204a1f7c3ee87d70f5e1e6c6e791790c12)) (q (ReplayFast.packedGroup 6 0x14f453d85e5114229b4627848f0922121429183750fae1e5c28a8545007e058c49e85890ac619141138a03131617a412e87bc86eb179424588a11cca0dd450142c38586122c13584850922123c220853b146a14d4531853d14f629b42f288a10c0a17fc6e9847b0a8a00fc3ef87d702c624f42c48dcf044e18344c54227942a0e942ee8793044e423a306c5e9204e1ac48e08a02858709ac29a8657058603142a08a92858709ac29e853505862a542bcc54115510b0e32e84410bfe09ac29d85350a460b0c4658a4b150a2a8c6d9854f0fae254c6e7822b133e09ac465849d0c3e185c81385ab14321a947a9857885871104135849d0c3e18b430b853b0a6a1832061c0c305863d2a306c65d0bfe15045208a8f1ba616ac3ad87d70d4a3d4c8818dcf204e3bfc507444184d61274245853d0a6a183432d844114c6275432b865d152619b4547465b93be29b432b865d018a19b4551460d94f627ac32b865d156a19b4559444184d61274251848b094a15044e4844114f2158632a803e888311047678a70888318b4136c6430696167c33a426b84d61584306848b0a6a09b417ec547138109b62a1856084d7158413585350916197c2b085350946122c13685470a861cec52d426d85fa148c2b08ebd0fae373c3ee87530c7214d424e84a30916187c31684850c2e09b4304865b06e61b442d586a5067a0bcc22085431f0a0de44c289f9071e45e2220c37303f6150c7c28f53130a0e3c22046d18cb619642a18a5c84db148c75e87d71b0a150c33d82d10a8e09b44fc45618c1a0bf413585350a7a128c24584850a76031462785610e761b422b0c5230ac2178431b8ebd0fbe1f5c6e7876f112a28ac52c89c3085211ec0b1855112661e0c32c86d70daa299c3cf822b04b6261c7108ef713f51e0e2918ebd0fae361433d913d05a2261c78589fa8edf148c75e87d71b0a196c33d913d0a9a26344e58f0b05a22812368c45714c9183617e826b093a128c24584a50c5a148c30680c50da2190c1a5859f234619d439d85ab14222a5c372c5e70fa91b4632c865b14ce19b62d586428c1b09ac33684a50c1919b624585350cbf150c2a38a5e85fb14f429a82fc8c8b0ddc401460d86fa37ea135c5350a7a09ac17ec48b05fa0e662a3854d15050bf6530854314d509ae3298535091618b429d863105fa09ac52c8a291126179476e87d71b0a09b44fc913d06de0e2c4c285710a962974115893084d7194c251862d0c2e14ec29a85230732151c89e898d04d63ba41d09132873318c43f587e90f361bc475e8db3146e28e47038b6c84d7151c318853b0a6a148c50288a3146e17941c58e3b0aa629fc49f822b845609aa136c26d12620e64785898484db05bc136913d13090bf631886530a6a14f4627848b0c5a121429d85230a9a150c17e8551126628ac4e18db308f61f743eb81631b0a373c30689fb04da44f44c3460d8f3618c432986d105a20dc43d889871dea0e1430642fd8c5a0bf431ec37d1dd518368658a6685fb18c4291853b0a9a122c3298543145636cc3eb8d850fba1e6c2f2833d0cfa167c2a889330c62194c85b913d05fa261c1c5836f0ae23e145334601a2fe13022f1c38b1c3a368c78745af89fe03122d2c6710cde2b5a2c9c253049e0a4229cc0d11f5d13e601a80d71bed12be0a284f90f1a01b21adc3671f5618ac17287a4857306fc22c427986e218f2137c0f7037205a2135cf4707ee032c1d282b904de09ac4108031026a3c2208bc60d06b502a608b803f015219ac2578aa0822f00fc08b8278890f04942b64279a11a031208bd0a9022e00fc05490d71fde2664435816520b602542f28523223e291208bc03f129a02a605482790a9e3fbc854891904f2121c8538eb32152435c47b86e7018a195c08b85230a5224a44668ffd1dd9045e318836f070a194436187db12121f7416781250f36045c1be8dea88f710a429b85291fc909e67f790a90ace435c13c8933130e27ec0b280950a4614a488f8a2a815302a42a7847a898f122c215447b8ace435c13c82759b8a29aa054d0a91b8a254201fc03f015242a42b390d70a8a150413c8275087f371449d42758a8a150486b90a90ace09e44798fef122a429c1c28eb30a4e0dbc328890505aa1b9c49c86310d861f743eb879b1b9e45e4304837d024a37ac08bc33d1b263d4a054c03f21ae19ac35b85450a821b7437090a91fde0e1447c886b0dca2564293836f0ca2242c1be890b126e0b541c1812515de37ac582831b160100fe01f85410a8629d42a2895b129e21ac13a8387022e2acc293865113ca0dfc375895b027602a41c18125161a3e0457d437f82760a7633891ac822f150c01f854114ea15144ad813b0d6a0a743238671022d091612290f8853b19c447080a90c5a0b8416f84ed0f4a0fd41348820822f150c35a854114ea02a4738409586de43a473a80430fc61804361403f84ea150c2a28541007d01d682680831f3100fe054829304f224f404a80a9052609e449e8293015209e408b83f300ea131c51a8525022a0fdc337859d007e17ec2fb915f0f6e118c2c98a7101023a6c05485df04d2208423d403f81520a4c13c8117146a149403a84c71bd2280c14e8a79022a1bac35a85df04ca09a401f4115844a16bc7bf403f8cde167408b83f70062208435a8293015209e41f98075098e) (ReplayFast.packedGroup 6 0x15be11984e119ed018601c856f08160182177c2ef1e2d0c2e3ed830a848f014c123808087cb037c0a783e490ab41347a78bdc8e431c8466d445985361162428c147028231d2427c2d5234902866148be701060282417c05301011f6e3878f5e898b1314300909501011c5e0de8b3085fb0b5417e46ff849a094c18346b58f2611ba302cc1b01a22f822c8cca5185206e464142fd824a0bf4775451f9836071c63940a197ce31440508c8289bf334c1d98cc8879308243c842ff80aa104c04042fd849e4692091c0530245092606980d717a104ae079812a82a70f2426241238a3e00c40f991a481830b5431e40018492048c5a586b90d6e189c35a8b3b0e2e15645a180c102a6000406c8abd032606940d484df16222ba45958deb164e1bbc17687190e4a076426484db0f862bfa0ecc2fd0c09054e0a98aff0fb61a6c2568b27028e2ba20a9c141105d03060918b3b0ab22d0c38b82490d721adc2ed85d9036e14dc23584db15fe07240de8b2f162206540538e2280032cec35c86b70bb617642c882ff15fe136c0a987db0cba1a5c23584ad095207640608ae919be2cd458886f7000203d455e86ff0352012c6708b1e85ff164459d884f080e0bfa427c595105f12b45744591882e16442568ae90fb62bfc414815f164e08fc1218b230bde2d1a414d0630a1520963e18f151eed1f6e20b84db0f8f054c28545918d2e1a6c5a38243164d0bfe2548b348493176423341238c4a176430982ff0246475c72f412382461ad435b86eb04920bfc2c885f90b7e16ac34c86250bb2184c3e38155109e130a3e3c5d916c6020406f846a8b231adc30d85d90c261ad437585ef0d4a22943dc42ff8246092435c86b70c4e186c2ec865d08d6291c0eb81d31f261a6c19a412382461f6c12486b90d6e17642ad865d178e119c2358a4702ba12b4254805501be073c0e98afb176216440408b19161a08bc02481410f8e067c566424982460924412824902461adc35a86eb05fe20a40cc856c85ff09240d08b8709fe2e2a124c24905fe189430d88c3105e2154428836b0d6e176c35a86eb0bf216fc815828c90ab0bfc09d8e7a90a321442fc482f90aa048c3ed819f05fe39ec417485582760922428c6250c36109420c84e2905f0dac415c5db051920a62ac8b8c904b44ac3edc559179513ae1768b0485ff189430d814f02ba139a091c5d90246151c2a182ff0492053c09d905508d50bfe35c86b70bb21aec32e805b1ca611ac4c281d7176d0926312861b0bb213b4273846b082e057431380df03de075c06f8e130ec213aa091c6b90d6e189c30d85d90d76092432f8a0f0a8a248c09d846708d6048c1f883350676037c414424984922e64091c6b90d6e176423581d701be14dc58586250c36048a124c6b70c4e186c2ec8613070a119c23580df0fb6394c0e983350676056c12487610dee1d3c17f841307e22ee45df81f3174e370479a8b5b0ade29c23edc5d908d61f6c06f8467070a1ae435b86270c361ad429b83f112c225242938bbb104a0cd419d882982b61d82412c6b90d6e14dc26d8bb900de068458b8357170d1f6e0e481c3160e01bc58b47c7880e3a8a38bc55b167d08de85687170dc508ce3e38237048208cc68342378f8e340411b8d128f8f08d4121823f1a051ef668482331a291ede20a85968f633b8401844538c620dcc1a084532049120e3d881c109051ec660981c718d50d0e20083428143288c05047a9828e1bfa3ccc7990f5230142228bfe8f53111c2248d6a8f3335a4600844b1ae11e36203800087ab0f5401847838dce20aa3b7c63917811d6e0ad80ed08111b5e24584fd0985005602780148dab03441a140f1881a03c2368c6190c5a12f2363c27720451b16012813501991a7e3b8870c8cf71ab48a8458385a20db431c85828cdb261c2a6898c8cbf280c2a08a0e8cbb14dc2d4895314da153c542465b80a2014c198464580a6092c040460da0320f1416942fd8c1a150c17e460d939615344e1460593be27542a089c88b5316a489c893e8b5315448aa44af899a12ba29bc5370a9615242a28a628a6f14dc2bcc9490a8224f229bc5470a8624c228ac1c918dd1296331912d0d3d128e07a80f318d912161569028888310e421d803088533e34787437584ba0e541ae430d85a20db41ac42c38696468a0bec2e502fa0d8a10ec7d71cc90046008821c84db094412b830c84d70dd4136853d04d615e413683750a82148c29e853b090a129429a8c4f04d60dd4214826d1196292c50c85e506de11043ee87d70a9e373c4a982c313be18b41be851523490b0e465863905a2409c86f899f04562a8a136c53504d6148c29e8c4f05860dd454a8429141e2a1429d8a410bca39943ee87d71b9e14dc4ea836f093a128c252862d1d9e2a2c13686eb152613c41be8d4e8a6f1e6c1b7862d090a18e416890270cf61f6c86f899515160e1454790cb0b522a4a28ac209042e1e4223dc1a10312200a214c37504d614d421488cb150a2014721854f12a511063628aa888530dd42a0837504d614d445b88051c8615244a44375858609ac29a853d189e122c242853b0a4628d45318a6d14f622842f28375139218e42208a03100a10a43cc87e10a6d10a621485150a8a058c710893c888318e416883710d8e1f745c88563007d0dd6245826b0a6a298c29d8a350852))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158c2f486b087ef18c431c89c4845319bc8b2859907ee08a23e4c6410f223f7220cc46d083217d2112c6610b6208922e8c61f09850fce2d683f28087181c1c580430f9237f408b458d8bd61f5208ec59f0b19045e08b85d0820f04740834817872a296a19dd0d106750da61ce82dd102e0da43328bce8457353c2668c8a844f08ac113459d8cde16741154a6b8cde16b43db85f88cf718e433d43f387e64592533c59f0d01299616285fa88ab0f7c22a4017870e005a52dd1351b460dd2185c0470615027e04f846e844b08942cc4a4f8f2621b20a9ca0915ae054a137c26f193e07246354a4d983e070464e423f81a23f3211ac235047e3412523c0d118510da63208fdd05ba20141b443c987920dbc1b98900947327646754a238b6e16d40404a21810a021c5e949bb88c2420a187c30f137617e2187c46b0bf216ac1874a1b8c82397a2bdc4bf08363b520f9c291214a17dc2bd831103e6457c6da46a38c3e18b447040db8cca036c3514a15883e1912509c3310cca3fa432286190d49280616a8dea93cb05140a48c4693b3156c674410f8292043a137c1bd038631e2102c26f1fd640ba0fcc20503f121e61e388789377106423649a985e23c5a309c6130c361a9222dc61f09790f5676d8e4d08b609a413283d490f30f14237485d8836116a408c68d0d0a18ba32fc59f0f81190e3278fd08c1718cc33e4061825e360403043c992420db4487408d811a33b21adc3c919d90186030881104ca396211ec2650061083687d86650c8621e20b6cf7513f90236675855d19d1018603086bb04ce0d6c0b7865c80c308340308a0d14021534513406180c208340b68cd1011a0db411e408d86da150c04689ea82db0834030816d141a149488f89f482db01840b68557199d05b6106836d02da08f64e9808d9dae04946dc862d0922123c0da91a5011a08f20b6c06102da14941b6911f10e90f262ab8cea82db3b5c0928db90c5a21748d2816d07910836030820d0a3b016c32f420d841a0dbc668420d8a4e08344fc8547141d08362958527041a29041b78cd30dd63f3c545876d0a3a3ef44ea451d8fae373c81391211329083628e820d0c0e0e2c1b7852b0a4e151c4e08a2905a218e47e785cb14b619642f08a5d0c161d644c2451d8dd60dbc669406180c23ef44dd420d8cba36e40928ed702c605b431688eb0f224694106845680c301844ec8cd080c326ec4ec80611d3a26a429489e50a1e14748d388eb07be115a4f2c9df12ae3f3c54e876d0fae44846e78aec935326a44e549d993763ef489849bb93761bac66949bb80c20dbc74e49a994b2160c542406180b6286200cc00300c200645ac47f3871e1fcc89e403b80763312222c0030896111456449a7937629320bcc003079e05e24bec3a50661236e46d89f08fb7057c73340ff805600b407f87da917b22f44be85271301268e21284210bf10e4e1c98650931b179c8dd497f809e01542364229845200c2372c6590dc90b266b78fb91a210b1e16382c90101256e16582cd010124f61c5838f11e124ee1c39178926f2b0c55c8ab7157e0a1c56049338e822cda05bd0771eca02da498c341121124b60ae8e7a9217124c8a1429988c61f2a14acb85052a0a6461641c5921606ee0e281bb037e30420e2cc17038a31ba485cc39192606e46584905981a0a5c63848f9984631f40dc8ca085df31446648c8305de32da40dd157103523b67bb87190e4a04aa171c62b05c51e3606c878c866718b4199484583ae211205ec0d9017923ae1b790c28257050409548e98d3a41a2472c433236914860a78520842316ec1084495886612521cbc639072d204e327881291c734740e18ca688b3116468e48e184420cda10dc38d0435176657d8b05161908e62ec846e83b7176422d407183b601c465e4233846608e2137c08704dd22e62ee81f90f25223e4478c4088af22e422b91c31539237e2b485670baa284a28eca4b146e1534515444188821472108c2110ee5236e5028529142d07de02a859907ee07da46bcca5037a320a467c0e31cb523267cf90c681b7186419b40d581aa036c61744f9880a13e2460cc83038e30a2242c485012d181606b80d91a4909261248604917b14ac2928992916726744c6852912fd22b67c08c52914b1914198489f83ba12c422e47cb8c2a18ac31487ca802707c4009489b984e328c0dc8c8091230eb468e488fa0a23012445c883111e149445748839106231c29488a289bf137c65e488780d6019c2854865a0a230ba3d8c86510b224b429389268e93175422d417d86c205f43d844998c5618a43a4423d841200c211dc499005908e611d823919e208f4689488580fe3e823d4ccdd164a1ea4573487182be21c243ec5d7051d21e6188833690ef175c14646838d56395a340c6810bfe1a0a234c79308d121d64de89b70a4e26e2438cce50a1521b60188791079921a6293852b1479138612783528057009c01541f5a0ca07d4270485190a231140a18c4c847708e411d400588960012016c029005921964948865127d00ae015818090cb14a44a8485d892212348a748598a4a14ac4a34749820e1e2a2b7c907068225120fbc1f700610c3e236843307f500160028749061d08e61208239047e15ba3a4c7090e9108ee119823a8fb7026c01844e18ad618ba119c4e1046508ee11d824319e5) (ReplayFast.packedGroup 6 0x21ec0b88f210052126c11e81a48b33198c3208407891605f2184c5991c1a17da16cc2d9061110062068401080e349c6918d210b4a07d211ec269047918560a280f31ed9177e3188fe28baf10942fa45d594ca174e19784611be50c2610483088b43122c88a457d84ce0692012c8cf1181000e001802484ff000c13f456b80061f222b4c0031375159e00188108acb000c321450380063fe207fc00301fd1216001848489db000c341427d800609f2253c0030d8d0e0e0018382894b000c7ba449f80061d3210cc0030431113e001844e8933000c3d04445800620da082c00302090ebe00187a4868b000c719409b8006026a19fc00321010cce0018e58865f000c77843058006129a17cc00321090a9600186b2811f000c047429980060a92143c00320510a06001903e8467000c77d421d80063bf2107c0030d5507de0018fdc83eb000c24f41dd80063a6204bc003012d06c600187c4835b000c6f441a58006177a0bec0030c5d05e600187b4823b0f8c08e416d8b3e0cf448e412386de048a014c029005e10e43c341598bce16847f0414d86c205f2097c2d5066d048e020821c8233048c85c41118716245a07ec00302d903be32982f8813b000c822407586da29ea021c36f008501364668878808b18b440d403981a201d2009c503002500ce30f8332804322f445940198c4207da009caa30949003e01c80128007003c00181b1032e2b1a001c00f0032159c001805300aa29a45a08f3d117e370c46e852b02f22222001c00f00060f3c0108aa701fa1e2a010c00f03620494022900d000600cc0228abb08960064097800f036200840ee84c90ba6118c49940218066008400781b1024a04bc0ac859f0032000c1e78565008a11142fc8e671e3a30c44d38b24808b15ac2b4800f008a06c2010c12f001e06c400c85d70ad615a45a2814d0042094408d803101560a2a019c00f1681008600c820e801f003c01086290c3a069400c806b11863e4a010c00f003229a402a805300a2187431485671186221c4628f3d112d003e00781a70231003e019800f009a06840c480211cc62b144228f79101d00ce01985d7051a01360cf800e80670684007c53d0066013400781ab1692006430e85f30dd61b8405383ae801f00cc0fa8033009a0a0404e819501de0b148f3800f060a24da04ec03300320df40d6404d8c56064c019856b050606a48d280190bae159c08887cf0fb62c3c5738b1b164a0a1c58e40338bae0134146804d21da064c04e824f015602bc24c8111134600ca04ec5d70512013619f81a9009a065419785f900060f3c30e85d70c46159430a837d05160c441198111013a0d1414c409d813a2c3c3d48ae6867f2d2436480190c3a1bac370831b032a06a419785f90032187431486230f96118c2768111084238c2197c0190aca159c19782510b821094088432f865e43b431591a5003230fa197c5d703522b24145430580062ce45738b25028e1e320fac5f3169106b63ed811081df00640a6811081c303bc210857c813f220c4458e9f0a5621fa00cc0190baa296a023c24f05110066182809f035a006404f80e1008e18ac1848f1b0361027e04f801903ea0c160708047003221dc0cb81b081c3011c00c809f0c56066c0cf80e1060a37ac8064305803207d628387b881c300640cf8876813f185400c8003079e18a472f40478032011c0cc81b0808f068400cc32f16a20062022c11b015600c2010caab10f9006609780190a0e14244ad4019825e2d2400c869b21d9006600183cf013e07d43a481f5013e1a846e1812f013e00840fa8b490502159c2b484ff1412011c0d1869b0d2e17cc5a08445024a21d459c8b25168a2aec06c8243067e0062010c09f00060f3c0fa8749060a04bc34b8b45013e237c0fa83050dd2068c02686e7025e13fc34d85670ad228242b280e1031a04946c388d300a20114010888311162b04295801891a7046c0c685d70f1626c432e4305860a17da3a4c1a30e910c160fa830511a5237e04f8b408d4306346c341f58362027e0d3861d0c2a0cbc46f809f0be217cc350409f96921b9c2ea8195025e237c27f8b490d2e2abc0fa806900ee027c2ea8629228615ac2b4865d018e032c24c86c5006107d600183cf0c3a18a431185650c2a0df40fa48df825e13fc46f47a980060f3c07a87a8955f06a4557432f825e1a6c5a4412f834a04ba023c047065e02720d2c111159a04660d28118959b069c088404d9642035c55d4047809a011c56e4ac986fa2dea562c61d0c46014c197831f0f952b0e6f78fc1066219bc8774a6980d601a4534424b84960cda560cb2502862bf255fc48d1d922a5a55ec953071624623dec66b1bdd13063c884c08ba30eac1958f4a846b08d43de433b85223b6c70a8214866b0cec19a40278cf235d2012c027003a009413487a482c314040b0417f8c2217420bec17d02fe00c2523ca4717cd2ae66b1855b1abd08de11b8d24852b0a5468e8d05053630ba11bcd23185e348411b8ca6956f34641d88d2c953f2a7c667427f84fe177a556c0310fce411a3f8c4e500aa1fc2551c6110c2e139a282c5050a06020254fc55b1999082e237846d117210cc3c9820b11a12a5e24684c094f7194c1a082d1071645647c5465b80d2019c1a9865a94eb36841864a718f76223445d808094b7013c02a846e8d63)) (q (ReplayFast.packedGroup 6 0x1dc0db8009027e32140df8c2f03ae049c393871b0e66017c5f6819d032e346c3778c5280bf34740048c85027e058c04280bb0746017a0dfc077001232140a181bf047e2fb20dfc009190a06dc0ce81971a36052e62982ed1e2d01c603b833d001201c205dcca7010a02ea03fc1b70aa901de68a8cbd00ee01fc03d87611a0a06dc0a581cf030a0744617845917d9052e09f8009190a06dc653814b033206740d08c5317da34a40a080850a1e05a439a87291ea1052e0048c85049e33d40db8d1b029626a4629414b832e164a09fc009190a03dc079827f194d03ee62983fd0842106c20a8d271a42348c0a483c109961de205dcca711c6012e28781688013012c6298037029e2dcc1f28057185e00240ea8b0b1f8a033c072831b1a4a2fb468a81470176329c0c48d2906520c9483c82350e12100437e40bb87ca00245858c2f01ca2fb405d87090a7102ee0258c5300120c6c68a81472125017e68d81a11a5100261f28c2f1a3a012c62980bb036e073465380f5010e04fc68d8357075a03ec0b38d1500be1cd439b831f0e8a1c540048d04827f329c04380f5036e06740d08bed1a52034428781690e6e1c5442a40bb9a3a012c629814f03de3f1406780e51a4a2fb404180bb194e03d40df80fb1a3606843b38d2881f706fc1ab83ad02ce345439b831f0e2a40c468240bb810634740c481871a52346c83c83ad0e0a3454387831f1a0a0a6c05d404b827e345402581991a360c94448404b827e34545b980fb029e0ae40ea8dd1032e08640cd832917da349c6948d05046a052c025803503aa053c5858fc5019e037c6928c2f1d8a41e215ccd1d027e34540cc83ad1a3504fe5b98183194e0c6c68e82b9027e066c0cc83171a4e34a468d836306ae070c2ab89188573074c617831b1a3a060c653831f1a0a0a6c0cb82b917d905466538d1b17da0c1c38e90f30dde0b9c1788d15079233d41278fab02a10c1e3848fae85d718147d740a39a4a1034653819717da1814042844908e6028a13fc18318a508b60c48d2883ff3dc483c41f1837a060c653418b88923d5c0514157990a133430a415185ce0cea09fd0c706420c5c25984d902f9008e22885f7004610cc8198649033a32f2011cb7308a2106c197827f04fa069468d8cf504ca05441e283e11a460efc011807b027e048462982f102261c6438f87770e7a3c9c682822d0b120fa42018d2702ba057c26f402388a2106c1f080231a3603a42fb9097142a10241178d051a2a07c417581ff0e7a1c7c84c8c53032e137a0a8cb7301d20694132827d19ea09fc68d832f0bee457c6eb85b70fa634140a88af300a2321437c8c53032e32f20a8cb73083609fc68d81ad04fa019c0a8815502b620ec0c58307079105465b9827d19ea09fc68d815718a61be4642815109bd055e5b9827f02ae137a0c5c14f030a05ce64281bd194d04ce12b874e811b04cc338850109cd00be1a2808d1b2200bc1bc82671d0205bc162909d02ee05ec35d81a5086605cc182818b088a1972182c47d0831062e1bc826702f605bc74086bb034a05cc219895b031612ac32e81331545062e76a85010cb905ce245865c81cf1904332876314e100be16e826706f23a040b782c5213a05dc6e281730d761bac2f985ef02f219042b586651f5205f4017826b08da039c1e28a09097d02361bc8e511b2204841bc818b011a063c852895b213a105c236418f85961cfa046c18b0306063c0bd81211b8a0d140b9826706f21aec22e813d1ba205e474082dd1b4e0c6c18286eb011a17c41ad86eb19de0312046c6eb011a1e6451b89290aa2292a22ec183031e0de416e8ec708ba0e7c030848b0ce20fc4274445d8242256a172c3db08b905ce17281731b51107e20f85471461109e6e28a52883f150c2a58a3d1b3e24aa1d1c357108d0e06212808104ae463a0b0c12102c10ace07582b2864f3b2c50f429f80a22f92114cdc5153508461ef853b1cfd039e8b28055045100a651580e70052084451a402981ce28d45158543005228a2073d0a9053e193c0738a3307023f62073c327124a0a7c35e80e706fa0e9c2134327853e28ac1d189250f0a1514514429f9b8a0a7c51a8fef21ae039a14fc9b51b8a28cc31c8373053e27b407382d10716375432c8653145e1d64518429f9456386c108c54b1249039e4f68a3301ce28b44bd8211146217841b7853f211a28d2108c5e106de0e1c12e90250a7e41fc3eb8a35136a373c10790a9124a36242468a2881cf28cc4bd89ed042228c414f832701ce26d2193c3271d9e107c16a887b1c5619341a4895a853f28cc4f68211146225ec15d829f0b3e169c517865509360cf41a091111369126e318836f070e21ec33e87cd1b4209e449d89b5059e193214fc387064e26d41a0916b03f64242108c36f12f60e1c12e887b0cca18fc2d982110ee60c9c3c181fb136a28d4150916b04f217ac32c833d0e9628bc4fe89db053e142423f86f6884f126c21384ba8937126c2d28d8f13d91696327836f1b3a28ca24dc4270b4a06dc665849b067a28c42d281b70f5a28cc5158af11bb618c469d8f9b077234f43b4855d0c1d12ee2d281b7097516961c4838d13da38b44bd44bb936a12ec665836d223a27b225dc9b509760dcc1b68a3313da41f40c48d94897728c44da8341097634aa24dc5b91fce1ef2014c4350d72) (ReplayFast.packedGroup 6 0x39d43f78e3703e2017a05cc01d1086214c2a585270ff205c4420408384c615ca02fc01d11ba22fc2a5852700bd019600f85232329017e4548171100d010e00f85230672389c112401f809e014400f8043184a060400e85510a96228a021c05f003f019c032801f03060624021808303a207ba041c055009e01440788c61191e355c61b808301a203cc0a084d31c8e02e2021c01f030e0074021816f070a1b4c02a8053071e11dc1184043871e0e2c3fa8e2d0ff5007e00e801f00860e141c582188087007c00e86d300ce0194034806b00861ffc0bd818102e60f441d541818a2e296a0b9c05500a2323c6ab84d31b621ff2021c01f003a150c017401f803a05c40b7801f10c2150c431401fa19e05c40b1801f0a7a00740218385115e0dbc1d28823102e17fc3048e92803f433c1c2801f1cea1fbc00e8173114638dc45480530a8e38d444941739cea1fbc029854d0a86225471a8e37117d007e8678385003a007c021801d0a863c3c19c88428087010c2a188c6803f00740298f0f10820ce41be88af06de23ac1ba8d0b114e080c1098cfa803b015400e88cb00a2296c21a88b70a8236ec450401d847e42a454c8055009e0aac552806700ca07bc00f801d030205cc14f40fb81f60abc1b68872855f0dcc07d412f8cca04ba155c66903fd0a7e01787fd0a821ffa13fc16f06d108fe335839f043d08de0928c62846320d41c58818845b05c41e99058825f014c028812e8407080c39c8230844b2a0404f421f85ba2f3a10ccf010ff507fe24582c080e31b440388336825f0d2c09741f180aa014c7a341bf80aa013c02888f882e7013c028848282af10d428c81891e4105461939026829b0d041b7814b84f21da41dc413f90ae0c02096c85713d504ae42489bc81f7214c1b7883881e333640c28bfa81ab035471389d081ab035407889e901f63e7c48640fb81e227a406a854f1be22712078c5430189035606a8dc513cd035671389d1018a03542a2890c81ab42a435e86ea802310142c5801107d500f6196803c819f282c1a089ac8177032c1d082ab06c205341fa86b480ff1234107402f9b8a200406a894b005e0f64484402f805e246405d8953019e23dc1ca895105a20dc403f853e81ab00bc48c80bb12a6033c47b89510bc2161a067c0bb12a625440178919019e24a42f280d5129618dc55e836f15621b044a687dd0eb23e143cd80c50b3e194c50f8dd50c162424167833d024a19d206ac951019e24a42f280bb12a6035406280f10eb22532078c6590ac600bc48c86070cf63f2c48440d59252179401789190c62194c886898d1299033e06789731295033e05d8951005e24644a9836f11d60e2c5588163129a35fc725865c817737344a880bb12961784017891906de24a486b88f7070e09748b685e1041e123449f91d10fbe1ac405440bb805e24641b788010c961e0c06286310176242449880cf12e6363449440cf8fba1f5c3a9879b1b9e0ba481381fb11ee1604886859f21e2253205dc80107b1028e3c18d7a80ff18e4017891906e220042e485e50bc20d64494894b0eba14ec3a985c6805f01fc4848dc512a236440bd8801068a1ec41338379005e0a34354819306e6334203fc8010e8501c6308845a80bf06dc29940158766002665e8009002a05cc65e822d197a00246428015038e30bc0f88c5301e6072468e81df1a2a1a4c1578d05028608d4149818517da043438c87230e4a1c0c3b2812b043e132426985490a9e1624691852d15ae118c221402382d240140864015802a314c0118d27197a00240ab4015997a00540aa8071197a060c0cd8d290046349c238855d0145008e65e815d002a3f140118d29197a067c5f68189194e066c62981a11a36017c68a86ef0e3e1c2c175405f997a008c694819f034206240048c85002a066c62981411bb6033c29e8150804732f40ae80151f8a008c65e801500be349465e8023002a376c2248cbd01be2192011cd1500fe346c65e8009190a008c0a540b581ca414a011c07f002a02d429186cf004502d600a8cbd032e2fb40c18ca7010a04fc0ae81690e6e12c43858d21205a01c203fccbd0012321468a8143197a057400a8199033a3f1482b8c5317da04fc69281ff185d01c67e28d2480bf2fb40728dda807b0c9410c40238a1a22043d84015997a00246428071036e00f4693815d00be329c0118c2f009e037c00a86f701023494691841d09a634847be877b0ee21e74397807f0f863e3a011c03d1a4e002464280710046134c6918055082e20ea011c0b500be00f469381b70046108420e8417046d008e038883b00be00246428ca701ee06dc02a8d2300461cac09640238e2a1df482690ad0dc62fb469280231a41017e13f81cf185e017c69280d5007a349c0048c8500e206dc0a080f30686348c02a841720d62fb47a6904c80bf074468e81cf185e00f4693815d0012321403880ed08421bdc41780811a46341415b84d30536383c40f403d80be329c0c181eb0079017e0048c85099a06dc07b806d0e4e1c1c38d873301762fb402f81d70a7230ba03bc4cd0ab603c201ec1d11a3a073c6178009190a1334277807118a603cc01e8d2501da03ec040882f053e341415b829b103d01c603881bf190901c603b8071194d06fe03b8ca7036e32f40c188ac824f08940a940bb832e3e446294077997a))) (q (q (ReplayFast.packedGroup 6 0x22c0178559019b3f1c6a6408b807a315c00684db1a9213745ca806f186a072c6a1831b064a0ca42908d2f1a1a002411a8147052e0c2c1ff81f51a8d00f6006813b09b635242648b95007a060c0cd8d43195646046cd84b11aa2070c01788590e82351a006c14f0eaa003409e81b703a630d40458c570962066c6a38d51019a3d6c5fb40cd801a1d540a7813d03a6022c0cb8c5681173e7c084808b01ca06ec44291811bf619941a681d90f7e0944031408b995630d40db8bf701a207b407a8c3503763d3c4428713069a1c7408681471a5d00363aa8cab0202022c09a800d01be1b143b581570cb900365fb8c35038241345fb8c3501a20034388408b826a02d2024c1690a1e067c6a8401181162fdc2318d4909a601245ca80f7037a04a439580cd1a5e00442b480dd01c6350a008c4631a92134c07b81bd02521cac3be86e31a8e1cb43a381d70196350c06e85f11aa6090c202801107ce0fb468683bf0b1209141e040dd87620022066c30700aa354c004824109f1022e04580dd050e033423181b71a92334c0cb81d318ae322c2698824850f098c5ca82868783424446843b3833635421bad04d186900de0a48037081a2bda0e3c1c7038206f460741c7982a071c6364083873e020c6d2418b810a03640c5431181ee12ba158c373143e38e46c6413f858a098c1d2828b06220ac2096c13f025903f62a18551005d028e6e28a1680ff0dd44b5896f00fe151c4bc407f875a25bc07e837512d637144bb807f12c6362c18b87cd12e21bc40518edd12d101fe03f83ac875f22141078e00875b25bc1ba896b0a8225b21bac96f1c4e25b41ba89790a8a42a4478437586ea150c4b643758926152c4f988f081fb25d4846897912de03f42a18dbd12d903f64ba908d12f223c407e855312d503f6846897911e203f435c855112d903f6846897906ea190424584ff05a60a7421583e301fa197c4354221891608821d1cb9f01cd0886320809d053907e611081f88743131c32e43818c22410a1bac21b12790dc61328c7a86d3147c7f883b318ed0d8e0aa8e7a86c3167404c8a5c8687053c73d433b8cba19c43f8433999ce0914147433787562b0a15ac263058a0e9406582b484fb053c7e240e381c61212078c0f104f90cb685c8066864f0e240a5431786e6466c6c5401d803a0e020c7c01d031d028e00e80a28177007405d40e7803a039a11ec01d0479038600e80e0860f00743ad4301803a11a217dc01d0981082e00e820a85d7007428242e3803a2ab2163c01d149d0b0600e8454857300745114061803a018215bc01d07a903fe00e80fe855f007416342ab803a256a022c01d00890a7e00e8440847f007445c4237803a21b2118c01d08f5029600e80a4844f0074113422d803a1d0a112c01d05c5087e00e85c68037007400d400b803a002a10cc01d0811080e00e8aca83ff007441f41f1803a20ea0e2c01d088906fe00e88328133007404c41bb803a209a0dcc01d075d060600e843082e70074410412f803a207207dc01d221103c600e8812817300741ec409f803a202a041c01d1009020600e880280d300743fb4067803a1f9a032c01d0795017e00e87ba80ab00743dc4053803a1e4a028c01d0859013e00e8790808700746f64031803a00c200fc081003b3714021801f03e2237402780510039013e00f897f03e22374033804e80a319644298083106244f43f48da1204e21cc029839d0cca196a027cfc5009e203200fc043003e017c0288d911071014602a866503e2017c032801d003e0144029886300d20e147f9406986e61dbc558885b1f9e219a029c39d043d01464bf81f100be019400f80671f8a02e4027c01f12fe014c02780510b2206fc2f6889b0b1631c460c81b91935019600f8d9110d5017e0f88043003e0074032805f117e160c2a188971b5e22a202fc01d003e010c0f8806505a218e41aa80fb00bd019603286e51095017e32c8ffa80ab010c00e801f0da625fc03380690dd60d4c02f865b070a03c41b780550ff2027c4044055803a014c028897d00aa035403288150ca6163202ac36f003a01542c182790ed2366406288990a86381445540f18086196c4bf801f003a1b4c375805f00d2019c1a9805300a202e44be839d103220e44378653068203ec3f940b99b221fea04fc63905a201ae3298dd480cb210c293852b108235fc41e4043808625fc00f801d0da604bc375805f05aa0194338806b03fd019646380b91139010e4bf801f003a1b4c09786eb0086017e033804f00a206dc7e285908087019400e812f05aa017c0298051013e0cdc19e804310c605cc0624043803a150c00e82d5025e1b4c375809f00d6014c0288337067a019402f80f1008501ae173806700a201ac28584c9024a176411940f1825e00740b988091156451c078889882e70dbc17d40439bc6010a04fc09f05aa0c7431e40f1825e019c4bf8f8701723f0c45140b98a8e007204fc065003a013c369812f0dd60b9c00f8051038a324c78b823680cb0074369812f0dd60b5402f801f009e01441c281bb179e19c41c7838b04621fec42f854d045a218202fc01f2169010e7e18860803f010c00f852300be01946f188631502216c29288611fb6191c0c68a9680cb398402fc043003e2a0404f817b10e6216c29588628087007c0b1801d0716010c03280b91e1e) (ReplayFast.packedGroup 6 0x2aa21e5cdc512c10f266e28920877f37144ac43b79b8a2ad21d9cdc514910eb66e2899c86cf371451343639b8a2aca1a4cdc514ad0cfe6e28a94866f37144f543359b8a243a190cdc5138d0c0e6e289d2852737144c042239b8a28fa109cdc5137908266e289f4835b371452841ab9b8a2a22074cdc512a903961f7846681b308f40d2408f88fa11fc02f4065887210ec14940339b8a0df4047820901820b5401986bb04ce3b1c0418367035a1bac03285fb01d20d8c07240339b8a0df404782090426030416a86eb035600cc50090c7066e3c44162858514ca0364211809081b3186c07185d0806737140d5808f01821bac1be820905ce0d2418180d9075602d40198c6317420c8464983350bf6398c19f82231e2d0cd65788cda81b342942c280d914c900ce16a864f075602d48688335174200cc25241ab9b8a023c06086eb06fa19bc0d58349075a0aac2d687b70be90eb66e281ab01821bac5358b9f043106ae33782d51402431c8718dee811f083c104837d0d96023c0d58fc51cf607bc06f8edb08d506ae104866b041e43dc35b837d011e193c092848d020a06aa047c6b7011e013a060c34b018106be32781250a6a2afc0d7408d85be02321bac2d10d5a1fac3f48b910de21712192c665117607fc192432987be365c29d85ed0e7638ba193c387076d043607a87e502190c963df87d900bd0c462a4830b8a8a297a14fc171053d0b0620f8a5483eb140c6f540b5816a07d215bd05d0dd50a8e1b78da10de224ec30186c281e714c4079429f8a6a126417082df053d0a5e0b89058852705cc24c40198032165a143c09900b50a16338840684970db40b2838908510246048824b0b8109f61c5838f075904461c8811084e70df4006427186f20032097cdc512b9040e31682df020604ba122c1251dc6090e13584be846f02cc15142358d6e0e0a115c40d213d089e85486ea82df0e844a1411f8c82140c33285670d4903a607480830bf503a609282d7234a03a414181aa81d3363c16b80e9234a047c14181b4823f1aec24e80e481d30b5c6f5808302de28e418d80a7118200ba041c2d70d7603a41138083216e047c133857d06ce018428b865c81a7034c4d9411fa16e03b47e28ddb023d020e33582d70c9e1aec041817c844f1aec1c142238dd61c8208fc11f1da104d609a85471e6503a621082d7024a37ac0af91a5049e007c07480e122e9086e2ee827304e208da10cc3470692007a105c3531cce43820fccc6305e233fa0e5c2ab0bf50726245849e819b103406641c7838e07240e581c3181507d610d91131245070613390af031706148ba418182f60602002c40b0009055e00682ed18d10526320817d09421a9209ec9571d4a448c52b4135932a15044c5412785be05f2085c2ab0bed04060b9817c81e710bc16085091c15011e1a98e67008d03963278281140103764828c7281b303a410c403d816600f2068c36d064d03360de831080db02cc03640498c96012205bc63311a902d61c8893c811b09940fc408b89160232043d191041501be02f8a1280db14ec15b40638132089a028c5070a12007a024c3dd0572370201ec05110ba3ac2013cd35004e35ca008c66316650036008800d191600f44768c5680230044006822a802300346458011195606f40244011807a315c0068c8b0f56334c82b80111a9a0034894802f0ab2022c6694049807a3e0462b4011809232ac0368cd3001a322c01e8c5701e605042108049021a1c643878063033e2fdc655853b00220dd2031c049007a06bc0318fc680db00340de8c8a80c705746a88421009232ac0068c8b007a315c0a081b71052018c6a181d7186a021c287871723063524264806c80c706dc21080ed02ba007c02f800d191600f462b8d2f1e2e018c12680dc8093334c02484c9001a322c01e8c5720962092024c0490312334a024c00d191601bc6a484d3009101be01e8cd300db10840ae8f9301da007c025c641024d01266698421007a315c0068c8b1f2620940db8e2716c2197201eccd3007a334c0378d4d01da0554824800d191603dc024806d0096351a036c00d191612c46a7822b00d9012e669819717ee02140cd8d510092003464580f7016a1c14398804a816b0034645810b2071012666983b30e4e1ccc6698049001a322c07b8085009501be669819b1aa20034645806f195603dc66981bd0a1e065c0c58bf680ef06f403b406f8306334a01ec18319550036669803d030632ac0068d4f016a3534206855b0336065c6a88bf708920364239905e807b00346a78c57029202d46a6840d0ab600f426484f50f1e1c1c05b8cab030a01bc0c48bf7186a41e46a840b79a9e315c2648d4d081a156c80e40b584fa04ec01e4049832e2fda01ec03d0eaa32ac0068d4f009235342ad802f03820f9461a404984fa00f63aa8cab001a074c0ea8c351a8600f462b80f51a9e052404381b7021a1c64398804917ee034462b80f5010e02d43898735050a0e1c0b340b59a9e315c0a49060807b07540e98c350eaa00346a7814f11920ecc7208d43036e155c0cb81ed17ee428c3b382931a9a02dc2258d470836007c157822322750036006813b016a003409d80cd01ca32ac5fb8085001a136c6a484c9007a351c371869f205900f601e84a91aa1039601e808b8312354201ecbf7007a148c0d9800d0276)) (q (ReplayFast.packedGroup 6 0x18606d80610d1e1a1c34d836b003a099c12f824502321aec1b98d9102ee0b0c0be81d905d61364351806685870b7400e4061803a09141b582c300c209ac1ca42c386d6007435d82211b4d089623e91ae83ef08942cc40db86d6007412280db0586099c12f80510c8205e4030826b03ed0b0e165877509bd097e16689e081b708040e082c50686398c4968d910d4e06142d5833901b509167f7801c835f00741b58e50831f0b0c00e4175845a007208cc01d06d6060200ec36b04be007404dc1250a6a193c24686011f860b54365844f0932142a00ec36f04be02e40ba801d024a026c1b58a050a96147448b8dcd023105d600e81750a76026c12f80b9024a0dac0c780fd023318340f38118831f0dbc02d801c82eb0dbc00e805b06de097c04d81250ada079c0ba8bcb070505d6293911f0831007604d836f1432026c1b7825f06d60074713814a803b02e450e8dcd043614ac31b8db30fbe1e040928541140605d4238847f089a0f3c12290190a02063c0f3801d0bed05d605c8a1d024a193c0ba83bd03f6213a0bac3cf048a406436b850103ce072a08ccb9f0d960bf400f83f108fa175c7eb40f1882a357a04dc37121521adc12f836f06d6030404d802f13f604942a78a051f8612340d785351db20ebc0ba81b501e2213a04dc25f21520dbc06086b706d6026c48f830f0006013e092848f09220464027409b84be42a41b7809b04360dac3188edd0fba1e6c09283eb122a195c278867f067a28021f5c36f061e12342a2854913f10dc611a825e81371adc12f836b0136083c12f409b81660dc429d81250136013a12fc36f06e6097c1f5812d0a8610721f5c36f06e626bc1b7837304be42a42a28900872b19040fb42838d3640dc27681e6826704cc02a8227860e17da099c1ed02b611b4099822700aa17e2113c46d082617e423683ef1cc606dc2358437072a3394113817305061e64447439591ce398c0db846d082e46bc25f8a1b030606640928081215212fc7448197083e35146a58bf5209e30ca141c2830ccd0e061b785eb06ca1f543eb85ff0d850d7e624819b19310c462a1854707b90c2e1c0831113fe0c2c53c83eb01aa0fdc1af839514de178429f898904c60b141c5857114e635e4736846303ce17ea1cac31113fe0c2c53c83eb06be0e5401485e50a7e262488691bd14e50e561858a79062227fc1c5831113fe0c2c53c83eb05a20d7c6ea8659232629ca1c0c30b14f20d7c18889ff07d60e544c4853f0bc20e021cac31113fe0c2c53c838b06fa0d7c1f58fcb214a29bc0578ab114e60b543658f851af204cc775435f862227fc1b783ea86170c2c1af43818bca29bc6d6802886170314713830a86bf42a449c4311a29603141af831112710d7e8a58a5f018a385c1af436584ba0e542f586d886bf150c53c4025804a235a187c20f06e60dbc1b5830f0a8a097a187c1810a8a09862a489c084bf389c4d6421b93e2097c10d891284bf09846cf802904be27dc2a389f085b70df412c426193de097c4fb854313e1041e16d810684bf42a448989f10437151471389ee8413192c0e242078b76081c3b9414b829627540a4833f0346283c1b7814b04e627520d1c14b045a27520a5c14b0346386c32e41a3829605e40a58379067e0dcc12c414b941e082412e899504360c3c507820904ba26542e4825b05a20cfc1b986390d823aac3ef87af02960cf43ac8a8f04be0c8c0d18a8a84bf0cfc1b986390412172436087dd061e283c12f826105a222c445a83ff09fe2a1453190df01f2122437687350a9205a20d1c641058a27f42cf8e2503f6134414490c5015606a40d182fa864718fc2d989fc82970cfc1b9814b141d0c3e10485c9067e0dcc5498341204a1f8c37a83b9141e082412e899504370e141c48df301962522104ca0f05a20cfc1b9863904120c343ae8e750fc61b043b686c30bca2a2c2918a410ea6087a104ca0f07120e1c4a482b51329052606081e6800f001c7cd80df01d603b4187400782aa12c40a490530332066c0c18197000e142c855889f082e049408d821b041242a412cc1e700190826854841d03ce04b43cc812b10920b0403a82088437086c1b240078292096434386e1032e0664852814920a606640cd8183032e1284092850704b20c8c25886970d3606dc1af83811a7e350468b8d3719522fc4205850f01ae001c7ac4381833612840c1851b023601b417b8ab686bf146c6ca841e8647055415542f7827a0e3c01042598966223402841498332052482981d7059606ea0a4d0530752414c1c0819703a2075c0dd8125096220ac44285bf0bee164c343873b0b7e04240a48259034a26c4219817284b30b3c1c2825b06be0c8c12c81fb08ae076431d841f05ee1d443a98dcf0fba0d643b6851d0145107e0ec841d06da14721c0c1d1230102b61c08331142a130a02cc6410c96016200dc53b024a3bac00d8627015a026e04d81b282bf10940af801e856f371415b42279b8a089a095cdc5025504b66e2812c883b371489844199b8a236a010cdc5004104f66e2813c8813371443a44079b8a1ec21cccdc5073110166e284b68803371462c43ff9b8a313a1facdc513250fb66e288fc87d7371453b43e99b8a2a0a1f3cdc515210f8e6e2894687c3371450643dd9b8a29821eccdc515190f566e289dc87a7371455043d19b8a) (ReplayFast.packedGroup 6 0x389c0a480a4809f1adc0018061009e083a030c0b700c2389c00886e7128a1adc483856f012623d41d381fd0ba6250c8c38aeb0caa167c4a082b10652249a049c0b7070e194483f916b080e17840fd8dab1281019e001804e80c3004486b802f016e149c335801d0d5a02a4370838500c2019c477863905a23b7c74987dd0a223bd437388fa80cf00bc2b180b70a4e0074356825d0ca20a8c04a85e90f66144c373815d01aa1b0c32a87df0f3e1794481847901750186335802f0dc2150405490d7016e149c35b801d05aa0df4107809304ba02542f4851301f6000c380893500c20b6403340938a821adc11988f28023004433586dc8023389c32e8e270306029448882d1016e007401789490a4e3b7c3eb8dcf127623fc3cb87dd0c72024c008803f01860e142ea40c3816e007435681171ace14441108ef512bd029601780b7003a0e2c2a189070c720b446ea865902dd024e00880b7005e389c5e584070a4e02cc0ed814b07be0e2c4a0810702dd004605b801d001a06845a58e270cba02dc00e800d030606a42918e270a76024c488892f00223b7c2f285990fba005c3a9818511fd024e01780b70716150c48389270c722f040b740118c3202dc00e800d030614ec0d381a90a4624444978edf0bca1f7400b875311fe0614008809320320d3c18a80c301490616488895f05d207ec2684183806a02da0c0c66b0cca079a035c2d10c7200741c5806a804703d40114177a122192c0fd81c9059e0bca0bac2630665019635c8065065d02de71380b6806f199401b40b7880202da0afc5e5239d0576318863901a905661bc8258829f151c01741478c720dd200cc621003104be00e83508227192c10840db81b604ba027c37d009d03362ad80cc820f007455841038922041a022c103008903ce0db8824809301f402440f181e635ea075c63302b1028652380a081d3007412c40d78ce23722069c3891b3102f646b809b8636332200ac0150019015e1be809a807b124483a403785ba06c201ac01d04e5005666d8035002a0dac0c481850306359c5fe8c630dfe00dc0db81cf039a07c461c8c9307fa1b543b380f11ab100de1b58015006a060c0c480eb1bb624b47278dea806b336c0c18035006e389c01581b7030a073c01cc03917f900de631801506d600dc07482ed049a08546998cdb00aa3394332857e806f389c00e8037032602cc0978d66806f318c5fe8cdb006e34cc7138015003a01540ad81891cf6359c097816b007900de00a8ba1028e336c0c48d67006e10f4089871f0e1641dc05e8c391abe1a4c2308298806f389c00e812e806b0dac6d3401582ba00240a78bfd002a336c0098d631bb62bc406f8d5f1872034c38487050e1a1c1c387877f081a015c00480d7006a3d7c15e829508ea00dc115831f08920d7a0aec009029e2ff400a8cdb0026358c0db803903a6073c6498cb1099a05144168e97055100e601c8c38829f005466d80131ac600740cf8197030a359c6318cb11f221c8c3b285570a1e14ba00ac0151a6504ce00e8f12825f084c181852507a903b66498f8118c50386062886907ce149421340ab83021972009c0ab01da108402f801301c235dc0f340e18156038411340ab82ba04cc73d812f015617f2099c12f0266053c0558092829f04bc055814f0fb617f20a7c13303da13f410c413382663e4c09785d682671a2c09780ab0fb207b402f412f82ba1a6c0f38283215207ba055c12f029d004e009869b0d3a077c05582b3037502ae12985f68027077c00986d303ce0acc3ba81ba8027004c055813303ce053e00585fa802705747c3915d002504ce04080ab829e37c48548ed88103079c2fa40138026077c0ae84211f8a11e404081e704b204f40d08132810305748548fc48027020400981df068e06ea040c1ed002603ac32781df06960c4c18e83191db240dc15282330392176c1534013829e020400980eb0011004e0ae81ef1616053c1b58e510752389c055805f0026107a055c15d03de2c2c3ed80aa829f1a6c14190530752079a040c2bb06d6077c0a78e570d2a1a2c18c81ed02be08740c5808082bf3d2c5b083aa829f0aec0ae81ef029e0e7471383a9083d053e585815d03de13fc055c1d106d6057443883530ce2093c148808d032e02ac36682e2825704ac1b6821a816f02dc1e5412f84ae0a0c0af411d83ce00741384119803a0032074c1f9001902de7f783c9005e1adc846812f016e13c421f90d707060fb488c8334816f02dc35b8383087e00bc713854107c502de08c908d025e3fbc1e483350c6a02dc07490d706820fb4813837b0eba07ec3cd8a670b0102de846812f066a3fbc1e4802f21ae02dc1f64119a11a04bc7f783c9005e1844327864b0dc20cd407480b7074e0fb205bd0270eba1e6c6c580b7087e131c1df40bb8d6e3cfc17c811d0d5d00761b98119029e091400e8175137226dc2a189be80c3193c14083190659007600e822d00c209140a78119003a0dcc1b580d501b618c46d987d71b0a05dc4ef89cb0ca6153489e85511386259c05d802e82ef01841b980d50c6236cc3eb8d85023200741b581770346194c89e8e2d12c905de1b981af0a861514488414f868a007206dc4090a5214ac4e54061831e00741b58e5101b600741b5826704be01848298ddb03de053c0e085ef1b22061414783230419)))) (q (q (q (ReplayFast.packedGroup 6 0x3402780610061013e027824b07ce44641fa404f8682013c1f3403186060c842a083d4800b19ac37086b7091600140be809d0df60b8400182e2800b01e435b866b0dc2192c049847d01c60134001849508fa022c23f801f0bda038c2f9800d000a02340188139004a120c0c88368800b08bc24a800d04920234018813902363094012885117ae308400290dc8127022c33586e10126077411282aa8127192c26386b721ae19ac02c85f90123441c04b40598c961864263846d08d617e4112809100b2170409c8251047d01e604584c709161adc1008fc51cf607bc472807901be11ac2fc843704121702047ce27001a3fbc1f08545014501f66e6821a80c3019c1074033824a0df401991a4809f1514062404b82ba1b0a00cc36b1de5001e6bb8007230201840cd8077003219746b18c93099a03cc6314019800e09ac03081e7143619cc8c0819f0336068403b865d036e07a40f581ed018e07fc0258caf191a2e6c62f8bf91a7a02140a0810d01e60d54269841f1aaa040c027801915ad012e0db89e5009631b45ec8c47192202147b784a308221c6439184f70e621e240b4854109f5012e0db84cd01e6312c06680f718ba012c2318c5a80ef0a74030807700261324003807d036e0adc36f8c931a6606840cd825909d6318a03ec07700c2003482b81c680ef0a7403b800d056e023a03bc29d09ca07a415b8d631962324c03b84631abd012e0a290210806133c786400780c201f400384c90096024c0f38cb11926359c287809501ee079c0098d3302863d7409480850e4e2ff438d8197033a318c3778258812b079c5d08aa31e5e0a12049c29d000d012e36f829d056d001e03e800d2152018403e800d03d2024c81d8007012a026c13a85290095026e293854307f1025652c83dd0a56012e88f8028800f001c636850f02960e6400e8c891b2a0df402d858303b1001e0f580cb01be13340258463000e356c6578b9b0ab2143c1f4801d1a7a358c0f384a703fe17e2025c4d309aa32b4287814b0a8e0e64336801d0bd634e470e8d9506fa1fa402d827903b1001e00380df082e1bdc0258f928127018403e800d03d2037c647903b03d6032c04984cd09a635846ab8007082e1bdc2318c611f2608bc6ae86730c823ddc0a9871f0b1216c43d38d65081e168a049c093012a29b413a89870702365402d4095826a150c1fc801d1a7e36541be851d0ca20762049c14b130a0f741c08d9513f101f604a81b7038e0184049807d03cd025603081c701be06dc82981ef02aa3e5c370407d8136037c049905303de01f40aa80950d0a16cc2d580a10c4a025c052809f048502962728465092d028686a8a1b013f2b5c2339191078d025606f8ddb20a6025204dc0df0126414c6ed81e70bda025687d8fe881270034047c08f196206f4649408f83861454658406da2e21972023c37900861b9c35d81f70155010e116826706f23a041bc80e90086452c1338e430801010e08e83b7066e0d141bc83410086079c036837904ce023c69a815b008d023e0c48d9080db04741db83d1068a0cdc1bc8e27067e15041fc81e700860d04676837904ce097c35d82dd1c8638b46d282851b52025c25c819301360282021c523037e04f2016c53b01660a34036826504d23e9408d82fb036606d40b58fc6804b00b4012800d08fe11f43ba8043010707c46418f8118a100ae8b1806b0759009623f847d043206dc016833d063a1b745788025017a23041cd80c9055a029c19985f7005623a419d402d8bda023c23c85f308fa11fc0f386b70db642a418c8f7f04323fbc1d3800d15e2038c241802d032206340ca823b0106027c19981050c2e15ea041cc250906063460384790322092428f90dd048211f484d827b07f636c41e080211842102c2ca80dc805b00342418c771c4e10740958105005600b4041909b07f62a8c2558c2501b614ac292836d07c1020e144864b0ead018613781e30019017e1e88545067d00be1d08a7e8023132c64b400d816e007402f800d02b23fbc006c02f0022017c48f800d120202dc030859f0106024c48a83170a82246c078891681270044006890100be247c1a080b70916024c09987dd0f361a0450f84ef0caa3f7c435408380c2167c008800d1202017c48f80b70436179415884530cae1954277891510d6122c7ef4061802200bc0418923001a240402f891f068202dc0ae801d00c21f743a9879b1b1624540bb891b15d645da049c0b70a46149c83d891680c3004402f891f016e00743b68f131236365c202405fa11a018402f8083802200bc713808280c30b740bc84990cb9017e017801112460b740bc84990af100360178011045a018402f892303ce00342a38914801b08b40068011016e113c1c189170a4e2f2a030c011045a017c491800d029e121c48a405f846a00bc008822d122a083c246805e801b02dc00e802f001a018411a802f0022248c29a80838a86245a030c535002202dc00e802f001a245402fc541122d00361bb800d06ee0b5c35d81250106013c12c866b054a08c424e8a9e809f1b9c13581f48023013c0088e2703ce01840178093000211f423f85ed00be13fc30940938a6e00ba030c011009e079c0178e2700c2024c2cc8536812700bc05b89490a4e007416782df05c20b544888edf0fae373c49d88ff04c606e2030c011009e) (ReplayFast.packedGroup 6 0xc19f405980060cda024c0031439011600189a0806f000c4f1403183d607b404d4013800606dc0f38be703d606840c4819b04b22f7c5ea801317b62c1417382ed05e200da009c0f503d606dc0ea81d317fa2f4c510835702ce1cd438e900917de004c18f8c0317d6043c14d82e7041600c201bcbe909c22fba00ac187002900be024801e805700dc3398059005e0194015403780b2000c006803707a2079c713865d150a131c0228029027a179409180431431011629d91971102469c12a84d6806f031401b80450c62016c00680fd0722389c2638a7f025e041c2f2807514f9016e0018045003a096401b81e7005606dc6ff8d9f050e0e9409d838b00ee06340764045806e00ac04c800300f900de01b804480b30ad4015404584ea389c1cc4037800600ac00e8259008a16a401b81a1032a032c0f2403780060114062801d006e00a46c687d71b9e1794318865303ce00ac6ff805b071601ac8dd80cb03b21734182835d02c6015c76b8491091e018a02bc7c71f260782022c175005500de001801d04b214ec01b8d7f03223bb201bc02b226e16a2015c02b1b7a015c0018037008a266402c807f00da259c00e837d01820962036c003133e160c263898680b3452c01540458056011402c914b00fd01660018045006e267c036800d0722041c4cb86590bce00741cb805880db000c022899f0cb200dc00e8e1b0062428c30381071c6e265c0a3805992ce0df44268258808b00ac0228d9f00af00ac01b801d008a00341c680032282457404783ab199501160158dbd0056000c29a848d00d900de02280a3008600ac0228037014501160158535075a015c06280450931015e001825d06aa0f441c78653226a1fa46d0805700f100ae001809703ce031402390a300560f4405183ad0ca617ac8a9825d0fda1fac3f48df90f36368403c837d017204945008229067a3ca430583d30b3e19bc184402b8006011c8518097018a18c400e82590056267c50c837d13be0b44813907f0ca21d742f08523027a1d4c10f8a9c8057000c04b801d04b2031402390a30ca60074318837d00b238442f5807f0056259a02cc01d0bca17840148973142200ac4eb40338066016204dc76303fe042a04bc0970ce60dfc01740978ce600bc04d8097008e016a04bc673005e026c04b866d0b0e0e042f28523013b447c014409b800603044ef8003008e28641e882b51b9a267c851813d0ca100be0178094812f0fa42a68274812b000c32e402f800600340628641091616bc0bc80c1083a00bc50c83d1150a277c1688fd50c721d7c3ae8e750f5e1d4c3f1815f005214ec0898f1f1cfe2a7408483cf0bc215d40b682f4805f003404a802f0aa20fa204ac551139500be31c800d02f2025401481130aa2000c5028a7d0716041c0174095800600342f280fd025e00ba049c5e50a56177a048c48105c9011e133837904be010c70d804701cd023e21a890a80fb389c008407987aa0c34051407592e600a2030c05b0b0e2612020c98f0a7e21aa019ce1b04f900c670d807e802f1ab431c82d1002e163c4c54029806600a41a490a9006600a4018834880530104014914b04350106001803314962904020804f8a8a0032020c041005301840068029000600cc525804f053e1504520402980520184006837f009d01860018061005200cc2a48a4a80c3000c01980610b862902030c00300661514525404f800600cc52a804f001a017c4df834101a1017e0018060809f000c0198a55003a013c1c3814d05b626fa027c0030066260c5258003006602640278a4102e2017c291903a80bf000c0198a550052007412c81330fba1e6c6c5837d137d013e04c85410051000e85480028067013c02f83790066011c08c405f9c36013a02cc3910019013e10d838b00b200a4338821b009e017c0628075098e291203ac48b006638dc3f687eb0fd239cc3cd827901d626e405c8a4280bf013c02c8029043600cc36985430a960034263805f1c6e1fa413c8d9f136e01861be80e8809f0164014804f0a960dfc006405f9b3e28ea027c0590052086c01984c7148a38dc3f48279009d01662a685471c4e28da027c0c1137100ce1d980330a960032020ce1b043500ce01980290a8e0eca019c3b30da6253c02082c1006619645f981ac8067253c10d80330256084c150809905250106019821300ea086a019c0570446150c1d94021855617e2008c00d0802017a002c011192a13346b640039aee423401880031c4e0e141d3839f00420014006801d0066012c3f180410dea0ee4067854106160d044d540418a8a01044c8839301a901062a2801d02661f8c37a80d304c10016010908d00620e7c0018e27003a003406281330fae1f8c37a80050082034c01989ca800b00145024021a11a00c41d3839f0006389c02c8523001a447c0108419009e45342f28a370a9e00a202cc39f0a5601f41d380031c4e148c88f802101c24464027c0db00670b5401940058a9e27ea001c01d0d6e37c40018e2720ba0e9c263848b00f2001402780e303ba23942fc81c50c960242027c6b70cd64174045848b073e003411282ab009e06540d384830d9a027425584b500b2168424a845f01b1013e35b800d18ee03fc5264031a11a435c0478e270d6e0034018838300c2013c2a2830280c3003402783d48063023c86b8e270d6e)) (q (ReplayFast.packedGroup 6 0x13bc2ad84f3002200241ad8017032a06a40098c51194a00560428022801300140158673017e152c0068001005214ac329859f0126156c00885f1001200642a181a1076200da008c9d9034235c2000c88108f223348c88001094d001600a8011000a0054010802b005e253c04c84c70a860c0c1f083f507b20db41da40319b9a00a2003c5470055001600a802b00420c44002864f05aa2d2c1424005802a004400a8005004200ac2a18031000e00de6b381d103aa075c6598c991882151c8c1805d040900c6010838507163b941f0402f802a00ac1888020802b008435c84351b7a4604006914b07220054197807c802b005466d40198c6203bc6c6400f8182003c01580bb0b661a642de85bf0bde00bc01b80210176149c00e80190d861f5c6e7804700921514813800d008a07c485983a5027e06a401d402f804200ac293868d0d2e17bc2f6859f0d7e3aa41e781fb005e04840ff802f023602bc039828b034e08f424784bc805f130c05184be801f03042cf85b30b56003c016c5430055003e023800f071600cc1438110801f011c015802703560f6418183e10bce19641eb8e370f8218ec1b682d10542178c2e585cf0fd23a0c1e180f90f2a36842bb83590112003a013c02d004e38dc08385c90fd2273453a8a06805b00744e78a8710d617842a5858300820d8400640278cb2179c00e8e11020e3c8a005c53b00150086010806b1c4e016c2a0802a8043011c03285c300b600841738383024a0b5401381b702ca030404f8b4b16320acc6ed81871bd5009e264800d06fe04ec04f85d88043122c023806500b20084006837f0132131c06b8075013e01b4045806309fa1954085859f02a100862e1805b0a8a00aa00dc47d0b6a020200cc6370c7200da003c523000e0272005c0b306fa193c0928237005a024402a801a800f0df4291843d024a37ec09280b906fa193c04f8b9f0d960bf4262862500cd0016010800703ae07540c481eb013e0c1446680a30016015c00281ca800f00f40c481a1033e00ac0f581b70a76028c0058021013e02fc01390ab08fa00141f28039000e0abc00c4027804214ec04f803d0146002c01581eb004e2ae401783050196001a017c1eb0395009e2eb850a8043066c0d08dfb0146009c50d850703d607b40ff80210a76028c0138a1b005e0b3c277803d001606840cf8523005611c42af87a31b42429401580ab016e24ec054402f8146009c50d86410342067c01780310d0e17cc062402f80560004332817c804f07ac0f681ff014600ac254802f03e2106c00085f5023e43ec01385f8805f0d3425481eb03da19040ff89fc8017066c0f681eb001607fc32084ff20320b4c3069091123a093c17f400b833606840cf81ed03d6027c017800b009a05fc27183f1021501360f584fd0215002e0f581ed009a125426380510016030c604405183da07ac261817f1546138c09b899b00a1013615c8df4805f027c25484b5009a0ae40178581049a17da026c3c509ca0f94182804c80a308f4147403d83423942013c05502b639ec2f9802b0d221a24000817d05be009c17080c700a603940b9402780aa17cc0be82df05c206e418083ef047900961a7834d0a76009400f83db234d009629d80b11dd9001e05583870151001623e81f103d611fc0028641053a07fc003802503ae00f47df86a5057e286c330811b15ae0142003c1eb00dd00160f584792302027c03881e9000e032c23180bd09ca001403d8027007a11f423f87610b36027c01582c9007e297203dc071060e01ea038c1eb08fa11fc01281d7010e0ae43228083009a066c0384087813e07ac23e810a810711f40f5847f0572013401e84be80f711f40f5847f114a009e0f4846309ca027c002830b230211e400380cb017a00f40134051809a11bc1038052807b11f40288181015a00f4256819b002e0484085403d80a2060423e847f036e020c01e86650cde19c40c086210c22028c44284c315ae0014185807b140209b40d08cee80f701ec0c0808703c60cc40d0819f048e07ca043c66f0ce22b5c03d8621036e0cac085808704a2075c177405188fa460402881e103d207ac0d0819b033e07c401e8115014a027c155810b0187094414840a5804a28041ce80a30a4600ac23e847f08e2190414e832503fe1a943e885f309de12a42af80a50f46117c6d080c3018b20ac0be40c3870a00ac31382cf034a096c05b83590151029611c8127058d0146051847f018e118423180ad014a027c2f6864113fa12b42548051007a0f34163817311c102962318dbb015a460405240ad88fa00940f181a1033e164c0f840a588c6118406380a308fe0c9405284ab095242ac1e68b4b0201029623f832508c6001418580a50336005c67740a5864a0c2c05181b7015a20945868c870aca0d0405240ad81462bec6288c5518ca15940f581a103ae19e405280ad02ad005e015835b034e11fc21182030be2137a001c003002d020600180808023000c00840bf8006096205ec00305ed02ee001814a816f000c20f40b5800602d2055c003026902a6001851c814f000c09640a580060762051c00304d502860018456813f000c0f3409b8006280a04bc003131501fe00189c880fb000c1d540798006269203bc003144901d600183b680db000c05f406b80060fe2032c00306cd018e001836280b7) (ReplayFast.packedGroup 4 0x2fc2fb859f0bf611c400980150c62374c3f086f30a5619dc2af4015801a18c40148dd30fba1e6c5b682b100fe151404780ba80270014318802b001200442fb859f110200a46e987dd0f362db40008dbd0176005409881eb0ac2004c33e4015800a00ac0048011110200a43188dd30bf611c40008dbd0176085c2fb859f0fba1e6c5b687e10de614ac23e8b9f003e023400a85610cf900561a0855f00fe13bc3388068802319cc0008009014e02fc002802b173e0aec13b82c505960ccc05d85271e261f8c37a8017002a007c00d847d07e6020460485410e9e3f5c03f83410021005e2938f130fc61bd405a83ba802b000400480a7000a00ac33980bf04ee0ccc05d85271e261f8c37a82c5057604c40f585410026022c0084013867a0d040b0807e8023025c193809a801319cc02f80048003001400e8673000a00ac05f854b0a86151c0068001232e00a42958009033206740c381a118ce3014659808501ea05a439a87370e521c543e1904d1932074c6204009800a00ac0009197005214ac676802b0ce600048cb854b001a151c2a180bf032a069c0d48009000a18c401580291ba61f84379852b0ce6004c2af8ceb088e12a46714009805613cc6528be7002a3142000c02b0a9600342a385430ce602fc32980050b3e0004014852b0126))) (q (q (ReplayFast.packedGroup 3 0x14ac00e8f050a821f742f2803f0042030415a800300fd0026002800106fe027a002c02b1c4e013c05d4001800214d4008802b000a0004004843523020a5c0bd80b500fa359a008c17500010026291852b013900061d180130022011c00080050056007415a85430012264450583650fad004e0088047000a007401580010176149c1d18035009639bc03b80d5056a409c03c4011805600342a585450175002600e88d9006100063398043000219cc00286310056002405380bf002222042fb80290b3e374c3ee879b16da004c00680150ac202ec00b808f00fe034404d40178ce600040158005002222040148009014e) (ReplayFast.packedGroup 2 0x247e7802b001e004400a80130eb2002c01340158b0e151c4fc40139c4e02ac01540118002027c7e78e270bc20282007c001013e389c007864113fa141c284800300660abc3574009805a000a002ce27000600ac1c580a88007000404f802b1b9a00a471380bb0a820014004800304fe026a001c0210056)) (q (ReplayFast.packedGroup 1 0x16001802b1c4e0c4402380050056002c014852b003a3c143eb8d850bca00247138003000e38dc04a836100c1002e000809f004a000404f80031c4e) (ReplayFast.packedGroup 0 0x1013e000c006837f0009000e015854b0005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26737 : (runProg 6 (evenMask 217) (s26737,get4 s26737 0) p26737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h47 h64 h78 h86 h91 h96 h103 h106 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26737 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4096 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z887 u22 22),Z5557,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1825 4),(R Z6873 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z174 68),(R Z4486 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1113 86),(R Z5820 u112 112),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u120 Z2068 120),(R Z7200 u16 16),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z428 65),Z4938,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1326,Z6194,Z1326,Z1326⟩,⟨(R u106 Z2272 106),Z7567,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3357⟩,⟨⟨Z651,Z5256,Z651,Z651⟩,⟨(R u78 Z1545 78),Z6534,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R Z2608 u118 118),Z3675⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4222,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z945 91),Z5579,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1862 68),(R Z6938 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4620,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1153,(R Z5845 u112 112),Z1153,Z1153⟩,⟨(R u106 Z2166 106),(R Z7300 u16 16),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3100⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4977,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1377 91),(R Z6302 u16 16),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2347 u111 111),(R Z7666 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3418⟩,⟨⟨(R u78 Z694 78),Z5302,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1593,(R Z6600 u64 64),Z1593,Z1593⟩,Z2668,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4284,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z5686,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1929,(R Z7033 u64 64),Z1929,Z1929⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u103 Z316 103),(R Z4662 u112 112),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R (R Z1205 u22 22) u56 56),Z5978,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R u106 Z2185 106),(R Z7436 u16 16),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z548 4),Z5030,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1407 32),(R Z6334 u16 16),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u47 Z2402 47),Z7739,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3498⟩,⟨⟨(R u47 Z720 47),Z5382,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u1 Z1663 1),(R Z6672 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2716,Z3823⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4392,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),Z5794,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2007 103),Z7141,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z366 68),Z4708,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6094,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2235,(R Z7466 u16 16),Z2235,Z2235⟩,(R (R Z3263 u111 111) u119 119)⟩,⟨⟨Z595,Z5056,Z595,Z595⟩,⟨Z1495,(R Z6400 u64 64),Z1495,Z1495⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7787,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3595⟩,⟨⟨(R Z753 u111 111),Z5406,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1761,(R Z6781 u16 16),Z1761,Z1761⟩,(R u53 Z2758 53),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4112,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z895 86),Z5561,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1833 4),(R Z6900 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z192 1),Z4496,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R u86 Z1124 86) u118 118),Z5826,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u57 Z2097 57),Z7248,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3085⟩,⟨⟨Z440,(R Z4945 u112 112),Z440,Z440⟩,⟨Z1336,Z6214,Z1336,Z1336⟩,⟨(R u106 Z2284 106),(R Z7587 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3375⟩,⟨⟨(R u78 Z682 78),Z5282,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1556 32),Z6550,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2613,Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4234,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),Z5672,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1879 53),(R (R Z6945 u16 16) u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u86 Z257 86),Z4632,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1161,(R Z5852 u112 112),Z1161,Z1161⟩,⟨(R u106 Z2173 106),Z7353,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3104⟩,⟨⟨Z515,(R Z4995 u112 112),Z515,Z515⟩,⟨(R u91 Z1384 91),(R Z6310 u16 16),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2356,(R Z7684 u64 64),Z2356,Z2356⟩,Z3425⟩,⟨⟨(R u78 Z698 78),Z5328,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1598 91),Z6610,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2694,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4294,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5691 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1939,(R Z7052 u64 64),Z1939,Z1939⟩,(R u121 Z2979 121)⟩,⟨⟨(R u103 Z323 103),(R Z4670 u112 112),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u120 Z1218 120),Z6006,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2189,(R (R Z7443 u16 16) u64 64),Z2189,Z2189⟩,Z3200⟩,⟨⟨(R u4 Z561 4),Z5035,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1423 91),(R (R Z6346 u16 16) u64 64),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2408 47),(R Z7753 u64 64),(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3506⟩,⟨⟨(R u47 Z724 47),Z5389,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u65 Z1700 65),Z6694,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2725 53),Z3841⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4402,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5799 u112 112),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R (R u103 Z2026 103) u119 119),(R Z7172 u64 64),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z373 68),Z4728,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1296,(R Z6112 u16 16),Z1296,Z1296⟩,⟨Z2239,(R (R Z7478 u16 16) u64 64),Z2239,Z2239⟩,(R u120 Z3301 120)⟩,⟨⟨(R Z621 u14 14),Z5223,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1499,Z6442,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7807 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3615⟩,⟨⟨(R Z757 u111 111),Z5416,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1788 u39 39),(R Z6805 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u53 Z2819 53),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4120,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u86 Z903 86),(R Z5566 u112 112),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1838 4),(R Z6916 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z208 65),Z4510,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R u86 Z1128 86) u118 118),Z5835,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7263,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3091⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4951,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1340,(R Z6236 u16 16),Z1340,Z1340⟩,⟨(R u47 Z2308 47),(R Z7629 u64 64),(R u47 Z2308 47),(R u47 Z2308 47)⟩,Z3384⟩,⟨⟨(R u78 Z686 78),Z5289,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1563 32),Z6564,(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2647,Z3727⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4248,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),Z5677,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),(R Z6991 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z269 78),Z4645,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1177 u119 119),Z5867,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u106 Z2177 106),(R Z7369 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u91 Z525 91),Z5021,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1388 91),(R Z6318 u16 16),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2379 106),Z7697,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3441⟩,⟨⟨(R u78 Z702 78),Z5334,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1611 32),(R Z6628 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2701,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4306,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),Z5700,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,(R (R Z7081 u16 16) u64 64),Z1963,Z1963⟩,Z2999⟩,⟨⟨(R u4 Z335 4),Z4683,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z6034,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2200 47),(R Z7449 u16 16),(R u47 Z2200 47),(R u47 Z2200 47)⟩,(R Z3209 u118 118)⟩,⟨⟨(R u68 Z580 68),(R Z5040 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1436,Z6358,Z1436,Z1436⟩,⟨(R u47 Z2417 47),(R Z7765 u64 64),(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3563⟩,⟨⟨Z734,Z5394,Z734,Z734⟩,⟨(R Z1734 u42 42),(R Z6716 u16 16),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2735 53),Z3861⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4414,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),Z5806,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,(R Z7189 u16 16),Z2030,Z2030⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z387,Z4923,Z387,Z387⟩,⟨Z1305,Z6138,Z1305,Z1305⟩,⟨Z2248,Z7501,Z2248,Z2248⟩,Z3331⟩,⟨⟨(R u78 Z629 78),Z5229,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1507,Z6462,Z1507,Z1507⟩,⟨Z2579,(R Z7839 u64 64),Z2579,Z2579⟩,Z3633⟩,⟨⟨(R u1 Z814 1),(R Z5525 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1796 103),Z6839,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u120 Z2904 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4200,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u27 27),(R Z5571 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1854 68),(R Z6933 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z218 65),Z4612,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1137,(R Z5840 u112 112),Z1137,Z1137⟩,⟨(R u121 Z2126 121),(R Z7289 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3096⟩,⟨⟨(R u78 Z472 78),(R Z4972 u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1372 91),(R Z6292 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2342 u111 111),Z7648,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3412⟩,⟨⟨(R u78 Z690 78),(R Z5293 u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1573,Z6580,Z1573,Z1573⟩,(R Z2661 u119 119),Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4260,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),Z5681,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),(R Z7008 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z303 u39 39),(R Z4650 u112 112),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R Z1181 u119 119),Z5966,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u106 Z2181 106),(R (R Z7422 u16 16) u64 64),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u91 Z535 91),Z5026,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1392 91),(R Z6326 u16 16),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2391 106),Z7734,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3488⟩,⟨⟨Z716,(R Z5356 u112 112),Z716,Z716⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z6656,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,Z2706,Z3794⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4374,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1018,(R Z5789 u112 112),Z1018,Z1018⟩,⟨(R Z1974 u118 118),Z7137,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z347 4),Z4692,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z6050,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,(R Z7457 u16 16),Z2219,Z2219⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z587 68),Z5049,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1469,Z6374,Z1469,Z1469⟩,⟨(R u47 Z2456 47),(R Z7781 u64 64),(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3589⟩,⟨⟨Z742,(R Z5398 u112 112),Z742,Z742⟩,⟨(R u106 Z1746 106),Z6755,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u117 Z2749 117),Z3874⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4478,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1105 86),Z5815,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z7193 u16 16),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,Z3072⟩,⟨⟨(R u1 Z405 1),Z4932,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1315,(R Z6166 u64 64),Z1315,Z1315⟩,⟨Z2267,Z7522,Z2267,Z2267⟩,Z3351⟩,⟨⟨(R u78 Z634 78),Z5234,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6514,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,Z2585,Z3644⟩,⟨⟨Z859,Z5551,Z859,Z859⟩,⟨(R u103 Z1808 103),Z6851,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u120 (R (R Z2908 u118 118) u119 119) 120),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4098,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z888,Z5558,Z888,Z888⟩,⟨(R u4 Z1827 4),(R Z6877 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z176 1),(R Z4488 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1114 86),(R Z5821 u112 112),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u120 Z2072 120),(R (R Z7201 u16 16) u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u65 Z430 65),Z4940,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,Z6202,Z1328,Z1328⟩,⟨Z2276,Z7576,Z2276,Z2276⟩,Z3359⟩,⟨⟨(R u78 Z679 78),Z5257,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6538,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,(R Z2609 u118 118),Z3677⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4224,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z948 91),Z5580,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1863 68),(R Z6939 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z250 u14 14),(R Z4624 u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1154,(R Z5846 u112 112),Z1154,Z1154⟩,⟨(R u106 Z2167 106),(R Z7305 u16 16),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3101⟩,⟨⟨(R u106 Z482 106),Z4978,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1378 91),(R Z6304 u16 16),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,(R Z7672 u64 64),Z2348,Z2348⟩,Z3420⟩,⟨⟨(R u78 Z695 78),Z5306,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1595,Z6602,Z1595,Z1595⟩,(R Z2691 u56 56),Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4288 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R Z5687 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1931,(R Z7036 u64 64),Z1931,Z1931⟩,(R u121 Z2976 121)⟩,⟨⟨(R u103 Z317 103),(R Z4664 u112 112),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u86 Z1211 86),Z5986,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u106 Z2186 106),(R Z7438 u16 16),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u4 Z554 4),Z5031,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1413 32),(R Z6336 u16 16),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u47 Z2404 47),(R Z7740 u64 64),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3500⟩,⟨⟨(R u47 Z721 47),(R Z5383 u112 112),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u1 Z1674 1),Z6682,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u53 Z2721 53),Z3830⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4396 u112 112),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5795,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u103 Z2010 103),(R Z7144 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z367 68),Z4722,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R Z6098 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2236 u111 111),(R (R Z7467 u16 16) u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3291⟩,⟨⟨Z599,Z5194,Z599,Z599⟩,⟨Z1496,Z6412,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7790 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3596⟩,⟨⟨(R Z754 u111 111),Z5407,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1765,(R Z6782 u16 16),Z1765,Z1765⟩,(R u53 Z2759 53),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4114,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z897 86),Z5563,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1834 4),Z6901,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z202 65),Z4502,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R u86 Z1125 86) u118 118),Z5827,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7256 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3088⟩,⟨⟨(R Z461 u14 14),Z4947,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1337,Z6226,Z1337,Z1337⟩,⟨(R Z2293 u112 112),Z7593,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3376⟩,⟨⟨(R u78 Z683 78),Z5284,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1557 32),Z6552,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2623,Z3719⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4242,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z961 91),(R Z5673 u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6958 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4640,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1163,Z5856,Z1163,Z1163⟩,⟨(R u106 Z2174 106),(R Z7361 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3105⟩,⟨⟨(R Z517 u27 27),Z4999,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1385 91),(R Z6312 u16 16),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2362,Z7688,Z2362,Z2362⟩,Z3427⟩,⟨⟨(R u78 Z699 78),Z5331,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1603 u96 96),Z6614,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u120 Z2697 120),Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4296,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5692 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,Z7059,Z1942,Z1942⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u103 Z327 103),(R Z4672 u112 112),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨(R u120 (R u86 Z1221 86) 120),Z6022,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨(R u47 Z2194 47),(R Z7444 u16 16),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R Z3205 u118 118)⟩,⟨⟨(R u4 Z566 4),(R Z5036 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1424 91),(R (R Z6348 u16 16) u64 64),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2411 47),Z7755,(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3538⟩,⟨⟨(R u47 Z725 47),(R Z5390 u112 112),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u65 Z1703 65),(R Z6700 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2726 53),Z3854⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4404,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R Z5800 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R (R u103 Z2027 103) u111 111) u119 119),(R Z7173 u16 16),(R (R (R u103 Z2027 103) u111 111) u119 119),(R (R (R u103 Z2027 103) u111 111) u119 119)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u68 Z377 68),Z4730,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1299,Z6114,Z1299,Z1299⟩,⟨(R Z2240 u111 111),(R (R Z7482 u16 16) u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u78 Z626 78),Z5226,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1500,(R Z6446 u64 64),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7814 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3616⟩,⟨⟨(R u78 Z785 78),Z5417,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1789,(R Z6817 u64 64),Z1789,Z1789⟩,(R u53 Z2821 53),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4190,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z908 86),(R Z5567 u112 112),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1848 68),(R Z6917 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z212 65),Z4592,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1129,Z5836,Z1129,Z1129⟩,⟨(R u121 Z2121 121),(R Z7264 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3093⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4967,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1368 91),Z6262,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u47 Z2310 47),Z7641,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3385⟩,⟨⟨(R u78 Z687 78),Z5290,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1567,(R Z6566 u64 64),Z1567,Z1567⟩,Z2649,Z3729⟩⟩,⟨⟨⟨Z35,Z4250,Z35,Z35⟩,⟨(R u4 Z976 4),Z5678,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6997,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4646,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R Z1178 u119 119),Z5868,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u106 Z2178 106),(R Z7394 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u91 Z529 91),(R Z5022 u112 112),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1389 91),(R Z6319 u16 16),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2380 106),(R Z7704 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3443⟩,⟨⟨(R u78 Z703 78),Z5339,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1617 32),Z6634,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u120 Z2703 120),Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4308,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),Z5705,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,(R Z7117 u64 64),Z1968,Z1968⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z340 4),Z4686,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1253 57),Z6038,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u47 Z2207 47),(R (R Z7452 u16 16) u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3211⟩,⟨⟨(R u68 Z581 68),(R Z5041 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1446 u96 96),Z6362,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 Z2420 47),(R Z7768 u64 64),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3566⟩,⟨⟨Z736,Z5395,Z736,Z736⟩,⟨(R Z1738 u42 42),(R Z6730 u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u53 Z2736 53),Z3866⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4416,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),Z5808,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2052 u39 39),(R Z7190 u16 16),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3052⟩,⟨⟨(R u1 Z389 1),Z4928,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1310,Z6140,Z1310,Z1310⟩,⟨Z2261,Z7510,Z2261,Z2261⟩,Z3337⟩,⟨⟨(R u78 Z631 78),Z5230,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1513 32),(R Z6492 u64 64),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2580,(R Z7845 u64 64),Z2580,Z2580⟩,Z3635⟩,⟨⟨(R u65 Z840 65),Z5527,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1797 103),Z6842,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u120 Z2905 120),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4206,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,Z5575,Z940,Z940⟩,⟨(R u68 Z1857 68),(R Z6934 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z219 65),Z4614,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1146,(R Z5841 u112 112),Z1146,Z1146⟩,⟨(R u121 Z2128 121),(R Z7294 u16 16),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3097⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4973,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1373 91),(R Z6294 u16 16),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2344 u111 111),(R Z7651 u64 64),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3413⟩,⟨⟨(R u78 Z691 78),(R Z5295 u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u91 Z1590 91),Z6584,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2662 u119 119),Z3749⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4266,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),Z5682,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),(R Z7015 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z304 u39 39),(R Z4652 u112 112),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1182,(R Z5970 u16 16),Z1182,Z1182⟩,⟨(R u106 Z2182 106),(R Z7430 u16 16),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u91 Z538 91),Z5027,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1393 91),(R Z6328 u16 16),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7735,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3489⟩,⟨⟨Z717,Z5357,Z717,Z717⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z6660,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,Z2707,Z3797⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4376,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1023,Z5790,Z1023,Z1023⟩,⟨(R Z1975 u118 118),Z7138,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z353 4),Z4702,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),Z6070,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,(R (R Z7460 u16 16) u64 64),Z2224,Z2224⟩,Z3244⟩,⟨⟨(R u68 Z589 68),Z5050,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1470,Z6380,Z1470,Z1470⟩,⟨(R u47 Z2459 47),Z7782,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3591⟩,⟨⟨Z743,(R Z5400 u112 112),Z743,Z743⟩,⟨(R u106 Z1749 106),(R Z6763 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 Z2750 117),Z3875⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4480,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1107 86),Z5816,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u103 Z2060 103),(R Z7194 u16 16),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z415 65),Z4934,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,(R Z6168 u64 64),Z1316,Z1316⟩,⟨(R Z2268 u42 42),Z7527,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3352⟩,⟨⟨(R u78 Z635 78),Z5249,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1536 78),Z6526,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2601,Z3645⟩,⟨⟨Z864,(R Z5552 u112 112),Z864,Z864⟩,⟨Z1815,Z6852,Z1815,Z1815⟩,(R u120 (R (R Z2909 u118 118) u119 119) 120),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4102,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u86 Z891 86),(R Z5559 u112 112),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1828 4),(R Z6880 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u1 Z180 1),Z4490,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1116 86),(R Z5822 u112 112),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2083,(R Z7237 u64 64),Z2083,Z2083⟩,Z3083⟩,⟨⟨(R u65 Z431 65),Z4943,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1331,Z6206,Z1331,Z1331⟩,⟨Z2278,(R Z7577 u64 64),Z2278,Z2278⟩,Z3372⟩,⟨⟨(R u78 Z680 78),Z5277,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,Z6544,Z1553,Z1553⟩,Z2610,Z3690⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4226 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z952 91),Z5585,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1864 68),(R Z6942 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4626,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1158,(R Z5850 u112 112),Z1158,Z1158⟩,⟨(R u106 Z2169 106),(R (R Z7306 u16 16) u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3102⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4993,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1379 91),(R Z6306 u16 16),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2350,(R Z7677 u64 64),Z2350,Z2350⟩,Z3422⟩,⟨⟨(R u78 Z696 78),Z5311,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u91 Z1596 91),Z6606,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2692 u56 56),Z3762⟩⟩,⟨⟨⟨Z88,Z4290,Z88,Z88⟩,⟨(R u68 Z999 68),(R Z5688 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1935,(R Z7038 u16 16),Z1935,Z1935⟩,(R u121 Z2977 121)⟩,⟨⟨Z321,(R Z4666 u112 112),Z321,Z321⟩,⟨(R u120 (R u86 Z1212 86) 120),Z5998,(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨(R u106 Z2187 106),(R Z7440 u16 16),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z555 4),Z5033,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1418 u27 27),(R Z6342 u16 16),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 Z2405 47),Z7744,(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3501⟩,⟨⟨Z722,Z5387,Z722,Z722⟩,⟨(R u65 Z1689 65),(R Z6686 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2722 53),Z3833⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4398,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5796 u112 112),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u103 Z2016 103),(R Z7166 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u68 Z371 68),Z4726,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R Z6100 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2237 u111 111),(R Z7472 u16 16),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u120 Z3292 120)⟩,⟨⟨Z615,Z5200,Z615,Z615⟩,⟨Z1497,Z6418,Z1497,Z1497⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7792,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3613⟩,⟨⟨(R Z755 u111 111),Z5411,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1773,(R Z6784 u16 16),Z1773,Z1773⟩,(R u53 Z2761 53),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4116,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,Z5564,Z899,Z899⟩,⟨(R u4 Z1836 4),(R Z6902 u16 16),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z206 65),Z4506,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R u86 Z1126 86) u118 118),Z5830,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7260,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3089⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4949,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1338,(R Z6232 u64 64),Z1338,Z1338⟩,⟨Z2295,(R Z7596 u64 64),Z2295,Z2295⟩,Z3380⟩,⟨⟨(R u78 Z684 78),(R Z5285 u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1561 32),Z6556,(R u32 Z1561 32),(R u32 Z1561 32)⟩,Z2634,Z3725⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4243,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,Z5674,Z966,Z966⟩,⟨(R u117 Z1903 117),(R Z6970 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z263 78),Z4642,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1169,Z5861,Z1169,Z1169⟩,⟨(R u106 Z2175 106),Z7363,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z519 u27 27),Z5000,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1386 91),(R Z6314 u16 16),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2370 u14 14) u42 42),Z7693,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,Z3428⟩,⟨⟨(R u78 Z700 78),Z5332,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1607 32),Z6622,(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u120 Z2698 120),Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4302,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),Z5695,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1945,(R Z7071 u16 16),Z1945,Z1945⟩,(R u121 Z2981 121)⟩,⟨⟨Z328,Z4674,Z328,Z328⟩,⟨(R u120 (R u86 Z1224 86) 120),(R Z6028 u64 64),(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨(R u47 Z2196 47),(R Z7447 u16 16),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R Z3206 u118 118)⟩,⟨⟨(R u68 Z574 68),(R Z5037 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1429 91),Z6350,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u47 Z2413 47),(R Z7758 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3540⟩,⟨⟨Z732,Z5391,Z732,Z732⟩,⟨Z1706,(R Z6710 u64 64),Z1706,Z1706⟩,(R u53 Z2729 53),Z3859⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4410,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R Z5801 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R (R u103 Z2028 103) u111 111) u119 119),Z7179,(R (R (R u103 Z2028 103) u111 111) u119 119),(R (R (R u103 Z2028 103) u111 111) u119 119)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z378 68),Z4732,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1300,Z6126,Z1300,Z1300⟩,⟨(R Z2241 u111 111),(R (R Z7485 u16 16) u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3321⟩,⟨⟨(R u78 Z627 78),Z5227,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1501 32),(R Z6448 u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2560,(R Z7826 u64 64),Z2560,Z2560⟩,Z3619⟩,⟨⟨(R u78 Z786 78),Z5523,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1790 u39 39),(R Z6828 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u120 Z2902 120),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4192,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z914,(R Z5569 u112 112),Z914,Z914⟩,⟨(R u68 Z1851 68),Z6923,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z213 65),(R Z4596 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1134,Z5837,Z1134,Z1134⟩,⟨(R u121 Z2123 121),(R Z7277 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3094⟩,⟨⟨Z469,Z4970,Z469,Z469⟩,⟨(R u91 Z1369 91),Z6266,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2320,(R Z7642 u64 64),Z2320,Z2320⟩,Z3386⟩,⟨⟨(R u78 Z688 78),Z5291,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1568,(R Z6568 u64 64),Z1568,Z1568⟩,Z2659,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4252,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),Z5679,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z7000 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u57 Z2950 57)⟩,⟨⟨Z281,Z4647,Z281,Z281⟩,⟨(R Z1179 u119 119),Z5872,(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R u106 Z2179 106),(R Z7400 u16 16),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u91 Z531 91),Z5023,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1390 91),(R Z6320 u16 16),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7729 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3445⟩,⟨⟨(R u78 Z704 78),Z5354,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z6650 u64 64),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,(R u120 Z2704 120),Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4310,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),Z5706,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1971 u118 118),(R Z7127 u64 64),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z341 4),Z4688,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6042 u16 16),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u47 Z2208 47),(R Z7453 u16 16),(R u47 Z2208 47),(R u47 Z2208 47)⟩,(R u47 Z3228 47)⟩,⟨⟨(R u68 Z583 68),Z5045,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,Z6366,Z1447,Z1447⟩,⟨(R u47 (R Z2423 u39 39) 47),Z7777,(R u47 (R Z2423 u39 39) 47),(R u47 (R Z2423 u39 39) 47)⟩,Z3585⟩,⟨⟨Z737,Z5396,Z737,Z737⟩,⟨(R u106 Z1743 106),(R Z6747 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u117 Z2747 117),Z3868⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4418,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1103 86),Z5810,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z7191 u16 16),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3061⟩,⟨⟨(R u1 Z392 1),Z4929,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1311,Z6142,Z1311,Z1311⟩,⟨(R Z2264 u42 42),(R Z7511 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3339⟩,⟨⟨(R u78 Z632 78),Z5232,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u86 Z1531 86),Z6494,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2581,(R Z7851 u64 64),Z2581,Z2581⟩,Z3641⟩,⟨⟨(R u65 Z845 65),Z5530,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1802 103),Z6844,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u120 (R (R Z2906 u118 118) u119 119) 120),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4218,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u27 27),Z5576,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1859 68),(R Z6935 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2936 121)⟩,⟨⟨Z225,Z4616,Z225,Z225⟩,⟨Z1150,(R Z5842 u112 112),Z1150,Z1150⟩,⟨(R u106 Z2163 106),(R Z7297 u16 16),(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3098⟩,⟨⟨(R u106 Z476 106),Z4974,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1374 91),(R Z6298 u16 16),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2345 u111 111),(R Z7659 u64 64),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3415⟩,⟨⟨(R u78 Z692 78),(R Z5296 u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u91 Z1591 91),Z6594,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2665 u119 119),Z3753⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4268,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),Z5684,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,(R Z7021 u64 64),Z1924,Z1924⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z306 u39 39),(R Z4654 u112 112),(R Z306 u39 39),(R Z306 u39 39)⟩,⟨(R u32 Z1187 32),(R Z5972 u16 16),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u106 Z2183 106),(R (R Z7433 u16 16) u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3158⟩,⟨⟨Z541,Z5028,Z541,Z541⟩,⟨Z1394,(R Z6330 u16 16),Z1394,Z1394⟩,⟨(R u106 (R u78 Z2393 78) 106),Z7736,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3493⟩,⟨⟨(R u47 Z718 47),Z5361,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z6666,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,(R u120 Z2709 120),Z3801⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4386,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),Z5791,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1976 u118 118),Z7139,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z361 68),Z4704,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6074,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2225,(R Z7461 u16 16),Z2225,Z2225⟩,(R (R Z3258 u111 111) u119 119)⟩,⟨⟨(R u68 Z590 68),Z5054,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1471,Z6394,Z1471,Z1471⟩,⟨Z2465,Z7783,Z2465,Z2465⟩,Z3593⟩,⟨⟨Z745,(R Z5401 u112 112),Z745,Z745⟩,⟨(R u106 Z1752 106),Z6767,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u117 Z2751 117),Z3876⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4482,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1108 86),(R Z5817 u112 112),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z7195 u16 16),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z418 65),Z4935,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,(R Z6174 u16 16),Z1317,Z1317⟩,⟨(R u106 Z2270 106),(R Z7530 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3353⟩,⟨⟨Z637,Z5250,Z637,Z637⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6530 u64 64),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,Z2602,Z3647⟩,⟨⟨Z879,Z5554,Z879,Z879⟩,⟨Z1818,(R Z6855 u64 64),Z1818,Z1818⟩,(R u120 (R Z2911 u118 118) 120),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4104,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z894,Z5560,Z894,Z894⟩,⟨(R u4 Z1831 4),(R Z6886 u16 16),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z186 1),Z4494,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1119 86),Z5823,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u57 Z2095 57),(R Z7247 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3084⟩,⟨⟨Z436,Z4944,Z436,Z436⟩,⟨Z1335,Z6212,Z1335,Z1335⟩,⟨(R u106 Z2282 106),Z7586,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3373⟩,⟨⟨(R u78 Z681 78),(R Z5278 u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1555 32),Z6548,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R Z2611 u118 118),Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4230,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z954 91),Z5586,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1871,(R Z6944 u16 16),Z1871,Z1871⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4628,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1160,(R Z5851 u112 112),Z1160,Z1160⟩,⟨(R u106 Z2171 106),(R Z7342 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3103⟩,⟨⟨(R Z514 u27 27),Z4994,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1381 91),(R Z6308 u16 16),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2351,(R Z7681 u64 64),Z2351,Z2351⟩,Z3424⟩,⟨⟨(R u78 Z697 78),Z5312,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u91 Z1597 91),Z6608,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u120 Z2693 120),Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4291,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5690 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,Z7044,Z1937,Z1937⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u103 Z322 103),(R Z4668 u112 112),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R u120 Z1215 120),Z6002,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 Z2188 106),(R Z7442 u16 16),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3183⟩,⟨⟨(R u4 Z560 4),Z5034,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1422 91),(R Z6344 u16 16),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2407 47),(R Z7747 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3505⟩,⟨⟨(R u47 Z723 47),Z5388,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u65 Z1692 65),(R Z6688 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2724 53),Z3837⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4400,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5797 u112 112),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R (R (R u103 Z2024 103) u111 111) u119 119),(R Z7169 u64 64),(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R (R u103 Z2024 103) u111 111) u119 119)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z372 68),Z4727,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,(R Z6110 u16 16),Z1288,Z1288⟩,⟨(R Z2238 u111 111),(R Z7477 u16 16),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u120 Z3295 120)⟩,⟨⟨(R Z620 u14 14),(R Z5201 u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1498,Z6422,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7793 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3614⟩,⟨⟨(R Z756 u111 111),Z5415,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1787 u39 39),(R (R Z6792 u16 16) u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u53 Z2817 53),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4118,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z901 86),Z5565,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1837 4),Z6908,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z207 65),Z4508,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5831,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7261,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3090⟩,⟨⟨(R Z464 u42 42),Z4950,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1339,(R Z6234 u16 16),Z1339,Z1339⟩,⟨(R u47 Z2299 47),(R Z7604 u64 64),(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3382⟩,⟨⟨(R u78 Z685 78),Z5287,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1562 32),Z6562,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2635,Z3726⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4246,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z970,Z5675,Z970,Z970⟩,⟨(R u117 Z1905 117),(R Z6981 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4644,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1172,Z5862,Z1172,Z1172⟩,⟨(R u106 Z2176 106),Z7365,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u91 Z522 91),Z5001,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1387 91),(R Z6316 u16 16),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2371 u14 14) u42 42),(R Z7696 u64 64),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,Z3430⟩,⟨⟨(R u78 Z701 78),(R Z5333 u112 112),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1608 32),(R Z6626 u64 64),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u120 Z2699 120),Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4303,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),Z5697,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1961,(R Z7074 u16 16),Z1961,Z1961⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z334,Z4682,Z334,Z334⟩,⟨Z1235,Z6030,Z1235,Z1235⟩,⟨Z2198,(R Z7448 u16 16),Z2198,Z2198⟩,(R Z3208 u118 118)⟩,⟨⟨(R u68 Z577 68),(R Z5039 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1430 91),Z6354,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 Z2414 47),(R Z7762 u64 64),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3550⟩,⟨⟨Z733,Z5392,Z733,Z733⟩,⟨Z1712,(R Z6712 u64 64),Z1712,Z1712⟩,(R u53 Z2732 53),Z3860⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4412,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),Z5804,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),(R Z7187 u64 64),(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u68 Z379 68),Z4921,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1302,Z6130,Z1302,Z1302⟩,⟨Z2242,(R (R Z7488 u16 16) u64 64),Z2242,Z2242⟩,Z3325⟩,⟨⟨(R u78 Z628 78),(R Z5228 u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1504 32),Z6450,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2576,(R Z7829 u64 64),Z2576,Z2576⟩,Z3620⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5524,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u103 Z1792 103),(R Z6838 u64 64),(R u103 Z1792 103),(R u103 Z1792 103)⟩,(R u120 Z2903 120),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4198,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5570 u112 112),Z917,Z917⟩,⟨(R u68 Z1853 68),(R Z6931 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z214 65),Z4604,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1135,(R Z5838 u112 112),Z1135,Z1135⟩,⟨(R u121 Z2125 121),(R Z7286 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3095⟩,⟨⟨(R u106 Z470 106),Z4971,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1370 91),Z6272,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2330,Z7643,Z2330,Z2330⟩,Z3390⟩,⟨⟨(R u78 Z689 78),(R Z5292 u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1569,Z6570,Z1569,Z1569⟩,(R Z2660 u119 119),Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4258,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z5680 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7005,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u57 Z2951 57)⟩,⟨⟨Z302,Z4648,Z302,Z302⟩,⟨(R Z1180 u119 119),Z5958,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R u106 Z2180 106),(R (R Z7410 u16 16) u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z532,Z5024,Z532,Z532⟩,⟨(R u91 Z1391 91),(R Z6322 u16 16),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u78 Z2383 78),Z7733,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3446⟩,⟨⟨Z705,Z5355,Z705,Z705⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6652 u64 64),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u120 Z2705 120),Z3789⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4312,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),Z5707,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1973 u118 118),(R Z7136 u64 64),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z346 4),Z4690,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R Z6043 u16 16),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,(R Z7456 u16 16),Z2213,Z2213⟩,(R u47 Z3230 47)⟩,⟨⟨(R u68 Z586 68),Z5046,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1450,Z6370,Z1450,Z1450⟩,⟨(R u47 Z2455 47),Z7778,(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3586⟩,⟨⟨Z739,(R Z5397 u112 112),Z739,Z739⟩,⟨Z1744,(R Z6749 u16 16),Z1744,Z1744⟩,(R u117 Z2748 117),Z3873⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4420,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1104 86),Z5814,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z2056 u56 56),(R Z7192 u16 16),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3062⟩,⟨⟨(R u1 Z398 1),(R Z4930 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1313,Z6162,Z1313,Z1313⟩,⟨(R Z2266 u42 42),Z7520,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3341⟩,⟨⟨(R u78 Z633 78),Z5233,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1532 78),Z6502,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2582,Z3642⟩,⟨⟨(R u65 Z851 65),Z5531,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1803 103),(R Z6847 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u120 (R (R Z2907 u118 118) u119 119) 120),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4220,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u27 27),Z5578,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1860 68),(R Z6936 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2937 121)⟩,⟨⟨Z228,Z4618,Z228,Z228⟩,⟨Z1151,(R Z5844 u112 112),Z1151,Z1151⟩,⟨(R u106 Z2164 106),(R Z7298 u16 16),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3099⟩,⟨⟨(R u78 Z478 78),Z4976,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1375 91),(R Z6300 u16 16),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2346,Z7661,Z2346,Z2346⟩,Z3417⟩,⟨⟨(R u78 Z693 78),(R Z5297 u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u91 Z1592 91),(R Z6598 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2666,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4278,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),Z5685,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1925,(R Z7030 u64 64),Z1925,Z1925⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z307 u39 39),(R Z4656 u112 112),(R Z307 u39 39),(R Z307 u39 39)⟩,⟨(R u32 Z1190 32),Z5974,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u106 Z2184 106),(R Z7435 u16 16),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R Z3179 u64 64)⟩,⟨⟨Z546,(R Z5029 u112 112),Z546,Z546⟩,⟨(R u32 Z1406 32),(R Z6332 u16 16),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u78 Z2394 78),Z7737,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3495⟩,⟨⟨Z719,Z5362,Z719,Z719⟩,⟨Z1659,Z6668,Z1659,Z1659⟩,(R u120 Z2710 120),Z3806⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4388,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1041 53),Z5793,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2004 103),Z7140,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z365 68),Z4706,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6086,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2230,(R Z7462 u16 16),Z2230,Z2230⟩,(R Z3259 u119 119)⟩,⟨⟨(R u68 Z592 68),Z5055,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1484,(R Z6398 u64 64),Z1484,Z1484⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7786 u64 64),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3594⟩,⟨⟨Z748,(R Z5402 u112 112),Z748,Z748⟩,⟨(R u106 Z1755 106),(R Z6778 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R (R u117 Z2752 117) u118 118) u119 119),Z3877⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4484,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1110 86),(R Z5818 u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z7198 u16 16),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z424 65),Z4936,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1325,(R Z6176 u16 16),Z1325,Z1325⟩,⟨(R u106 Z2271 106),(R Z7538 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3355⟩,⟨⟨Z639,(R Z5251 u112 112),Z639,Z639⟩,⟨(R u86 Z1544 86),(R Z6532 u64 64),(R u86 Z1544 86),(R u86 Z1544 86)⟩,(R Z2607 u118 118),Z3651⟩,⟨⟨(R Z885 u22 22),Z5556,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1822 4),(R Z6862 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2914 57),Z4092⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26737 ok26737)
