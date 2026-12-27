import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s29931 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3539307) (lf 548869) (lf 548869)) (node (lf 3959791659) (lf 1080989262411497502) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947084) (lf 828743704692031500) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315693613)) (node (node (lf 5033287691) (lf 837764097616855084) (lf 5033287691) (lf 5033287691)) (node (lf 1080961229026328744) (lf 9372081016405773746266) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1794259) (lf 8560027918612425900046) (lf 1794259) (lf 1794259)) (lf 1126035161941164210)) (node (node (lf 12013723795) (lf 112155286552604) (lf 12013723795) (lf 12013723795)) (node (lf 1116994424628740248) (lf 1022401787740766228) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9224362949183415074970) (lf 936845489851727898) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 8389599345)) (node (node (lf 2080595991) (lf 1135024762163740700) (lf 2080595991) (lf 2080595991)) (node (lf 15369609413) (lf 1044959919260631078) (lf 15369609413) (lf 15369609413)) (lf 128108608413863) (lf 3424565))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 1351139264859291660) (lf 1080959575597514798) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8117504253868195217548) (lf 8117261023746805940236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584211023)) (node (node (lf 112709673787531) (lf 100064618610742) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550824083) (lf 9298194966416557129828) (lf 12550824083) (lf 12550824083)) (node (lf 14832672917) (lf 7969687075554907602964) (lf 14832672917) (lf 14832672917)) (lf 16712130743)) (node (node (lf 47832447049751) (lf 1026915279751708700) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911276715) (lf 96767090384918) (lf 105015911276715) (lf 105015911276715)) (node (lf 139103053766861) (lf 828753601907441700) (lf 139103053766861) (lf 139103053766861)) (lf 3178761)) (node (node (lf 11208532131) (lf 1117019159478976540) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 16845865144) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129454227529) (lf 3195205))) (node (node (node (lf 188423) (lf 98965106622492) (lf 188423) (lf 188423)) (node (lf 130304812884109) (lf 7600977394952135344186) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040714439) (lf 990893082487259148) (lf 16040714439) (lf 16040714439)) (lf 16040714415)) (node (node (lf 113809185431691) (lf 1135020364855738446) (lf 113809185431691) (lf 113809185431691)) (node (lf 846777897163571348) (lf 124806382059532) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 135804250415255) (lf 1044938477575929876) (lf 135804250415255) (lf 135804250415255)) (lf 1121531562716496056)) (node (node (lf 5972893717) (lf 100062001020956) (lf 5972893717) (lf 5972893717)) (node (lf 138551150198956) (lf 138001461231642) (lf 138551150198956) (lf 138551150198956)) (node (lf 794717) (lf 120958628528220) (lf 794717) (lf 794717)) (lf 3178773)) (node (node (lf 8412526037914533249156) (lf 1080963973643681822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 124809066807384) (lf 14564270279) (lf 14564270279)) (lf 9150666052579048063176) (lf 3244369))) (node (node (node (lf 1646727) (lf 126452897726492) (lf 1646727) (lf 1646727)) (node (lf 105015240155279) (lf 8486529206778466173004) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858316945) (lf 846758103335731214) (lf 114912858316945) (lf 114912858316945)) (lf 958515)) (node (node (lf 11879456911) (lf 138547525812320) (lf 11879456911) (lf 11879456911)) (node (lf 105015642841239) (lf 1022408384407977998) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043033) (lf 104465417027606) (lf 136903762043033) (lf 136903762043033)) (lf 139104999932092)) (node (node (lf 120409073868947) (lf 112156629106716) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 1022431475628900388) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 114361827262544) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326241)) (node (node (lf 8486322024707295297670) (lf 1080977167783411742) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 1022431477910601798) (lf 13758980235) (lf 13758980235)) (lf 1941675) (lf 3342685)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 12550774955) (lf 1135039055815114782) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 7674512144379207122956) (lf 112713566560397) (lf 112713566560397)) (lf 16175177957)) (node (node (lf 13624254603) (lf 819750798618968110) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1135032458745249888) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 936845489046421518) (lf 14430134467) (lf 14430134467)) (lf 8389566517)) (node (node (lf 7748434236364146507923) (lf 6442696732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 124806918995988) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 104465953931290) (lf 53332555816989) (lf 53332555816989)) (lf 1024113)) (node (node (lf 253981) (lf 1117012562409111580) (lf 253981) (lf 253981)) (node (lf 56630687948871) (lf 16845865136) (lf 56630687948871) (lf 56630687948871)) (lf 9076870068535266394278) (lf 3473719))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 9298122882434240004148) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898083468) (lf 792724803277864972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449927727)) (node (node (lf 918813498284261508) (lf 102263507648570) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1387172460461703188) (lf 9298276032309361573990) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 120960373522580) (lf 855774099086278676) (lf 120960373522580) (lf 120960373522580)) (lf 16577781975)) (node (node (lf 100615582834835) (lf 95663954444316) (lf 100615582834835) (lf 100615582834835)) (node (lf 9224227824150620029098) (lf 1022424877619511318) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114554583) (lf 103366442385444) (lf 17114554583) (lf 17114554583)) (lf 3293449)) (node (node (lf 12013854883) (lf 1135043453861691420) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 138001998348358) (lf 4899528773) (lf 4899528773)) (lf 132506789404901) (lf 3162439))) (node (node (node (lf 1237127) (lf 112159112134684) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 981886979791339578) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781587041621250719886) (lf 936852085981970444) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 132507192074417)) (node (node (lf 927820697673220230) (lf 117656804655190) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1499191) (lf 138001461116940) (lf 1499191) (lf 1499191)) (node (lf 14430036119) (lf 8117459186528457113620) (lf 14430036119) (lf 14430036119)) (lf 1040507)) (node (node (lf 14563877015) (lf 1116992771199516700) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866551) (lf 1022435873004388378) (lf 140200551866551) (lf 140200551866551)) (node (lf 794705) (lf 114361827197008) (lf 794705) (lf 794705)) (lf 3326229)) (node (node (lf 56628540153895) (lf 1080966172666970142) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638012101) (lf 138004280082536) (lf 15638012101) (lf 15638012101)) (lf 9150666052579047833768) (lf 3473751))) (node (node (node (lf 1646725) (lf 138547525812252) (lf 1646725) (lf 1646725)) (node (lf 105015105872015) (lf 9150621000632472748108) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579089) (lf 855766402102116366) (lf 132505178579089) (lf 132505178579089)) (lf 679987)) (node (node (lf 14027202705) (lf 1035953267681312868) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 124807187382286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 104465953898518) (lf 1794139) (lf 1794139)) (lf 17114783983)) (node (node (lf 119859250946194) (lf 1117004865827602460) (lf 119859250946194) (lf 119859250946194)) (node (lf 14161633475) (lf 124806382272550) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070778040484) (lf 107764891746372) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3309863)) (node (node (lf 7046766629) (lf 119853210615838) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 1022438074980466758) (lf 14698504387) (lf 14698504387)) (lf 1958059) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 981879283209945132) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 5682272791614206427148) (lf 114912724033677) (lf 114912724033677)) (lf 16980484325)) (node (node (lf 11476885643) (lf 1135002772669693998) (lf 11476885643) (lf 11476885643)) (node (lf 12282405043) (lf 1144040757645852768) (lf 12282405043) (lf 12282405043)) (node (lf 14832836819) (lf 5682272796012252938260) (lf 14832836819) (lf 14832836819)) (lf 8523800663)) (node (node (lf 10182836929063844724740) (lf 136347495153692) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104749883086422042) (lf 1022425976996937748) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 68725987057741) (lf 104466222366746) (lf 68725987057741) (lf 68725987057741)) (lf 991329)) (node (node (lf 237593) (lf 131948912312348) (lf 237593) (lf 237593)) (node (lf 98531217821735768226848774) (lf 114361021259856) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 62129454243941) (lf 3440955))) (node (node (node (lf 303109) (lf 125353386082309) (lf 303109) (lf 303109)) (node (lf 97318390243469) (lf 9372080995515052818484) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758551566) (lf 882802293383659532) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 17114734831)) (node (node (lf 1171471) (lf 112159246516300) (lf 1171471) (lf 1171471)) (node (lf 103915996995749) (lf 9372081032898448162936) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419557713788998) (lf 936845489449074708) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8121032793)) (node (node (lf 7896026202252887867526) (lf 918833285130780700) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 1022438071759241238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14631485646) (lf 882806693175001126) (lf 14631485646) (lf 14631485646)) (lf 3244301)) (node (node (lf 55528894341157) (lf 1080958476085461022) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 124809335210076) (lf 5436416069) (lf 5436416069)) (lf 132506789404841) (lf 3375437))) (node (node (node (lf 335897) (lf 8926265372) (lf 335897) (lf 335897)) (node (lf 1360147563759878182) (lf 981896875395989580) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 62128917192783) (lf 882809989965053964) (lf 62128917192783) (lf 62128917192783)) (lf 132506789224625)) (node (node (lf 1187857) (lf 119855827910746) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 1022431474018287628) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438467608) (lf 846761402407534614) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2089211)) (node (node (lf 1269787) (lf 102261024309276) (lf 1269787) (lf 1269787)) (node (lf 1144019321196298414) (lf 124806382256164) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1876195) (lf 936856486444400708) (lf 1876195) (lf 1876195)) (lf 3277079)) (node (node (lf 88859811084653856798556166) (lf 981896874993221662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 124809066823768) (lf 1663051) (lf 1663051)) (lf 909355) (lf 3277145))) (node (node (node (lf 1384601) (lf 102263641554974) (lf 1384601) (lf 1384601)) (node (lf 8781505959233624260750) (lf 1135024762163822678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080978823360118928) (lf 792718206342217742) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2023635)) (node (node (lf 1812111379) (lf 1144040758250029158) (lf 1812111379) (lf 1812111379)) (node (lf 101717107974313) (lf 1022424877082640398) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584816600607743361050) (lf 990896381693231126) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 8523849849)) (node (node (lf 1946378261) (lf 1026933971449659420) (lf 1946378261) (lf 1946378261)) (node (lf 97926681079912863791333380) (lf 138001327112230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65427989127207) (lf 1044949475376562256) (lf 65427989127207) (lf 65427989127207)) (lf 3457325)) (node (node (lf 15637749927) (lf 1144034160575987742) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921925) (lf 1044959922079203408) (lf 44535388921925) (lf 44535388921925)) (lf 2056363) (lf 3457383)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1144008871808598060) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 846761401736445964) (lf 121509793800333) (lf 121509793800333)) (lf 16980484269)) (node (node (lf 80999653353768227677749252) (lf 1035926879268028468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550856883) (lf 1135043453861691488) (lf 12550856883) (lf 12550856883)) (node (lf 14832787605) (lf 828747003763834900) (lf 14832787605) (lf 14832787605)) (lf 7986667575)) (node (node (lf 12147925139) (lf 837764092583575580) (lf 12147925139) (lf 12147925139)) (node (lf 105016045559963) (lf 1044959918052671508) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839366271999406604316) (lf 936853186433122330) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3416479)) (node (node (lf 794649) (lf 1035953265466703900) (lf 794649) (lf 794649)) (node (lf 127008023044291) (lf 124809335144540) (lf 127008023044291) (lf 127008023044291)) (lf 66528037642343) (lf 3350935))) (node (node (node (lf 1351813) (lf 9059942428) (lf 1351813) (lf 1351813)) (node (lf 130304007577741) (lf 1080963973644025910) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 103366442188812) (lf 16040730831) (lf 16040730831)) (lf 16040911055)) (node (node (lf 81604190059559036492267526) (lf 1144026464464650316) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103916265447573) (lf 1022399588180606988) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577667287) (lf 972878684514615316) (lf 16577667287) (lf 16577667287)) (lf 136904835801273)) (node (node (lf 1677910037) (lf 837769590141796380) (lf 1677910037) (lf 1677910037)) (node (lf 139100905971885) (lf 124806382174234) (lf 139100905971885) (lf 139100905971885)) (node (lf 139652608213198) (lf 7969930279830390702118) (lf 139652608213198) (lf 139652608213198)) (lf 3211535)) (node (node (lf 125906229436579) (lf 1116988373152940062) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 124807858847814) (lf 7047094345) (lf 7047094345)) (lf 136904835899593) (lf 3440975))) (node (node (node (lf 1106053) (lf 125351036682247) (lf 1106053) (lf 1106053)) (node (lf 105015240155307) (lf 1035940071327137868) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553901283135817486237712) (lf 7969930265536739541004) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1085498367919390896)) (node (node (lf 139277) (lf 125353386082400) (lf 139277) (lf 139277)) (node (lf 101717107859607) (lf 1022398488803180558) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384969) (lf 8117261029244364079126) (lf 14564384969) (lf 14564384969)) (lf 14020088513050675347548)) (node (node (lf 50031738740763) (lf 1116994970222805020) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 124807321780260) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 990906279042711632) (lf 1876069) (lf 1876069)) (lf 3178785)) (node (node (lf 6715398561535624495238) (lf 1135019264605519902) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6107553867) (lf 1022431477776384068) (lf 6107553867) (lf 6107553867)) (lf 1958125) (lf 3473755))) (node (node (node (lf 1138699) (lf 126452763508766) (lf 1138699) (lf 1138699)) (node (lf 132503030849681) (lf 1080983764853325914) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107619411) (lf 7231817309306648477710) (lf 6107619411) (lf 6107619411)) (lf 2056371)) (node (node (lf 10403094675) (lf 95660598870044) (lf 10403094675) (lf 10403094675)) (node (lf 136901614280873) (lf 1130522263255973902) (lf 136901614280873) (lf 136901614280873)) (node (lf 14832853147) (lf 828753601236353050) (lf 14832853147) (lf 14832853147)) (lf 1040505)) (node (node (lf 51129237069845) (lf 1135020364117164060) (lf 51129237069845) (lf 51129237069845)) (node (lf 125907840311491) (lf 1022425978204897318) (lf 125907840311491) (lf 125907840311491)) (lf 108203214782563297027211302) (lf 3440943)) (node (node (lf 12416589993) (lf 136347495694366) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 5682236762817187397644) (lf 44535388872717) (lf 44535388872717)) (lf 7584194637) (lf 3359083))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 3959808043) (lf 1080990361923141662) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301387) (lf 846758103201513484) (lf 121510062301387) (lf 121510062301387)) (lf 8389501005)) (node (node (lf 9597722763) (lf 94566926254124) (lf 9597722763) (lf 9597722763)) (node (lf 1080961229026328720) (lf 1035953265466703968) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728707) (lf 828753600431046670) (lf 1728707) (lf 1728707)) (lf 8121131109)) (node (node (lf 14161207443) (lf 113254932398108) (lf 14161207443) (lf 14161207443)) (node (lf 9150418326558640242840) (lf 1022407285298987028) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1810525) (lf 990888685380272154) (lf 1810525) (lf 1810525)) (lf 8389599329)) (node (node (lf 2080595983) (lf 119853210615836) (lf 2080595983) (lf 2080595983)) (node (lf 8412634141899923931268) (lf 15235219632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407143297191) (lf 3473717))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 1135002771931267118) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 8559982881516640485388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584210991)) (node (node (lf 112711552835723) (lf 1135007170716205110) (lf 112711552835723) (lf 112711552835723)) (node (lf 6863008549520194945170) (lf 9298276031209849946212) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120960776290500) (lf 8117261028144852451348) (lf 120960776290500) (lf 120960776290500)) (lf 17114783975)) (node (node (lf 84022336846697872777953286) (lf 1080958476085461020) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 124806919012374) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980353229) (lf 855775199671664676) (lf 16980353229) (lf 16980353229)) (lf 3211529)) (node (node (lf 11476967587) (lf 1117024657037197340) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 15235268792) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 66527500738601) (lf 3227973))) (node (node (node (lf 319495) (lf 100064484048924) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 918836585008037946) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893165199) (lf 1044936278015803404) (lf 13893165199) (lf 13893165199)) (lf 1974385)) (node (node (lf 113811198713999) (lf 1144027563976278094) (lf 113811198713999) (lf 113811198713999)) (node (lf 828761849185206420) (lf 124806918930444) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430134471) (lf 882809990501924884) (lf 14430134471) (lf 14430134471)) (lf 136904768684216)) (node (node (lf 729113) (lf 1026920777309929500) (lf 729113) (lf 729113)) (node (lf 1135011022429913260) (lf 1022424877887946778) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510288977) (lf 12752224432) (lf 6510288977) (lf 6510288977)) (lf 3195157)) (node (node (lf 8412526040113556504708) (lf 1116992771199516702) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012103) (lf 138003206340696) (lf 15638012103) (lf 15638012103)) (lf 9150666052579048063144) (lf 3260753))) (node (node (node (lf 1187973) (lf 131948911755271) (lf 1187973) (lf 1187973)) (node (lf 131403519221903) (lf 8855464088253328293964) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595529) (lf 6124994650483552600078) (lf 132505178595529) (lf 132505178595529)) (lf 974899)) (node (node (lf 14026940559) (lf 139646903238752) (lf 14026940559) (lf 14026940559)) (node (lf 105015642742935) (lf 124806382075918) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 936845489583292438) (lf 16711885001) (lf 16711885001)) (lf 1139548160517701820)) (node (node (lf 120409073868939) (lf 1026932871938015260) (lf 120409073868939) (lf 120409073868939)) (node (lf 13624713411) (lf 1022435873675477028) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 118759873773656) (lf 130307766132933) (lf 130307766132933)) (lf 3195173)) (node (node (lf 1384489) (lf 1117005965339246622) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 1130517868967493702) (lf 13893198019) (lf 13893198019)) (lf 1958115) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 1135043453861691422) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849485) (lf 7969660049559096819724) (lf 121509793849485) (lf 121509793849485)) (lf 16980517101)) (node (node (lf 10403045515) (lf 95666437881902) (lf 10403045515) (lf 10403045515)) (node (lf 3691421747) (lf 1144039658134208608) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 103366442205198) (lf 14430134419) (lf 14430134419)) (lf 7852564533)) (node (node (lf 1220629) (lf 125351036698652) (lf 1220629) (lf 1220629)) (node (lf 1414197357163462698) (lf 124807187431444) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 68725718605901) (lf 882806692369694746) (lf 68725718605901) (lf 68725718605901)) (lf 1024097)) (node (node (lf 6509813789) (lf 1135026961187029020) (lf 6509813789) (lf 6509813789)) (node (lf 98530627489893313900199942) (lf 16845881520) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9076843046387410583718) (lf 3522871))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 981883681256456244) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 828753600296828940) (lf 1695823) (lf 1695823)) (lf 8523735119)) (node (node (lf 7527046280383705464964) (lf 102263641866298) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103916265447603) (lf 9372081023002843512934) (lf 103916265447603) (lf 103916265447603)) (node (lf 120960776175764) (lf 792724803814735892) (lf 120960776175764) (lf 120960776175764)) (lf 16577781943)) (node (node (lf 118209782145171) (lf 1026916379263352860) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150620029082) (lf 1022425977131155478) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114554575) (lf 891813892295540772) (lf 17114554575) (lf 17114554575)) (lf 3326217)) (node (node (lf 8338730055520019054755) (lf 1144050653250650140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 124808529903696) (lf 5436416071) (lf 5436416071)) (lf 136904835916005) (lf 3211591))) (node (node (node (lf 1368199) (lf 112159246352412) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 1035930175722487866) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 972880883000999948) (lf 1712209) (lf 1712209)) (lf 132507191877809)) (node (node (lf 7600842263877932630150) (lf 1135024762902249558) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1396180759362289702) (lf 1022424876948422668) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16577650839) (lf 7969930269934786052116) (lf 16577650839) (lf 16577650839)) (lf 1007707)) (node (node (lf 12416393365) (lf 1144014369366392860) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866543) (lf 1022438072027676698) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859683) (lf 118759873708120) (lf 1859683) (lf 1859683)) (lf 3162391)) (node (node (lf 56628003266595) (lf 1116994970222805022) (lf 56628003266595) (lf 56628003266595)) (node (lf 14564335817) (lf 124807724646468) (lf 14564335817) (lf 14564335817)) (lf 9150666052578913616040) (lf 3178841))) (node (node (node (lf 1253521) (lf 139646903238684) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715651750) (lf 1026933971449806926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080978823360118984) (lf 7231799294908138962958) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 111830139851395718072385586)) (node (node (lf 936845489248256140) (lf 1144039658604183652) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9076626847213796245654) (lf 138001326915598) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696388745191374922) (lf 891816090379272214) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 17114783935)) (node (node (lf 119859250946186) (lf 1135019264605519900) (lf 119859250946186) (lf 119859250946186)) (node (lf 8338874188302428700867) (lf 124806919143462) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1044961022799544484) (lf 120959031279708) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3326247)) (node (node (lf 11342766245) (lf 1080983764853276702) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 1044959921408114758) (lf 14698504331) (lf 14698504331)) (lf 1859787) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 1026915279752134700) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 828744804203675660) (lf 121510062301325) (lf 121510062301325)) (lf 15906676941)) (node (node (lf 13624369291) (lf 1144009971790233646) (lf 13624369291) (lf 13624369291)) (node (lf 12550840499) (lf 1117024657037197408) (lf 12550840499) (lf 12550840499)) (node (lf 14564352197) (lf 792716007721582612) (lf 14564352197) (lf 14564352197)) (lf 8523800631)) (node (node (lf 10182836931263069331460) (lf 138546786844700) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11585104749883086422042) (lf 1022431474555158548) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332555702301) (lf 891816090647707674) (lf 53332555702301) (lf 53332555702301)) (lf 925793)) (node (node (lf 6509797401) (lf 136347495694364) (lf 6509797401) (lf 6509797401)) (node (lf 118211393167559) (lf 124808529838160) (lf 118211393167559) (lf 118211393167559)) (lf 66527500755045) (lf 3473723))) (node (node (node (lf 565253) (lf 126452897726469) (lf 565253) (lf 565253)) (node (lf 130304007577765) (lf 9298086854736732602422) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 936845488912203788) (lf 14027448523) (lf 14027448523)) (lf 16175194319)) (node (node (lf 25840603766799) (lf 1026932874287022156) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915996995733) (lf 1022395190134030348) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419557713788950) (lf 990888684977618964) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 136905775456473)) (node (node (lf 963870386017198214) (lf 981883680853491740) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103916399665325) (lf 1044959918186889238) (lf 103916399665325) (lf 103916399665325)) (node (lf 17047437526) (lf 1044936279760633894) (lf 17047437526) (lf 17047437526)) (lf 3260685)) (node (node (lf 88253503491431971867082756) (lf 1116987273641295902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 127558584041576) (lf 5973286981) (lf 5973286981)) (lf 136904835915945) (lf 3440973))) (node (node (node (lf 598041) (lf 6442680327) (lf 598041) (lf 598041)) (node (lf 1360147563759878158) (lf 8855419052257054507084) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 62127843418185) (lf 990896381022142476) (lf 62127843418185) (lf 62127843418185)) (lf 1085498367919587536)) (node (node (lf 1140973581) (lf 1135026961925505114) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091751) (lf 1022435872064864268) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900403601495359512) (lf 855768601662275606) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2056411)) (node (node (lf 32437673631771) (lf 1026922976333217820) (lf 32437673631771) (lf 32437673631771)) (node (lf 139650796044470) (lf 124806919127076) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892579) (lf 990899681972944964) (lf 1892579) (lf 1892579)) (lf 3326231)) (node (node (lf 88859811120682653817520134) (lf 112156629106718) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302231115) (lf 138003206357080) (lf 5302231115) (lf 5302231115)) (lf 811083) (lf 3342681))) (node (node (node (lf 1646745) (lf 119855827861534) (lf 1646745) (lf 1646745)) (node (lf 97318524526761) (lf 1144031961552781398) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080978823360086160) (lf 828747003361181710) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2023603)) (node (node (lf 5570207763) (lf 1144052852743716988) (lf 5570207763) (lf 5570207763)) (node (lf 136901614297269) (lf 1022425976594284558) (lf 136901614297269) (lf 136901614297269)) (node (lf 12765696388194831515674) (lf 1044939577221775382) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 8523849825)) (node (node (lf 1946378253) (lf 1035941170838618140) (lf 1946378253) (lf 1946378253)) (node (lf 11953940559313576148996) (lf 124807321796646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273252903) (lf 1044956072446328924) (lf 57731273252903) (lf 57731273252903)) (lf 3522861)) (node (node (lf 11879653541) (lf 125351037239326) (lf 11879653541) (lf 11879653541)) (node (lf 51132458688581) (lf 1022438076188426328) (lf 51132458688581) (lf 51132458688581)) (lf 1663147) (lf 3539303)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 9298194935630231552044) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 855768600991186956) (lf 130305886822541) (lf 130305886822541)) (lf 15906480301)) (node (node (lf 81000833945388945089052676) (lf 1135006071204577332) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 1144050653250650208) (lf 12282388643) (lf 12282388643)) (node (lf 14832836805) (lf 846761402273316884) (lf 14832836805) (lf 14832836805)) (lf 17114800375)) (node (node (lf 12147957909) (lf 918828887084204060) (lf 12147957909) (lf 12147957909)) (node (lf 103916399648939) (lf 1022401787874983958) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492374438441746460) (lf 1044939577490210842) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 3514795)) (node (node (lf 794641) (lf 1080989262411497500) (lf 794641) (lf 794641)) (node (lf 127008023109831) (lf 138003474677852) (lf 127008023109831) (lf 127008023109831)) (lf 62129454243913) (lf 3547567))) (node (node (node (lf 1613957) (lf 95666437472284) (lf 1613957) (lf 1613957)) (node (lf 103915460010125) (lf 1135007169977778230) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448463) (lf 104465953816588) (lf 14027448463) (lf 14027448463)) (lf 16040911023)) (node (node (lf 81605370651179753903570950) (lf 963883579015348302) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 101716973625493) (lf 1022401787203895308) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384919) (lf 990893083024130068) (lf 14564384919) (lf 14564384919)) (lf 136905708339416)) (node (node (lf 204823) (lf 918834384642424860) (lf 204823) (lf 204823)) (node (lf 103916332548268) (lf 124806919045146) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510321753) (lf 12617973936) (lf 6510321753) (lf 6510321753)) (lf 3244303)) (node (node (lf 125906229502117) (lf 98962489376798) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047159881) (lf 138001998381126) (lf 7047159881) (lf 7047159881)) (lf 136904835899561) (lf 3539279))) (node (node (node (lf 1187975) (lf 125353386082332) (lf 1187975) (lf 1187975)) (node (lf 97318524510351) (lf 1080976068271931468) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461298454544) (lf 5534689832924518449166) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1085498367650955440)) (node (node (lf 5435957261) (lf 126452763508832) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 1022399588314824718) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885015) (lf 8560027923010472411158) (lf 16711885015) (lf 16711885015)) (lf 139104127525053)) (node (node (lf 85231410240267290920763402) (lf 1135009369000722460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 138001461313572) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971941) (lf 1044949474571255888) (lf 59930430971941) (lf 59930430971941)) (lf 3211553)) (node (node (lf 8486285992611741450374) (lf 1144026463994478622) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893214411) (lf 1022435875822960708) (lf 13893214411) (lf 13893214411)) (lf 1941731) (lf 3490139))) (node (node (node (lf 1006739467) (lf 138547391594526) (lf 1006739467) (lf 1006739467)) (node (lf 132503030833321) (lf 1135026961187078234) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839151171) (lf 7674539167076483022862) (lf 5839151171) (lf 5839151171)) (lf 1859795)) (node (node (lf 12013707411) (lf 98959536406556) (lf 12013707411) (lf 12013707411)) (node (lf 136901614280857) (lf 1022438071222370318) (lf 136901614280857) (lf 136901614280857)) (node (lf 14698569883) (lf 101166882177050) (lf 14698569883) (lf 14698569883)) (lf 8523751521)) (node (node (lf 1946329101) (lf 117654187327516) (lf 1946329101) (lf 1946329101)) (node (lf 15369543875) (lf 1022431475763118118) (lf 15369543875) (lf 15369543875)) (lf 131407277777095) (lf 3457327)) (node (node (lf 15637815465) (lf 138546787385374) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140365) (lf 7674485122781442850828) (lf 51132727140365) (lf 51132727140365)) (lf 7584194605) (lf 3391851))))) (node (node (node (node (node (lf 286731) (lf 3375473) (lf 286731) (lf 286731)) (node (lf 11745468587) (lf 1117019159478976542) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 855765302456254476) (lf 114912724082829) (lf 114912724082829)) (lf 8389500973)) (node (node (lf 10403029131) (lf 1035922481221517356) (lf 10403029131) (lf 10403029131)) (node (lf 1080961229026295952) (lf 1080989262411497568) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1728659) (lf 846767998940528654) (lf 1728659) (lf 1728659)) (lf 8121131061)) (node (node (lf 12013756563) (lf 117653515780124) (lf 12013756563) (lf 12013756563)) (node (lf 1116994424628641944) (lf 1022408384810631188) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332555817037) (lf 1044931880908816410) (lf 53332555817037) (lf 53332555817037)) (lf 1024121)) (node (node (lf 2080563215) (lf 1026940568519524380) (lf 2080563215) (lf 2080563215)) (node (lf 1630279) (lf 12617908323) (lf 1630279) (lf 1630279)) (lf 135805189808295) (lf 3408183))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 103915728511147) (lf 1144009971320225838) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132620) (lf 855774098549407756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523735143)) (node (node (lf 112711552868493) (lf 1144014369836744758) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 9372081021903331885156) (lf 1482805) (lf 1482805)) (node (lf 120960776290452) (lf 8559982885914686996500) (lf 120960776290452) (lf 120960776290452)) (lf 17114783959)) (node (node (lf 84023517438318590189256710) (lf 1116987273641295900) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 124807187447830) (lf 105015911211163) (lf 105015911211163)) (node (lf 138553297944780) (lf 7674593222366639472676) (lf 138553297944780) (lf 138553297944780)) (lf 3227913)) (node (node (lf 12013838499) (lf 1135039055815114780) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 124807724597316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 108807751488355205487591464) (lf 3260741))) (node (node (node (lf 581639) (lf 102263507337244) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 927843784262795322) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 104466222252044) (lf 131405532684431) (lf 131405532684431)) (lf 7584161873)) (node (node (lf 113811198697611) (lf 1144027564110495822) (lf 113811198697611) (lf 113811198697611)) (node (lf 846776247694688404) (lf 124807187365900) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430134423) (lf 990896381559013396) (lf 14430134423) (lf 14430134423)) (lf 2056315)) (node (node (lf 10268893333) (lf 1035927976698888220) (lf 10268893333) (lf 10268893333)) (node (lf 138551150149804) (lf 1022425977399590938) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510288977) (lf 107764757430340) (lf 6510288977) (lf 6510288977)) (lf 3227925)) (node (node (lf 8412526040113757855876) (lf 102261024309278) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399365) (lf 124809335242844) (lf 14027399365) (lf 14027399365)) (lf 8855486620552901755048) (lf 3342673))) (node (node (node (lf 1253509) (lf 136347495137287) (lf 1253509) (lf 1253509)) (node (lf 105015105904807) (lf 9150611993433217990732) (lf 105015105904807) (lf 105015105904807)) (node (lf 132505178595473) (lf 792716007318929422) (lf 132505178595473) (lf 132505178595473)) (lf 811091)) (node (node (lf 11879456909) (lf 139647037456480) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 124806918946830) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711884953) (lf 1044931880640380950) (lf 16711884953) (lf 16711884953)) (lf 2089087)) (node (node (lf 102264984453258) (lf 1035940071326973980) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624729795) (lf 1022438072698765348) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 120958897029212) (lf 128108474179749) (lf 128108474179749)) (lf 3162407)) (node (node (lf 2751782949) (lf 117654187327518) (lf 2751782949) (lf 2751782949)) (node (lf 14698537163) (lf 1022435875957178438) (lf 14698537163) (lf 14698537163)) (lf 2056431) (lf 3375461)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 9298086849239174463532) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301381) (lf 8117234002149041668108) (lf 121510062301381) (lf 121510062301381)) (lf 16175177933)) (node (node (lf 11476787339) (lf 95666572099630) (lf 11476787339) (lf 11476787339)) (node (lf 3959857203) (lf 1080990361923141728) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 990896381156360206) (lf 14698569923) (lf 14698569923)) (lf 8121147447)) (node (node (lf 83417800140907063963435012) (lf 126450682544156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1414197357163462682) (lf 138001461182484) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 51133398229021) (lf 936849887898239002) (lf 51133398229021) (lf 51133398229021)) (lf 8121098337)) (node (node (lf 253969) (lf 125351037239324) (lf 253969) (lf 253969)) (node (lf 98531217785703672605851654) (lf 124807724531780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9076870067985174806694) (lf 3359035))) (node (node (node (lf 106501) (lf 3506559) (lf 106501) (lf 106501)) (node (lf 103915460059277) (lf 1144013269855109172) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523106831) (lf 101166882062348) (lf 44535523106831) (lf 44535523106831)) (lf 7449731119)) (node (node (lf 918828891447050372) (lf 1135009369739460666) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740197) (lf 9372063014101892137072) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 828753600833699860) (lf 1761367) (lf 1761367)) (lf 16577650871)) (node (node (lf 819738705199775878) (lf 1116988373152940060) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9224227824150619963546) (lf 1022431474689376278) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114521807) (lf 103365905530918) (lf 17114521807) (lf 17114521807)) (lf 3178765)) (node (node (lf 1351717) (lf 94564442800158) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 138002669437008) (lf 5973286983) (lf 5973286983)) (lf 136905372803303) (lf 3260743))) (node (node (node (lf 1630343) (lf 117656804573212) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 1144016568389992506) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412365) (lf 990895281510514700) (lf 53331750412365) (lf 53331750412365)) (lf 132507057856689)) (node (node (lf 927837190414786694) (lf 1144031962157006934) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1396180759362289686) (lf 1022425976460066828) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9076770979996205891734) (lf 792718206879088662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007675)) (node (node (lf 14563877013) (lf 918836583665713180) (lf 14563877013) (lf 14563877013)) (node (lf 140200551833775) (lf 1044959918455324698) (lf 140200551833775) (lf 140200551833775)) (node (lf 827491) (lf 120958896963676) (lf 827491) (lf 827491)) (lf 3211543)) (node (node (lf 56628540203047) (lf 1144016568389681182) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 124808529952848) (lf 15638077641) (lf 15638077641)) (lf 893003) (lf 3211609))) (node (node (node (lf 1384593) (lf 95666437472286) (lf 1384593) (lf 1384593)) (node (lf 8781442908838841073806) (lf 1080977167783559246) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 941365585509941392) (lf 7674521152677973508110) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056439)) (node (node (lf 1204243) (lf 1135033558995271782) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 124807321600014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696388745191374874) (lf 936852086653059094) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 17114718399)) (node (node (lf 981886983751221386) (lf 981897974504865820) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1613893) (lf 138001058676774) (lf 1613893) (lf 1613893)) (node (lf 1062975421309026468) (lf 990900782289879110) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375405)) (node (node (lf 11879653543) (lf 1117012562409111582) (lf 11879653543) (lf 11879653543)) (node (lf 8043708269824413548682) (lf 1022435876628267088) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859755) (lf 3408231)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 1035922479141093420) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 792718206208000012) (lf 130306155323533) (lf 130306155323533)) (lf 15906676909)) (node (node (lf 7453250302387237781643) (lf 1144009971924451374) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170915) (lf 1135039055815114848) (lf 12148170915) (lf 12148170915)) (node (lf 14564352149) (lf 828744804740546580) (lf 14564352149) (lf 14564352149)) (lf 7986798679)) (node (node (lf 99516071190675) (lf 139646432690204) (lf 99516071190675) (lf 99516071190675)) (node (lf 105016045559987) (lf 1022435872601735188) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725987057693) (lf 972880883940524058) (lf 68725987057693) (lf 68725987057693)) (lf 3195139)) (node (node (lf 6509797393) (lf 138546787385372) (lf 6509797393) (lf 6509797393)) (node (lf 118211393151171) (lf 114361021456464) (lf 118211393151171) (lf 118211393151171)) (lf 57731273498697) (lf 3506491))) (node (node (node (lf 1155205) (lf 2013495301) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 8486466144289054965814) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448519) (lf 990888684440748044) (lf 14027448519) (lf 14027448519)) (lf 16175194287)) (node (node (lf 43432789811215) (lf 1035940073541779532) (lf 43432789811215) (lf 43432789811215)) (node (lf 99517816152213) (lf 1130481581190922252) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384979) (lf 1044931880506163220) (lf 14564384979) (lf 14564384979)) (lf 136905775456441)) (node (node (lf 963870385950048390) (lf 98962489376796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139100906021045) (lf 1022407285701640218) (lf 139100906021045) (lf 139100906021045)) (node (lf 17047437518) (lf 882809991709884454) (lf 17047437518) (lf 17047437518)) (lf 3326221)) (node (node (lf 99517413499043) (lf 1144008871808172062) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 16845881532) (lf 7047028805) (lf 7047028805)) (lf 136905372803301) (lf 3457357))) (node (node (node (lf 598057) (lf 9060483100) (lf 598057) (lf 598057)) (node (lf 11142328842320922066958) (lf 9298140910026889052236) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62128917192781) (lf 1044939576550686732) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367919587504)) (node (node (lf 139279) (lf 1144034161046044762) (lf 139279) (lf 139279)) (node (lf 105015777091735) (lf 1022438071088152588) (lf 105015777091735) (lf 105015777091735)) (node (lf 103972048137830297584074776) (lf 7231817313704694988822) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2056379)) (node (node (lf 50029859676187) (lf 1035930175722176540) (lf 50029859676187) (lf 50029859676187)) (node (lf 139650796044462) (lf 124807187562532) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859779) (lf 1044942877501489220) (lf 1859779) (lf 1859779)) (lf 3162395)) (node (node (lf 127004935774371) (lf 1080976068271767582) (lf 127004935774371) (lf 127004935774371)) (node (lf 5167996995) (lf 127558584090728) (lf 5167996995) (lf 5167996995)) (lf 811051) (lf 3359067))) (node (node (node (lf 1646761) (lf 8926265374) (lf 1646761) (lf 1646761)) (node (lf 97318524526737) (lf 9372081014206750490710) (lf 97318524526737) (lf 97318524526737)) (node (lf 1080978823225868432) (lf 846761401870663694) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2056419)) (node (node (lf 1812127763) (lf 1144052852877934716) (lf 1812127763) (lf 1812127763)) (node (lf 136901614297257) (lf 1022431474152505358) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832853203) (lf 7969930271034297679894) (lf 14832853203) (lf 14832853203)) (lf 1040509)) (node (node (lf 6241361947) (lf 1080977167783411740) (lf 6241361947) (lf 6241361947)) (node (lf 11953940561512800755716) (lf 138001461329958) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798918) (lf 972891881472720976) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359023)) (node (node (lf 12416524453) (lf 126450683084830) (lf 12416524453) (lf 12416524453)) (node (lf 42336231399437) (lf 1044959922616074328) (lf 42336231399437) (lf 42336231399437)) (lf 9224444023323630321834) (lf 3211625)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 9372080991117006307372) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629901) (lf 7674539165976971395084) (lf 130306960629901) (lf 130306960629901)) (lf 9298240007367613317292)) (node (node (lf 81000834017453136398098436) (lf 1144013270325116980) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12282388627) (lf 1144052852273938528) (lf 12282388627) (lf 12282388627)) (node (lf 14832836757) (lf 855768601528057876) (lf 14832836757) (lf 14832836757)) (lf 16712130791)) (node (node (lf 810731505810817156) (lf 981879282806915100) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399648923) (lf 1022407285433204758) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853197) (lf 7969930273233320935450) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 10625756948515482959888) (lf 1117018059967332380) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 7896134315035445444742) (lf 127558583976040) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 66527500754985) (lf 3424579))) (node (node (node (lf 1105927) (lf 95666571690012) (lf 1105927) (lf 1105927)) (node (lf 130304812884133) (lf 1144014369366736950) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893198023) (lf 936849886958714892) (lf 13893198023) (lf 13893198023)) (lf 17114718415)) (node (node (lf 81605370723245044590043142) (lf 113258623926350) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915996881045) (lf 1022407284762116108) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 1044936278552674324) (lf 135804250415303) (lf 135804250415303)) (lf 136905708339384)) (node (node (lf 5972893719) (lf 927841584031383580) (lf 5972893719) (lf 5972893719)) (node (lf 1135011022429913260) (lf 124807187480602) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510321745) (lf 12752191664) (lf 6510321745) (lf 6510321745)) (lf 3260687)) (node (node (lf 6641602578041397330052) (lf 1080962874132037662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 124808529936464) (lf 13490512069) (lf 13490512069)) (lf 136905372803273) (lf 3178833))) (node (node (node (lf 1253511) (lf 126452763508764) (lf 1253511) (lf 1253511)) (node (lf 105015240155303) (lf 1135019264605683788) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461164236816) (lf 5682263785514463297550) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1085497268139327664)) (node (node (lf 663569) (lf 126452897726560) (lf 663569) (lf 663569)) (node (lf 135802102669463) (lf 1022401787338113038) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384921) (lf 7305658333195195957270) (lf 14564384921) (lf 14564384921)) (lf 139105000063196)) (node (node (lf 85232590831888008332066826) (lf 927853678659469340) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570650179) (lf 1022424878559035428) (lf 5570650179) (lf 5570650179)) (node (lf 57731139018789) (lf 1044956071641022556) (lf 57731139018789) (lf 57731139018789)) (lf 3244321)) (node (node (lf 8486322021408760414342) (lf 113256140750878) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980291) (lf 1022438074846249028) (lf 13758980291) (lf 13758980291)) (lf 2056429) (lf 3539291))) (node (node (node (lf 1812045835) (lf 138547525812254) (lf 1812045835) (lf 1812045835)) (node (lf 132503030833297) (lf 1144034160576036954) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586627) (lf 8117261024846317568014) (lf 6107586627) (lf 6107586627)) (lf 1859763)) (node (node (lf 14161191059) (lf 100059182252060) (lf 14161191059) (lf 14161191059)) (node (lf 833265998702641304) (lf 1044959917650018318) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14698504347) (lf 103365905432602) (lf 14698504347) (lf 14698504347)) (lf 1040497)) (node (node (lf 6241361941) (lf 1080981565829988380) (lf 6241361941) (lf 6241361941)) (node (lf 13758963909) (lf 1022435873809694758) (lf 13758963909) (lf 13758963909)) (lf 135805324288199) (lf 3522863)) (node (node (lf 15637881001) (lf 139646433230878) (lf 15637881001) (lf 15637881001)) (node (lf 51132458639373) (lf 5682263784414951669772) (lf 51132458639373) (lf 51132458639373)) (lf 8389501029) (lf 3457387))))) (node (node (node (node (node (lf 548875) (lf 3408241) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 1117024657037197342) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 7305577262904345001996) (lf 121509793849541) (lf 121509793849541)) (lf 7315497005)) (node (node (lf 11476770955) (lf 1144008872278605868) (lf 11476770955) (lf 11476770955)) (node (lf 1080961228892078224) (lf 1117018059967332448) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698602707) (lf 103365905334286) (lf 14698602707) (lf 14698602707)) (lf 8389566565)) (node (node (lf 14161240211) (lf 119852807471132) (lf 14161240211) (lf 14161240211)) (node (lf 1116994424494424216) (lf 124806382125076) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 68725987057755) (lf 103366442303514) (lf 68725987057755) (lf 68725987057755)) (lf 8389533793)) (node (node (lf 17044242358287) (lf 1080983764853276700) (lf 17044242358287) (lf 17044242358287)) (node (lf 56630687899719) (lf 15235252400) (lf 56630687899719) (lf 56630687899719)) (lf 9076870068535266394310) (lf 3424567))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 9372080992216517935150) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 8560027917512914272268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449927759)) (node (node (lf 774698310208405636) (lf 1144014369970962486) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1387172460461703204) (lf 9298240003512342544486) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 118761350267028) (lf 846766899831537684) (lf 118761350267028) (lf 118761350267028)) (lf 17114783927)) (node (node (lf 84023517546404981246148614) (lf 837765192095219740) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 102816351084699) (lf 138001461198870) (lf 102816351084699) (lf 102816351084699)) (node (lf 14698602703) (lf 103365905514532) (lf 14698602703) (lf 14698602703)) (lf 3260681)) (node (node (lf 11476983971) (lf 1144046255204073500) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 124807858815046) (lf 1646665) (lf 1646665)) (lf 108807751488355205353373736) (lf 3342661))) (node (node (node (lf 1171591) (lf 102263641554972) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 9298086856935755857978) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714383) (lf 891816089708183564) (lf 16040714383) (lf 16040714383)) (lf 13577312605488510992464)) (node (node (lf 783705509597364358) (lf 117656670437462) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 846777897163456660) (lf 138001326899212) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16577650887) (lf 1044939577087557652) (lf 16577650887) (lf 16577650887)) (lf 1024123)) (node (node (lf 12416393367) (lf 1080963973643681820) (lf 12416393367) (lf 12416393367)) (node (lf 105015911309487) (lf 1022431474957811738) (lf 105015911309487) (lf 105015911309487)) (node (lf 794713) (lf 108864269058118) (lf 794713) (lf 794713)) (lf 3277077)) (node (node (lf 1368103) (lf 1035930175722176542) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 127558584074344) (lf 14564270277) (lf 14564270277)) (lf 9150634525732254580904) (lf 3424599))) (node (node (node (lf 1384581) (lf 136348502523932) (lf 1384581) (lf 1384581)) (node (lf 105015105904783) (lf 8855473095452583051340) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178579145) (lf 828744804337893390) (lf 132505178579145) (lf 132505178579145)) (lf 811059)) (node (node (lf 14026940557) (lf 1035953267547095140) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 138001058480142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117012018962432152) (lf 103366442270742) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1720444884832141422)) (node (node (lf 119857170497674) (lf 1080976068271767580) (lf 119857170497674) (lf 119857170497674)) (node (lf 14161600707) (lf 1044959919126413348) (lf 14161600707) (lf 14161600707)) (node (lf 1062977070778040516) (lf 972891881070067792) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3211559)) (node (node (lf 7046766631) (lf 1117010363385823262) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 1130522267014070342) (lf 13893197963) (lf 13893197963)) (lf 1958091) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 9298122878036193493036) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323589) (lf 8559955859918876213260) (lf 130306155323589) (lf 130306155323589)) (lf 16175177901)) (node (node (lf 13624270987) (lf 1026916381478387758) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 1135033558256894048) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 8560226076996030562318) (lf 14698569875) (lf 14698569875)) (lf 8523800679)) (node (node (lf 10182728842672787832836) (lf 131948911771676) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1414197357163397146) (lf 1022424877485293588) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 68725718605853) (lf 990893083426783258) (lf 68725718605853) (lf 68725718605853)) (lf 991345)) (node (node (lf 794655) (lf 126450683084828) (lf 794655) (lf 794655)) (node (lf 98531217821732469624815622) (lf 124807858749510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1908841) (lf 3391803))) (node (node (node (lf 172037) (lf 113258757996549) (lf 172037) (lf 172037)) (node (lf 103915728511141) (lf 9298194940028278063156) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920481182758551622) (lf 103365905317900) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16175194343)) (node (node (lf 918828891648401540) (lf 1144016568860000314) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973740181) (lf 9372081028500401651824) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 103365905383444) (lf 48934106488855) (lf 48934106488855)) (lf 2039929)) (node (node (lf 963853893275631750) (lf 837768490630152220) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224218816401005428890) (lf 1022435872735952918) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139652608213198) (lf 104465954029606) (lf 139652608213198) (lf 139652608213198)) (lf 3195149)) (node (node (lf 55528357437477) (lf 1026915279751708702) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028807) (lf 124809066774616) (lf 7047028807) (lf 7047028807)) (lf 132506789404873) (lf 3342663))) (node (node (node (lf 335889) (lf 119855827861532) (lf 335889) (lf 335889)) (node (lf 1433647) (lf 8412643151291691417676) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 1044938477039058956) (lf 62127843434573) (lf 62127843434573)) (lf 132507057660081)) (node (node (lf 927837190347636870) (lf 119855693693018) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 105015777091763) (lf 1130512367516958732) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 828747003898052630) (lf 1777753) (lf 1777753)) (lf 2072827)) (node (node (lf 14564139161) (lf 981886979388424220) (lf 14564139161) (lf 14564139161)) (node (lf 105015844192430) (lf 1022408385884373028) (lf 105015844192430) (lf 105015844192430)) (node (lf 843875) (lf 127555966730344) (lf 843875) (lf 843875)) (lf 3227927)) (node (node (lf 88858040197222780681601030) (lf 927853678659469342) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 138002669486160) (lf 15638143177) (lf 15638143177)) (lf 892971) (lf 3227993))) (node (node (node (lf 1646737) (lf 100064484048926) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715651726) (lf 1080981565830070358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855378520966094717072) (lf 8117243010447808053262) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2023651)) (node (node (lf 1543675923) (lf 1144040758115811430) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 138001461133326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696388745191309338) (lf 936853186164686870) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1148555360443678910)) (node (node (lf 981886983751221386) (lf 113256140750876) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11953832472922519257092) (lf 124807187578918) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 990906279848018000) (lf 1892455) (lf 1892455)) (lf 3391789)) (node (node (lf 12416524455) (lf 1135026961187029022) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 1022438075651555408) (lf 1679437) (lf 1679437)) (lf 2056395) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 1135001672419639340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306960629957) (lf 828747003226963980) (lf 130306960629957) (lf 130306960629957)) (lf 16980484301)) (node (node (lf 42334217805837) (lf 98964972765236) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 1144046255204073568) (lf 12148170899) (lf 12148170899)) (node (lf 14832787653) (lf 792718206744870932) (lf 14832787653) (lf 14832787653)) (lf 7986798647)) (node (node (lf 10268876947) (lf 819749693805658140) (lf 10268876947) (lf 10268876947)) (node (lf 105016045559979) (lf 1022438071625023508) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718491165) (lf 990895282450038810) (lf 68725718491165) (lf 68725718491165)) (lf 3260675)) (node (node (lf 794653) (lf 139646433230876) (lf 794653) (lf 794653)) (node (lf 127007486173379) (lf 124809066709080) (lf 127007486173379) (lf 127007486173379)) (lf 57731273498665) (lf 3522875))) (node (node (node (lf 1220741) (lf 8925724700) (lf 1220741) (lf 1220741)) (node (lf 130304812916909) (lf 981884780768084022) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858267791) (lf 1044931879969292300) (lf 114912858267791) (lf 114912858267791)) (lf 17114718439)) (node (node (lf 43433863667727) (lf 1117004866834595916) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447589) (lf 1022398488668962828) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384967) (lf 103366442254356) (lf 14564384967) (lf 14564384967)) (lf 136905775325369)) (node (node (lf 1253401) (lf 1026919677798285340) (lf 1253401) (lf 1253401)) (node (lf 139100906021037) (lf 1022408385213284378) (lf 139100906021037) (lf 139100906021037)) (node (lf 17047404750) (lf 972881984257458214) (lf 17047404750) (lf 17047404750)) (lf 3162383)) (node (node (lf 125905692565667) (lf 95663954444318) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352521) (lf 124807724630084) (lf 5973352521) (lf 5973352521)) (lf 132506789388489) (lf 3408207))) (node (node (node (lf 79791760605869320014184452) (lf 125353251864604) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524510375) (lf 1026932871938179148) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553310987325458780586000) (lf 8117459182130410602508) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8892402629997261095088)) (node (node (lf 5435957263) (lf 125353251864672) (lf 5435957263) (lf 5435957263)) (node (lf 135802505339063) (lf 1044959917515800588) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900407449987383320) (lf 7674539171474529533974) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2072701)) (node (node (lf 50031738724379) (lf 1080966172666970140) (lf 50031738724379) (lf 50031738724379)) (node (lf 139650796011694) (lf 138001327095844) (lf 139650796011694) (lf 139650796011694)) (node (lf 1859747) (lf 936857585956028486) (lf 1859747) (lf 1859747)) (lf 3244315)) (node (node (lf 127005338427555) (lf 1117004865827602462) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107537483) (lf 1022425980218163268) (lf 6107537483) (lf 6107537483)) (lf 109412288176133264657432618) (lf 3440987))) (node (node (node (lf 7379454317793767374980) (lf 9060483102) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030849709) (lf 1035947767908532314) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 855768601125404686) (lf 1728595) (lf 1728595)) (lf 2056403)) (node (node (lf 10134659219) (lf 94560953024540) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297241) (lf 1022435872199081998) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832853195) (lf 846766900234190874) (lf 14832853195) (lf 14832853195)) (lf 8523817057)) (node (node (lf 15944730714125) (lf 1117005965339246620) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931139) (lf 1022424878693253158) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 8117540284307098763344) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408175)) (node (node (lf 15637749925) (lf 131948912312350) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140421) (lf 1044959922884509788) (lf 51132727140421) (lf 51132727140421)) (lf 1941613) (lf 3309929)))) (node (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 1351139264859291684) (lf 981880382721572910) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 8707854109071898132676) (lf 7969687071156861091852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584211047)) (node (node (lf 95117487743115) (lf 100064484393014) (lf 95117487743115) (lf 95117487743115)) (node (lf 12550824099) (lf 9150621013826612281444) (lf 12550824099) (lf 12550824099)) (node (lf 14564237461) (lf 7674539170375017906196) (lf 14564237461) (lf 14564237461)) (lf 16712130775)) (node (node (lf 1237015) (lf 94564442800156) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 1022408384944848918) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353243) (lf 8560226083593100328986) (lf 16980353243) (lf 16980353243)) (lf 3383707)) (node (node (lf 2617548835) (lf 1080990361923141660) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 15235252408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66528037642341) (lf 3178821))) (node (node (node (lf 122887) (lf 98964972404764) (lf 122887) (lf 122887)) (node (lf 130303739076749) (lf 9372080996614564446262) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197967) (lf 972878683977744396) (lf 13893197967) (lf 13893197967)) (lf 17114718383)) (node (node (lf 96216999387275) (lf 113258758144078) (lf 96216999387275) (lf 96216999387275)) (node (lf 846777897163571364) (lf 1022408384273760268) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311441649815) (lf 990895282047385620) (lf 119311441649815) (lf 119311441649815)) (lf 136905708208312)) (node (node (lf 204821) (lf 981884780365135900) (lf 204821) (lf 204821)) (node (lf 138551150198964) (lf 138001327013914) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510321745) (lf 114361558761552) (lf 6510321745) (lf 6510321745)) (lf 3326223)) (node (node (lf 8412490009117514285188) (lf 100062001020958) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 138002669469776) (lf 14027399367) (lf 14027399367)) (lf 136905372803241) (lf 3211601))) (node (node (node (lf 1384583) (lf 126450682527751) (lf 1384583) (lf 1384583)) (node (lf 97318524477583) (lf 1144026463994642508) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595533) (lf 828743704826249230) (lf 132505178595533) (lf 132505178595533)) (lf 958547)) (node (node (lf 9731956877) (lf 138547391594592) (lf 9731956877) (lf 9731956877)) (node (lf 105015642841255) (lf 1022407284896333838) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043081) (lf 103365905399830) (lf 136903762043081) (lf 136903762043081)) (lf 139105000063164)) (node (node (lf 85232590957988797898440714) (lf 981896874993221660) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 97322144410151951708749891) (lf 1022425978070679588) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280644) (lf 12752224440) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277089)) (node (node (lf 8486322024707362447494) (lf 1026933971449659422) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14698520779) (lf 1044959921273897028) (lf 14698520779) (lf 14698520779)) (lf 1941707) (lf 3195229))) (node (node (node (lf 1812062219) (lf 783720902088310828) (lf 1812062219) (lf 1812062219)) (node (lf 797232803100295312) (lf 9150621008329054142554) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761491) (lf 846766899428884494) (lf 1761491) (lf 1761491)) (lf 1728691)) (node (node (lf 10403111059) (lf 102258473943068) (lf 10403111059) (lf 10403111059)) (node (lf 1116994424628740264) (lf 1022399588717477908) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 120410684874907) (lf 104465417060378) (lf 120410684874907) (lf 120410684874907)) (lf 1040481)) (node (node (lf 6241361933) (lf 1117010363385823260) (lf 6241361933) (lf 6241361933)) (node (lf 125907840344261) (lf 1022438072832983078) (lf 125907840344261) (lf 125907840344261)) (lf 135805324288167) (lf 3375413)) (node (node (lf 3154485291) (lf 1035953265466703902) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 792714907673067532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315693645) (lf 3506539))))))
set_option maxRecDepth 524288 in
private def p29931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd444768891154a228a460c6510b1e153436286770cda17bc2f286d5144601dc6d48049008e22b447688911136133422486250d1e080c14688cb11820c2c518ce23144f38cc3c94a2384fa1b5419e86d10daa399a50ec5590da21b5447a8a31147601dc13e8a1d144e0bcc5114a278da2289c55588f51c8a28fa51dc6d1144e2aac36a806b05ee396c51f8351154928c636888f50daa156413c827700ee287417d8a23867a07145188a1783622d5a08fcbbb0ca216b42df858f1516153473586d30da217bc2f284cf023e2a0447a8aab09b6139453a852f00ee11e407082790892289c1c286290d2a12c46f885748f8f1b9c72488c08967205c397411f8da6047c37f8a7a823f2eec35c85ad0b7e39ac36886c50cf219b436a86ff151e1394470807704f2288c13e8a170d1e18942678de50dce071c0e688291476204c17582e70f8e047c73084b314e139b603b827906a13986270807704f20d525ddce6b0da219b42f286550ca61af473081f901d22eec479807711ea398e37f88e091e71b4447986ff11bd2eee3688bbb17931bd4471c70b11c52eee074866d0d7a07e4730807716eb1b44472c6f50e162392552c1cd16e92a2e73586750cda17945528e63151616d432a86530ace1af40fc80e9007601dc6de8bc90bca19d43368589009a1b445dd88f18dea23c25e4c5e50cea19b42c4804d11da2eee5e48b710ae62eea735c66d0bca16f43298e6987961aea733c3551769399642d80769cc739842da8a8a9cc319b435d814f0d79397e46b88d900ed39160e68e5c954b3914545caa50da22a2a72ec6d10daa0d4472e47638ec61c8a72ec1df16e92a2e37a870b1515396e025866103b60bdc0088dbc9cb3135c393c0570e4e1f4272bc2b9067d394672887249cab0edc0a1854509ae1174729c7cf1ca320443e04e4f84fa01da726c5f10bca36f403b804704e1391633a85e50daa16d472286550ad208bc19e4e4b8da217c42f286d506aa0d4c17a82f305ee0b4c19e82770cb2195413685bd01c601da724c82b1c66388a723c14f00ed05ae36986d502d305a40b54aa58da22a9437f8a8882d300740b44e458cea19b42da86bd056e15a2721c30f0f2e13ca701c6d10c7e380a720c6cb051e056418984ed0f2f1e5c3cd87dc9c7f1b4435186370ddd37a63698de89c27384c3774e3d90261f1a71dc14f03f238e607480769b2b1b340ab850d1b2938de3cd87969c6b1e24719c8090fe137b62eb8ded0f2538c623888189bd71b346f54e2f8d9a05642774e2d81d211d403a82869c5719f42fa4e299bf217d22bcc54f0af1389e07080c89c4b17ac33d85009c470e242ba4e218c161b7a70fc1f9060d387622f8448891f0f2403b448d87be120428e850087d71b54246832f091e0a7c15083ea9c3711e42754755902a1d5270cc72700ad123636a85f30426085424644b388f212ca70bc5810b8d1c7e38f876c9c2b18343294e138ce60ca240dc7fd0bad1c6638c881a9c23083c2fa4e0f8702107a3eac8250fa9383607f81349c17120c2428028850707ec13f4281850601b41404e098c6617d2703c3e707c600a2702c3db1bed380e1a586ee9c030d343774dfd8aa6155c0ed47f98e3e1fe42eb47db8bae09443fd881d0eed1c6e38d87da87d70fac6fe4dff812605846fec3e9005137ee1f083dd00510da60498369020e00a26facdf5105137e62aa855700511ed640487b48eeb1dd441288049bef186c6e0477d8aa218546e0471d8e3a1df26f2c6c91bc91de63bc8df590261fba6f9c1ff04a115e61c485789be31fc440487c89bdf03941424de583fe1b9c6f282509bdb20243fe4deb851e0c2a6f4c51f0db9379e3ea882510311dee404877a9bcb1dec404882a9bc7076431d81dc8e4f200c3934de186c20e7a6efc03903d606840e04ddd85aa0bf26edc04b03da09740ec40a7806a08d40534dd98e86375e40b875a9bab03f407d86809ba70a4c1944dd1825a1ab40974dcf806e0a4414e811c896b12d425c86809b9b00dc0a580769b5716041e18daa8b07154c2c185f49b9706840df4dc9809a0d941ed839c9b8f10cc2364dc58aa215541c14dc38c2618342e2426584ca0c940d382169b831b5410485f49b57012c6d54dbf85a609741a74dbd809607bc03b4dbb81f204726dcc34f0c7e0d4a6dbc16502ce0c946dac4fd0be936ce07c814b023936c63698d97015236be102861b1b5b0f7c2fa4dab83ba009c1d044c3898e130c3404da9809a0f0c03b4da7846a0a1a6d2c1070902059a6d1c5530da21a8c3404da18476365a6cfc2c505f9367615b82fc9b37365c054861b0489366618c81649b2f00d40534763902e1d8a3d4c1eb009606840ee4661809607b40ef465f902a1ea22e6c6c70b9a13bc18687d50cc21c7c40c86d88b9b1b1c3c687950e3e1c6c40c87db09da13bc32f85cd0db1363636683d702ae363438f878d0faa3656188866909e136363d88d8c9b271b3c30886de9b230f3403b4d8f901a204c3c84471904a1e32235c46b00de11c26c6c5490801362e14982c49b1315442b34d878d5a1a026c2c3c70d750c4e0ac83129b0715441c0856c9b0320743c74d7f851a0c2a6bec3c90b910c0639b88150f790bfe180807105fd35ee14783109af31b2c0ac830e891f140433f832e891b1404246848f0051170e0358071050d17062e080750b85) (ReplayFast.packedGroup 6 0x206245cc00f001a13f40b74819806e00d4007800d02ca206464d8c61180605cc50d4819801e00340b28035143a1ff60b8817b18310fce2fe854d0d121b1c01a803b115e1ff44498203051a0c2c1e8878d104a1f9440c855f0db2140c1f984271171288e1a488e29437060c41b48c3806a00ec3fe83d10bea18cc32588c30846286a50ec70b10a1286e1e988b88ffb22bc4498203051a0c2c3148dec8fd31ae425343f583621fa21f8c5ff0d1615343668203051a0c2c3c68793104a20243f287fd0abe175c1fa83f115a123d60e68d2e918b38d446248f38f1a20943b6821e91e332a40bd8c248fd318042a6868b0516158415387e910121e0a476c299068e237e1a2832891a70d0416248cd8d92189437348cb806a00e413b8205048d1dfe3bf82a6918b0a2c16548c18bd21962456c77b0f25229e6c7866a914700dc01c889b85220bcc161489183ca2e0243dc89100ad1fc602b889101391fbe031806704fd1ee631886ee8ec700d401c86550bd2091a39bc03900763484699855d1a611b1631785888cdb237c0c7887a8bcb15442f245f18fde204c3dc45e58b6a159a00cc01911e6006437a86d111c514e601f88150e6e02ea22dc6d10daa09841aa401995162eec00c85f11136179432c8e6b0ec614e43368e6b177616fc2f285f10cb22a2c00c889b0b5a156435f86d10daa1c2c22d827904ee01dc17d833d0d8a2ed222dc6d10daa190c3f880e100ee373413f813705ee0d4472e8bd3176a2f3c5868043076e08bc06e802f08b62d6c3e081e50e4b204439280568fe31b4436a88a300ee0bec17b87f08ec31f140ce87990ec1228e36886d500d609f446088a3179e22b45df48a3807e09f403586d5114e228c0c28183176a2c9c5a0833d01fe0bcc09648c184fa01ac36886d515d62bbc456c33d05e639b2453c0e501a2190c01f88a317a62b241db807b08b60c0405d48a384fa034403586d10daa190c73682f305a6071419e8b7117862d5c0f283b7028600c422d8e5100ad1d8e2df86d50d72139403b827d06822e820d9c0570ec606ca33bc25d03b514e67358bbb0b7e00642f885e50cb22a2c44d8539085616b41d18de10cda1b4433b86d5096e1afc36288a31b9a129a451c6d504fa28ea362c35506a609e417b80768a731b1429c47cf8f961d2e40a874a8d8b39ac5dd85bf0bca17c432c8a8b0032226c33688ad114e1afc2c786770c861abc25684cd028e01dc06880e501c21b142f88bbb1516006444d8bbf1c962f3a362c6870bfa153436283ab085a2be455a8543028613543e788110f82228a453c5bf0d7214e4270807701c2229a456cbbb115a1ae45d448ad8be22f8c5458bbb0032226c2f286590d0e17f42df858f0a9a39ac36286770cda190c35786bf17ce150c1db80dd028614e425684cd09aa051c3e78077102203943e08acf114711741fc83fb114514e621586d30da214e244dc5e50d0e17f42d6858f0a9a1b4436286770cda17bc0248047009a112444d86b9099a22b4478862711821a5471187eb104a1f9440c855f0db20db428184a290172074405866a91831bd4466489b8bde011c2f2804d0892226c456c6d10dea231244dc89b008e229e5d6842d15cd226e0268ba88be32a2c00c8bbb0b7e163c73585f111362dd433686bf0d0e17f42a686c50cee373425384a506da140c451c55f0fce204c40f86d890570674415874e912b225408788a18f9a1d0e40b874291372eec00c865108d2226c2a086f50da61b4453e850b14bd226e5cd86d30a4922561d984d6912312cc39145f191361ae432885ad0b7e1b4433c866d0be2179427280770092011c025826d05d6224444a88f1039a2db244ac8a10de6229a448c8950de6223208fc0ef024900665dd85ad0b7e163c5458e6b0da21b1433c866d0be2179408f865900321afc44888a309ca01da451c66d0d7e226e36986d108ca136c297472f9bae1cba448c54d0092011c02588f511da09b417586250d1e224445181cd118215da3c3c8130f0d006608f8b890032198636a834080332eec35c85e5023e19642d685bf1516156473585f10cc2226c07382490032091a44dc6b90a9a1b4c36886c50cee19b42f885e50daa01dc6d48dbd0092011c46988f5115a23b4266826d0c4a1a3c4658a2308f20bcc373889b10520a34406c68b0f1f204c406866a80331b4c36886770cda0adc0e08027003201dc2328b8b073e3774266852e8cc317c436a805d05f60bdc330878f03ba068419f8244942f20443e74a0f8eb2283640a8736905720443ae478f8da217c42f286d506a609aa330c6d10daa0d445c5411f977616b42df858f151639ac368866d0daa194408f86bf143a198403582fb028e0bdc3c782770fe30d4436a833f17691e3e2ac827f038a1fc436a833d176a09843c747f18daa0cf450d8a17145d1e3e2a686c50cee19b42f785e50daa209c415878f0fe1209e3478625104e1332460cdf50dcd20ae34786250892209e1c286e71bea15d23f8c6d5067a28a450b8a0e8f1f1a3c31286e71056209c404881d0fe21e3c7118a47141a28cc3e3c2011bd519862df85ad0cda1afc50e86510b1e153436286770bde179433082791c9a01dc6d48261009223b426684490c4a1a3c3e388ca8cc316fc2d6866d0d7e287446082f30cc2288c03b827d0da21b541a88a3b86822ed2511c6d10daa)) (q (ReplayFast.packedGroup 6 0x22961fa81b11a5615cc69048a3840a038c073826d0f52091a44fc365073d227633786ba9133023c0644897808e012c13648938aa215a435e81f50fe5222e2da86ba910f18040d8821e9107155c2f681c1048d220627286be90ff09f41f942f585ee0bd22b3cd850acd21e634f84db0d7d21be23f84a690db314c0bd8cc490d705c40bd8c20908705240a386be89c3138426647fb8ce61fce35d86bd0f1b053c17e477f89021a0217ac2f500ed1cde35085bf05ea1af238fc015002e059a362c6c50312063c4ca46c593f6065c489466d8c66117c32c45e589c61aea1f9c63308ca1962033c6330b7a118c32940638a9e18a434b81cd0aed016638f878c8057154c36240138d361ee2008c66d0dea19b401d85e500ca018c03380690e6e19b4385866d0a9a004446587f3003200ac3bf88a311c61a6c3dc8635113e21d400985ed04b20fcc32a858f00b214ac29488a91106236c45e88c70f8e1a5c3138a3080b3003c006816f1085004e336801111961fcc00c802b0efe228c471869b0f72227c43a800f00ca01640968635002601a43fd867d0bea0fcc435852b0a52236c1ce88bd118e0e24090834119d521ae43a88b910870d044678037006a22a442881590ffa326a3fdc0370072234a3f9c0110cda2f243c5c69b1c0500ae33682a50022232c00c802b067a1e2c38588cb0076179444187f30362235a3f9c065054a019c17e80391a511e2e4658635007617943508e0111aa1b1c2fe86f50f151e0e3c1877190121dc23c5c8af110e0a340d8820111e60c2a015c66d054a00444658019041e00ac3c587f30ce6237a3f9c0110cda00ec2f28e0311aa0044701866d11961bd403282a500ce0bf4452888707ea163c35e478b86962f221f9c6350b5a162412e88c28057004410782a51196006447640118cda00ec2f28019002200ac1f9866f0aa61e2c1a787b90dea21aa39bc70b1cbd0fce008802b054a0cfc2f1867b0bda018c01b8035007200ec033824b173e09fc3f486548057004433785530cda00ec2f2801907e61cdc37a87f30f7221b42a9884300b2019c6fe803700561fec4738319039a2c1459b817110ad00ae007806500b204b40338dfd0aa600dc01a802b007200ec42187fb063221bc0e6887890df1abc5828abf16ee2d3c58f8b370e16157409d817b01ea22545c08b6b0d722df23fdc55316de1fec0e688988e6f228c27f86f511390fce008866d00320fcc37a866f00ca0a9403382fd0d7a163c2a9803b0bca287443f866f00ca0a9403382fd007617942a987370f722e7c18c80591bfa00340318059018e0194152806705fa286a1f9c66d002219bc00c84ff17910046336801907e600423fdc0370072362a008c6f50ff6016403380110f160764362803b0bca288c435c05900ce00440ec80390076229444988eb11de0d44457854d0c521a5c0e68d351a46080c2ae8deb144e15da3fdc05900ce00443c581d90d8a1fcc34d87b911160164318806700220764362803b0bca018c01b803910861dfc14982c506660c5c13f85f50caa0f442c7886b0ff62202435c70b11b51fee2fe854d0d8e18a434b81cd0aee1fb440e87fb0bae1c2c0ff8882908721bc0c488428fe70164033801103b2018c01b803500722294449889d11de0a4c0e682c5066609fc4358c2902f632aa3c5c8a30eff1c2c44b43f38cda1bd41f9473780ca0a9403382fd00b200440ec88a5112623ac477828b0a9a18a434b81cd0e6e0b2c2c7878b0aee1e6c3f943f380b2019c00883f303b21b1403282a505fa00643bf8a23114a0d4444988f511dd288e34d834f0f71222e385888a911f080c6f54889840635fa3bfc05900ce00441f981d90d8a019415282fd0cda00ec2f28063001e003400c8a1d04fe1dfc34d86310f7219542c780c71b6e286c43fc88f11120fd443f477f8efe23aa50ec05900ce00440ec8063006a003401c82090496288c34d87b90632031c50d886d907606244364a1b943a286c43cc85d031221e250ec70b113d286e01b81cd143a33e450d8c8294470164033801103b22294449886b11de073451146c58b5a1a743624a23806e00d4656817b1855287667c8171195923c611285f487e719b401d85e507e6220246ac6f511d522160e3825091031c2c46b43f38d4219b4152806300ce00641f9827f1186235419e86f500c6019c13f85fd0a9a00e444081b11a4d2206008800d042e1b1c443888110fe22143188203051a18a42fa830b07a237b246ac4ff0dea1dfa461c5ad103318bc32a477f80c6019c13f82a50072221c0d883451a4d13fe1a487b887e719b437a80190cda0fcc27f86a110321ee43bf4819803219b41f984ff054a018c01b8035001e003402c80390efe18c40638db7067e33dc6538c7f0ffa286a3bfc6890d8e224c4578203051a0c2c3b1c78d104a1dfa27fc6a109fe1bd43dc886b006e00d401c88f089ff0d245e443f38cda006440c83f30d421ee427f85ad0dea23ba27fc6f50f7228721f9c6a10f721a2427f86f511861d8c2c783f2918717f42a686c70076230c1f982250aba35a227fc5fd0d421b1c01a803905320824198824702a21bd44358a1d0c921a046e0847709fe0f4446a850f0db2379c2784a1d90d600dc01a8a1d0aba331c0bd8c54943b00dc01a803b198605ec628481980b219b41528063001a1bd451180c7067e) (ReplayFast.packedGroup 6 0x83c1984dd38f9e134a577caef0dbd374609086991b65372e34d86ba9b8b186419b86de9b7703fc0974dab9b562aba697c6f51a5d36ce14582cc9b630bcc6c64dab8dea1bfc54a4da78d4e0d243774da58bd20cc26cec34f0ddd366e30c86de9b330a643404d7f8d4235fa6cac1ad06da15b26c7c6f71321363614882c0995332a436f48138d4e18fc4094d858536076a189c203062535fe17986be9af70a4417982be9ad30814124426f840a09ba69ac2050be934ce0d882a69a6312643404d2f8e162a5a694c18f1a5134ae18e86809a5306244c84d239c0e17d212ac0b707a6095438e85d6915f22bc1974d218d12181436c4cf9810600a2567c69d0b19180e3018ace955b05140964a93839a0942378c6f30e062ab226fc4df0e061bc454b44df955a1bcc549406980d2137a67bc0b70c5a094a675c7250e75331e3cb84ee998b17cc124443187b202dc316843099870a3c1864cad829204ca655c3db0a61077e0f781de995317642f08816934b26444d287031345329e0b18161064a38a2641c06f070531fe23f84a498c30ddc2514c5585260b02629c31902d1314611e85f4985706ec614c6150ad9309632085f4984308241944be785261a025f1c08d019d2f4e10488ea979f021c6cb4bcd836a09125cdc69d0aa60e6c23f887909b62e6a5e4c1a503792f0e071826e977f0d841ce4bbb88fe128a05fc211017e09ba5dac38309452eb60f881d89753291c1c184a702962e866ea82af02392e6e34084cd02022daa5c5c36f0f4e015a5b8c6110db9159e2dc856689bf1a7c26f807500e601bc5b8437f8c260dfc6c4466b8e3619aa5c0c08b018d2dd61e786be96e31aec6d483c908fe129c26680f702592db619a834e96d7051c0964b5b83fa17125abc1f905f92d063918769039d2c9e0a5811c961b083c1944af9851a0c32577c5db0d012bae04580ce95cf375408e4acf9bce1b62564c74b0e2d2ad63098e0e943b022c50e4aab81160322404c50507ae2022552c50514712a2e30983811b11148630b85210db92a0607180cc94eb185c36f4a71896e139a523c617147f148c36e4a3b88f2142c51cc3d709d528ce0fd85c494630f5c2774a2f8bfa1b62514c0e1019927061b083a0904f270451c818b128d1b263648826944f14346c647f1805a1fc2511c6cd1c85233e02388ce914709d445148838aa2220a444c3d71b2921ae01a8db0904b00d46cd45678aa2159a40ec0dd1ca9206e34a8e22902f1b4470943138d9a0c4a40ac4031b8d1dfe369877e89ff1b4427f48138da23802408c17d10d5203e3668888823f010408f4677809619da270c69f09c120263658e1a9007188c6f948018796371a3ffc1f51b391fde0428d988fd702146d247e781ca369a187c6cd061d157e2a6855e821b00bc08645758a9e15d21b8c03306e10dbe019836e86e700cc1b94099805a026204dc02d01350276016809c824f0104093412580820492091c041024504460178110817300fc05c40bb807e02ea05ec03f0179074602181d083a7010c0e941cf8086073a089c02f02250dd60198374821f00bc08747e38d9a35ea1c6c04507190e3e022838e871701141c54391808a0e422bbc54f0aed1dbe40e876e8f8720943f5400b9006002a3d2c8030f491cce40187328e7b200c39e47ad90061f0a3d1c8030f591e6e40887a28e9f20443a7474590221d123b9c79b0ee51f86404881a86bf204c1af478190261e023efc8130fcd1e663cc87e08f4f1e643d347d38f321f4a3e2c7990f891ebe3cc87ae8f431f8c3fb47698fc61da238ac8170e291e7640b87de8ecb205c3d0472b902a1d92335c80f0cd5175e40085d68e531ffc2eb435f8f3a0d7a02bc72b00ad1c8e39480568e431c8c02b47178e42015a005c71700151c5638a800a86171b34185430d8d9a0c32188c6cd06211b6636386d88dcf1b2437344ef8d9613ba279c6cb09e513ae36584ea89db1b2c27644f18d9613c22b0c54d0ac1227e026889e9133011c44c487f8c1e21fa009c6d100251ee636887b8943b011c713466d8c1a19b200cc6cf0031286e3678e2091eb01246e848f38096378a053c0e5014d23be0268de091db012470648eb8daa374a473c1eb1b950996048826491c700dc6d948df83e236aa46dc0371b75076602581d883b7012c0ed41dd809607720f0c04b03c10e8602683a0874b01341d2439f809a0e7a1cec04d07390e8e02683a28ddf1b4437741df8096077a0dfc039037d0cc636a83308a031b4c28046e18d9e1b82056c035015902a601a80a88357155c0d5436b8aaa0daa08ec0370239032e02380ca819f011c067458d8aa61632097c049025d04c60248130826b012409a4133809204ca066c0470199031e02380c68193011c06440ab806a02aa057c035015d04b6024812c8ad315442b4456b8aa215aa2c5c5530b1516262a985888b0f154c2c341bd807206f20e2c0390389070601c81c0838700e40e1438380760e0a194c6d506510cae36a832a865b1b54196432f8daa0cba2b6c5510ad91b8e36786e28dbf1b3c36f46dd8d9e1b72246c6d30919235e3698e2491ab012c6fe48d380763712467c0c7011a023c2fa48cb89f205a2463c3a10aaa0d9c34048bd8d02042445448b98a922f32457c5ed042a084c3408489091600a2454c5ed115122560a08033112922a62f580951bf1))) (q (q (ReplayFast.packedGroup 6 0x63c389890e81e7154c2aa84b7074102060cb80810b1e16f42df835d0a9608d413e82770ca20664079834f117103ce2ab855303b619bc07981cb07e2217443085950551072e337883f108216540e540f38cde20ec41e80f30b2b0bd44218f030d7d0fc62c7862907e2165472e86b90fd3151c2a48bec8b2b19bc2f580491086123c03b8423109106662ab855303b619bc4238927125e25544228077108615c40cc89388ae31a5c03181cd1189152e2a885570b7e07042de85e30cf617b42aa86590a96091a1aec5bf0b7a163c2f1867b0aa2155442b8953126e0a341ae86591106152e20980e701520e0c00e8b83164e1fa21aec55110b6154c4cc88570cde155c13e827700ee076c495884304060c2c3c98e3300c6250c0ccc2f71cb9020633785e30bda152c2a8855304321af435d86530caa3c7c0a7849d079608d413e82770fe603cc0e582a90c520d7440787930ef6389c0cc808110ae39920ccc2c917aa2b5c58c82d5033606640c78b3301de048c03d874d0ab712cc04c435d908e211478342a990ba218403b41cb907e210403b40f3907620f403b40818d160a342cb85950d9a080c314880f0f261e443bd878104a2389c15482a70086072c2b8802f027e156c0cd878f0fc21c84079835d01021c52790ceef1e42063c4884f2784f607f45c14f25881a3c8e1e283829e43065c7774f1f84f607f432a4f1d8c321b7277bc0371ded3c6e2a885531e3326744d1859113413c5e1e280e7082211d278ac5510aa6018402f85c49e272fdc0ba817d1df22d3458c805d11b53c467888ad502f62c5a788c17d02fe2ada787cf0f15aa05ec0b98b171dc22d2a787c17f02ea05f455d8ee1156d3c364c7859113213be65fb81751df13a660738e989e1705ec58c4f098dfa2642783c14f00ee07e40fa82469e0b039c2364f038cde19f42a9855700e2053c0ed82ea9cd319bc1e68e689e0307d40e04eff827e079c7554efd84ee1952777c3371dde25440c489c49ddf0ce430c8eef126a1b74281851f13063bf457c87950e3613bc1eb8a4712c13bf60ac89089ddf1864777815702a61b7428f89e89df707f417e4ef9969a2fdc0be817f16322b5c77bc0f91deb02146fc4ef380e601c42e24eef866e0ce430c86dd11963bba778c7dd1c6e0c32777c551031227cc4dd8b390d160a3457c82350f222aec3c0817b055127e64c9818913f13bb607484729c2f0f0c70b4dd385fa0c1c16486af1ba6049a393c72709a13bae30a8d889c2f07c470b4ee98f4a1f42773c1ef03b93b960728d9686530a7c1098328975b16345d685869dc715b40fb8d889dc3053446d464f81ca03a4211464b8c9e192c2fa4edf8c5e16b43294edd8aa61aa447c4edb894e10642524a3b8c160cd436f48f988fe1a0232ecedb11f1180e51d850b0c05196e32e85d90cb5206e2a7881a9db7063c4944ed989f60faa76bc6a11b331b546cc4ed585320ca2769c7f90ed907160fb81c49da32c9c35f4ecf87920e0a766c52b08d50b363c382cc9d971b443538d9585221a023dac7b50ee20ffc6ca821e9d9306840ec4ec787be0fa41c14ec58aca129a761c24d049206d410580289d830e0425440118b7e004403b4ebf8202040c75ec6b30d0138361d0839d1b92383275dc1470d721adc2c482d902623ae608181010d013ade04180df1b2e02a472f80c71b9f0f6c3208e8c91eb051409688f51b9e1a02567c0ef022110a62e28acf0b95108621485df08413ad620e840b0be91d8606e876108ad3ace14a829b05f93ac614f8213065d3abe2b981d09d5b03743e084570f5f10ac72f476b8ae607441c887af0ed5073e39581cf049e031a2bdc02d01b61c5a222c57b088a0e7a25ec57d097a0e82755c0d9005a010407787210e863aa204ec17b01393aa60bd810e9d4f03c40b8810e9cfb0f243068e7c9d4b0d6c1b74ea38b923a8603884e69d3f0f341e5807500e61aec1824e9d81d211d274dc06b09cd3a6620984749d2f039c2394e9585da11d26eec0711bb93a4e1e183a29d2319c42524e8f8bb2179c2124e8d8c3634d2745c07500da11ca29cc07f0a713a261d787249d0f177c2f982449d0b186437142ed880a10542fa42e585da19cc1724e8383fa0f3c35c85ca9d03139c34e86809cff124c3404e7d8ac60e0a73dc29d052e0c0a73cc1050d0139de077810e9ceb06940e04e73856a0472738c10d00060262737c57d0b8d0b4616e82d10d0139b621a84c9073939ae04280a89ccf02440b3446f873e16a4237475780d611b23a7c0f502ba04943a787569cc312dc1ce4e5f8106037c0644e5d8cfa19bc1754e5b81ce02a272ac1f303813946285850f12c139360c2813b1c8a03d439d874f0249123e01d848e9c97382c2534e4982960ae41834e4580fe02ea721c3b717e138d60a582c49c57148c212445b81c2098422d88ce8f430b5409945a78e461e842d34e2985aa051c1824e278406094a4e0c3bd1381389611881be9c470984070827e9c430b4c12e81de9c371b5410786411c560cba709c6d50532361a1a3c299068d383e3a1874c9c1b18e42fa4e01810a059a6fec08b02cd37d606f80ae9be70cd41498df18dbe178419746918c561a443734de78696083c70186730661369614c83491b4a369a6f2c32b065a19cc2f486ee9bc70a641a4832a9bc31ccc3a34ddd80d60a121a3c3471baf) (ReplayFast.packedGroup 6 0x159427c85c70d5214c273dc3c91712053c35c8fe51fe239ec1628edd1fef15942e34feb81da014408887470f4a0b7466f805503c62e241ad8feb06e6352c2ac814f0d723f941e785c71cf63b727f5c35b00aa01447f58acf0ab21d1c3d283729fd712bc02a8051159e1d043a387490cbe1e943e984d109a61abc7f54ff5829637547f9c6b506053ba677484d09fe3053c35c83029fdf16040ee4a078c8a281a7f6c5451a920efc21a839c9fd305ec7d98c2e9fc3053c18242db9fd2349c0f28d2d05b63f827f5c05503c60d6c1c5838f06de15bc22685c7079a35227f4c2c905ba337c02880ed004a3f8435582db0d421ab469681e71a9e3f946a58fe71a8e12bc093874d0e861d947f482a5057604446574fe980aa078c01181c10ab215946a2835b06e53f9e1e183a09fcb053c7f1c3cf09cd3f8614e8b87171212143404fdf888603227eec1bd1dd607027ecc64508b93d5620c80a885bb2e1c5c48f551a760b7475c4f5583c634ec0a382fd1eaa2e1c5c48fd90d563ae27ecc1471eaa040c0f18b8717123f7469681e51fb2349a7eecfdd1a9e3d545c38b890afe3ae27eecf550206078c5c38b8903d2079c6938d2d1a760b640a38fd99f461a741824f5583c6008c7ec8d4f03ce34b47aa8d3a9fb32e1c5c48fd91d713f6e0648c869fb303dc08081e30582051c16e86b506093f5e1f783f91fab02a46174fd383c61d2c32f80ed004612bc0938391059215bc0e48fd183ba34b27e7c1850306337c07f8cfc9f9b10442364fcb80fa026a7e4c3ab071520ae09d8181105604927e3c1fd00ed3f1624085009f870fec1fc8d4d1f83126c6a24f5982721e8c7ac4fbf8b6a182432a4fbd9d7204ba7ddc14f1b793ee606c80d51f6f30bc2ca8c869f6b1174384851a9f672e1c5c481851f633adc6434f7581de3dd27d7c0ef00da3ebc08882a51e3e34ea7d7c7410e963d6416483051a753eb604180df01513eae20880a885af0b5c16786809f5307dc6d4430783fa0c1a7d3c0451d113e96007801700ed0036006801500ed3e8e15686809ce312cc7384fa187fa026a7cfc06b00da0b3c15582fc9f3b010409c8f529cc30f2c21a8e609f371a7c34e83a0971701141ad8b8a9f330ab40e04f9783fa171a7cac6390b113e4e15c8b269d4f04fc7534f91820e12040b64f8f8572238a7c6c087011217d27c0c4bb1f013e2e2b283829f1310b405d4f87830e39127a9c02f1ea53e160178141076e3d4a7c1c35b0ae60e322a5c60f0a953e060a48dba9eff037c6cb425b84b6098c2fa4f7d874e01bc3cf8ea507de02a244fc4af02491da61e18581113d1c8e0a484bb025d074e02183af0ae61c8c3b481d29ef71314081812e913310fc44c4f7988860e727bbc4431555383e23f84db094d1e8e707810e80031e8c70c800107153dd60be8dd9833a37640874f73877a110c5df4d9181d236427b8c033076638627b7c07f0171020630c80810dbd3db6122824b01ca02a27b5c5ed0aa2155c7af80a900da03940e082449ed312bc599409d81b202727b3c08b1bf13c36786898c9deb3cdc77a4f5f8bda3d7a7b2c2f311713d8e024804b1cb93d8606a8af49ebf092c72a82489ebb0db42534f5b82723d6607781229e8f16445344b679e862f7c1d88bf091233d1c4488b669eaf050c09f8b149eab0b640ee4f539c321d1c0874f5181be020c0634f4f967a05cc5624f4d81b201f404c4e558aa2155c72a4f4b8a460e0a7a4c413015138d617f8e3506093d1e0f481e7169d3d16019803116b93d0e1dc83b517b106ce0cf81b29e832c2c0b88b3c8227044c3904f3f81b203745684f3d9e3a264a738c7431ce1044e3a181129e7725942c989629e732b140bd8b0a9e6f005402d80a89e6b21245a64f33857622e2798cbf10a8a2fd2797c043007e2b82065c08301953cb65ce81e716d103ce1e080f29e572c542a28b129e5305c45a14f2782e22d1a790c65116b524ae06c807d12553c7e036806b060d3c6e0398075060d3c1e09d813f165e217458a48499e361c3c4244f018b32167c4cc4a8591b6017477b495582e6255242ec14510b9255606c807d030224ae04c872f8e5e067242ec0f702390fc62a8855303fa171c03983068103020435783390bda18644958a8510ba22e41f88246917315442ab8f0090bb020442e89551e3a2a1478388b9093a2b0c0bd8b089e3b15442a9898f0b262632783cbb102fe2b0a4aaca851256020419c86191e0e2ecc35783f183f20c1c039814f07e22552783c5ed0aa2155c1238f0117652a16495885d0102186411a8b9d0bc615442a9865515072a14541859f15192a162c98599150924ae42e80810d5e0ce42f185eb0aa2154c30c85c11256171c03983cd07920c1c32c823508463c0c4b0818913a53c0e5d58ba507f22b0a777c01d0151399609d81249c4f01140208b2a92ab1abc33d88c51c92129a49bc0a9125f007408e492b81021abc2a885531e4e1702493c66f0cf6154c2aa84cd11a710d41cf48c5976622e63588bae90bb1c4404048498aa2154c4cf8593133521160c78197121d20fe41f85450a7e2fca41fcbef0a762fb241ec5510aae07dc0e0483b83ee091a2cac43b1cbd152e13e865887e3291c469435d8a922f62154c54917e106662a48b608103186419c83371dde3c7479080810331072e2a8855316b628cc5c14199832e)) (q (ReplayFast.packedGroup 6 0x49c6a283c9000e04a40888caf00aa03b401280b51f0a35242088f170b6a0e0a05ac4cf016a001a093ccaf022203b408784cf0e8e001c09480551ee202d6068801d002e003c01180a91c163b6a005c4690705001e6578b871712001c09c81410376337a003cc2f01b230bc08880ed195e043c3a387330e821d543a58129016a349c0178055003a005c0078023004a2e145c38b891ea60e9c00383ef049a133c7c283b3075a35146a383831c1612942b1850305ba3ae43408cdf020a0a7467e8fef00fa34b404c819f043a086c00583d507fe1ed43d9879306be11ec23e81271bd6057a16ecb87171219cc2be84c3074109366578111185e001c1f7812901da01547a983a7021e1d0c3ad87410eaa00946a5824d1a8a0e0c24d85631a9a1b8c16e86b30a822654382899285bb126c6a680ed170e2e2475c8e7f19be041467e807d03020574282819c849b00941d483b1088a351a003c12901da01547a983a7021e1d1c3998017001e00945c38b890136001c03e807b19fa321c07f8107020a337c340824d1a9612f46a383ab1a92038c6d1424d81da01547a983a7021e00bc0128f85049a35246a384370afa0e7a094c0410252337a0cac14f060d0446657802f00aa03b400e82dd0606337c09c817102f605f467e8c2f1a9a041c0828fb30af6352c0ca8d470b0a04441db83b31a9235142068e5a822304e4020802f00aa03b40128e190e8e1f443a881111cca048c15284ad059234ec7f684d70d5e0bfa2c2c0d101ba39ac2098d48832b01041d684af113e1d443a98e190fa60654268457b9f662e1c5c48ebd0e9204e47d78fa4849b0eb42bd424384861784126430381fe05c467e42dd80de0e9c1e183cd079e0f246a38d491a9635140a082dd0606337a16ec3cf1a960f246a283c31a8e0d6c1e68d49074e01bc00e84af05ba197c7e4842b085a3f6a181c02f00aa00745c38b8901fe33f40bb8c2f1d6e02a464383ef01ae2e2a0ddcd4b1a763afc75c84c11fc904a60118025008a010c3558d471a5a04ac1e18581074102d665780b519be03fc67e8171027e06ec02a80ed002e003c0118b8717120c0c2c28d49079a01dc09486ab1ea6036406a879f9f6230ba355c0450086351c7f78d2c8b0b0c0c0dd80b519be03fc67e8caf08df03740b8813f00aa03b400e8f53008a00fc6a38fdf190d0c0e65780b519be03fc67e8171027e06ec02a80ed004a01bc0688f53008a00fc6a38c8709923de20ddc0b519be04040818025170e2e241d385851a8e0c0c6a283b31a96052425f8e81074102d60128b87171202d46a383031a8a06ec1d983b11a9611167308d4883772e245c380b51a8e0c0c6a28caf0d5606ec69d8023037a156409c8041005e015407684450e2e015c7a9874b0f4e0dd41f7846f00d605c43cf810519f91e7e09c80ed170e2e240bd8171185e33f47d9810702461a041648ff288df04e402a801d01523aac6174445878600945c38b8901a2036406e80d5185e3524643822b086e1114176846e83771aac2ac8caf17122e1c05a8d470606351409c8041005e015400e82a503762b3c3a387a51c320dd406883ef0156036461746ab816a351c6578139008200bc02a802303820a9414b8acf0e8e3864160800f01a236a401181c1078600945c38b8905f6171c06e80d50afa35246438fa3086e122c1ce4373803a005c00780231c950c0e1e1801d002e003c01185651c16070414b82c10d021ad473740b5995e04e4020802f00aa03b400e8017001e008c01285850606352c05a8d45079215947c58e0b03820a9408884a51db61d1c2068c2f1c32036c6a440b5895e04e4020802f00aa03b400e802306b615ec56782a5038215641b9879f0eca197c3a580b50e4115ee257804100aa03b400e87410e8e197c3a58e19016b0e2c44f80d1085602d47ed43038b0a32bc01183cf0606351476286ab0af60702762c017001e39ee0688da380ee1d260a78d3a8d5715641ad8139008200bc02a80570f4e0dca2c2c3ad0752352c1818d448af70a5c1e7801d002e003c0118b871712382c75e82c11fca3b742e34303879e007400b800f00462e1c5c485651c16070414b8e7f05823af473d86ab0b8d0b7609c804100aa00741e683c91a9235142bd8f7d185d015602a8d3a85b708ac75a80a880ab1d246a781e91a4e008c0f18055037a070430a82db03ce34b40ec820504922a2c00e81dd05ba0c0c03580a886070c0c34e86ba85bb078c02a82db0f1901560f182db00461d246a781e71a5a07740f48d27002e003c00e8e0b00aa01440768b8717120a9414b81191f463b746d18caf0b0a04446a387410e8e1e9416e8d4b029e3a0403783c7079635146a4835b06de0fbc7e18fd485bb0b7466f805500a23f4c21585368e93005c0078023003a382c16d81e3004a2e1c5c48feb195e1d246a383c31fde34b40f28d271fe23e8c2be86b5097a3b142e34ff19fe23b140e04feb82323fd23a4c2db05ba337c0f18749054a3fc46a584af03c60b6c7f88d4b002e003c011801d1c1601540288b8717120bfc35786b509a61a043e681050e863a9c67e474982160b6c16e8cdf00aa01440f180ed003a2e1c5c481110e821d243a587d31fd6351473d8d4b095e3f4c44f84d308561abc7fc830300d603247fdcfcf190d3fe61e48017001e008c00e8e0b052e042416284a50d02) (ReplayFast.packedGroup 6 0x227c256824d1a8d0dd600380bd1a92003c6a583711a8a03dc66f813b01f233f40c0804100aa03b401280d902e60dd40ce8f710ea2049444f84ad1fda351a007c017001e05341e5807686eb0dc46a28033000e03dc66f813b008201543ae875f0e4a3dc41d38d4b029a3e921b8c0bd1a92001c1e281171f490876397809a82b705d47aa8d4c817b02f40198d45000e03dc66f80f919fa06042508d4d02ea20d205ec025000e03ec07e815d01ba03dc66f813b01f233f40c0804100aa03b438b8a0d0e96048c09282c9095a02f46a3815b190e3914215839d00e634ec08c82fc82b7001c07b8cdf0276010401280fb01fa057406e80550e2e02f46a380ed01f233f40ad8c2f002e003c06f821d1a9605341afc3c100ed08760768055000e03e467e80f719be009407d80fd02ba056c61780df0276010406e8717017a351c0c0874b024a12b470c875f003a2e1c5c48545033a05d422180a91b2e35341d280cb083a0814205863b0be902f600380f719be03b409d80f919fa06043a581230592283432f80bd1a9e015401280fb01fa05740ad8c2f01ba005c0078023113e08746a5814d060e321c06f8077078e35141ad87af07190c1e03f8f88817b009400380fb01fa057406e80f719be04ec07c8cfd0302010402a80ed170e2e2405e87170e960c1c0928d47095a227c6a5814d079e3af427340bd800e008c01980311a8a349c2b280bc860f0f0c0768055000e03e467e80f719be009407d80fd02ba056c61780dd0276060400b8a0d0e960494256839d1a7610ac6e68f8701be321a0aec3a707720eac6a783071a8d056e0b9807d005a037409d818100821c5c70c87210e961d543af84b3024604940ae815b033a3d3404d84790f8e1e5c5524307970e2e241db8d4b097a1a02093ce45024a10ac256839c82231adc6ea40bd82320702003c2dd017a03fc67e80071a9e049c6a583bb022232bc02a80ed02e20c1c6a4854506be351423788951ea601ac35780431a7634b416c830486bf03fc67e8171077601540768f53008a00fc6a38c8709923dca183ccaf017a03fc67e817105ba02f40038d4f024e352c1dd8111195e015407680251ea601146a383bf1cd90b7606e80d501b23edc6a442db8d62135a126c3bf086e0e7210dc4c901b502f60038d4f024e352c1dd8111195e0154076802519be010405e8f53049a12b42578d4701b7086c1df8d4901b6035c6178c870886397a126c3bb0d62043c45084d2843b15bc2b98fd0817b337c0208007024e352c0888caf017a351c2578d4f1a960eec10e40bd99be007405e806f077e0ef46a48d451fae09340938d4b195e01040038d4f0776044401780550046386439087470eca2b3c1ba82a50ab215740e08d26849b2e1c5c480db01ae1e7a05eccdf0082001c6a781271a960eec0888caf017a12b410ec02f00aa00740b8817b02fa074467e8c2f1a9a35242c285450e4d02f666f8025043a02f47bc8ffa843b009402080071a9e049c6a583bb022232bc01780550ea2386410dc39d086a3de46a480d7190d02f601283a1073a18e42158cdf0082001c6a781271a960eec0888caf005e0154076802302460b2421a8f791a92321c06b8717141a02f412781d90b123e6c32d86b1140d049e08880071a9e32bc017805501da008c0128b871712049c6a383c10436352406e83b9043a0c0c0bd8cdf185e01047d98717141a1d2c0928123095a0b241ce83a1085618e412681d9049e02f47d8424d9a7616240a786b709cd08760038d4f043635241dc80dd024e351c1e08111195e00bc02a8025096e0e74215821d19be03fc67e8443190e00fc7e78ceb1c89087606e805501da01047a9421b824e351c094c0251cc1049e08880071a9e32bc02a80ed003a01141d781271a920f2c0e8812919be05247d280d11ea504a60938d490796005c0078e7b024e35240af801d195e07440038d4f075e0114088802f00aa03b438b874b025107460bd817d185e35340ddc0e71e91057e00e8fcf190e10ec07180c88253048c164804500aa001c6a783af022232bc0178e190e8e03b408682a50f1a34ea093c04500aa001c6a783af022232bc06e80ed024e01ac0a48cdf025235147a9817d09363532094ccaf005e01140038d4f075e015408880dd0e421d9400e835b1fae0dc40228055000e353c1d78111195e00bc06e8e190e8e1c5c3a5865f01da00740118b87171215642ae8d27038206fc152810d02f605f46178d4d1f663adc16d8123190e0b2421688f31f0634b2093c04500aa001c6a783af022232bc06e80ed024e337c1818f52824f011402a80071a9e0ebc0888caf005e037470c87470e2e1d2c09382c91d4e33f40828107170e2e2469d8d9f060a0bf435b8fa2824f015407681231fd23e72088c13f195d02d675c86b70982139a003ccaf027e001c0948111195e00bc02a80ed002e003c05a81271a960f3c3a4807709ce034406f80e7095a321c6a48fcf0f46047c66f80ff097e33f46a3807f075633ac7c44127816a001c0948111195e0154076810f0e821d1c39587a502be06ec1f781271a8a0ecc7b88ea506ea0dbc6a3855900120f0c70b85c71a5a15bc0e8824f01aa03746438d49086e032a0ddccaf022204a40038eef02bf015407680d101ce3e146a4412781da04a402a84111a9203747c240b5816a352c35c8d3a816b)))) (q (q (q (ReplayFast.packedGroup 6 0x1cce23c8a228e5f1c6c277472b83f2391a38ac1f304620a1a35bc2d31bb51ace07380ae8d570efc21a83a28c770f247fb458b9b1206fa2c2c48d0a6915f6071843b155515ee072815e8adf03845c043018602115a094c6511d3a04a42e5455981ce104c73544d584ce17d2269c1831edd13062ec85e9048912f6074828688fb006c1c1447b83f63642237c093012217d2222c0e71f551016050802887ff0a5401443d58876038c236438d8c660f6c30685f48717058401443759dd20dba1b8c6a50f710c0e36a8be685bb0a5414b8e0684b7096c126c0e1119d08ae33886be84370efc1cf41d180de3a6a0bcc5e10dc5036e06d841e82bf02146cb415d8c1a07ec328848f083d044605181038416025206dc61b1b2e1082065c0ef1eb1032609c8e76817b132409740b5828e0b5409640559c321f4426a40079a76001c03a807100aa352c0658cdf170e2e2405a405580aa0eb40648d4680ab036c0658cdf01ee32bc02a80ed017a351c022810305ba3d4a081c0cb19be03dc1818cae817b036c0658cdf01ee32bc07f8cfd00aa03b408180bd190e00fc0b88f52817b00940038075017a12b47bc4103804a032c10d8cde817b040c6a28111017a351c06480db0196337c07b8caf005e001c02a80ed004a043c3a38d3b03de34b4021821b1c3104460658cdf01ee32bc07f8cfd000e01b400e817902ee35347aa8c2e820704440658cdf01ee0db408184a6822302f46a380cb19be001c0388075004a2e1c5c484bf09ce3e6c75c40c98196337c080800700e201d40128b87171203246a783bb076a352c6a284bf09ce3e6c73f40c982ba001a05ec0cb19be0404081800700e201d45c38b89017a0eb41d78d4b1a9e3af427384c11d7102f600380bd1a5a07bc69d40bd9a7602f4643801d000e01b4063824f019210ac02a81f503fa349c6a7819f0ed502f60658cdf01ee32bc07f8cfd022210ac0b880cb19be03fc67e804501b603dc657802f000e01547e780d50e4a015c398873b0f4e02f2088c0cb19be011406d80f7195e00bc02a811100120e2c32f80d50e2d04460038111072215cc6a7815d83fa34ea088c0cb19be03fc67e807f008a036c07b8caf005e001c036805501da00743d5865f0e2a1c5c1ad80d701a635146a48fab185d036e0658cdf01ee32bc003807100ea2e1c5c481411a9602d469d40cb800e01c403a8b871712032c25680db027204f46578d3b1a96044427340db9a76032c256800700ea01c406d8d4b09ce010402a80ed004a2e1c5c481ef03fa1adc0888d2d1a9e32bc0918cfd02b6351c2c583af0ae605c47a9819b131d056e1ce8f950741048e0838e7881b7032c2568041000e01d402a80ed004a12bc6a3839d08820e8406d8f79086a321c6a483b702b633f408280f9195e00bc70c87511f9e048c69d82c903de07d40fe85891f360b1417f40fd80f603f20adc0cb095e351c012800700ea12b41ce84351a920edc7bc8c870856036c0208055030e391439d87250062349c0fa8d3a8253184c6c140fd81a6026a07dc22b0be9032e020800700da015400e80250276032c67e8107020a03e4657802f01fa352406e815d1c321c5c3a8865f023e3f3c6a18c87170209a40648f771a5a34ec2158d4703fa03ec1c840fd819633f407c8caf027603b400e815f03a21e8c73240cb81fa35247dc80ca824f0bb405440fb8ae6353a065c0fd1a92010409d80ed030239943a880fb0196321c3a684b3000e01d402a8025024e35140198e1907520ed46a38d4f086e0e7c2d88e8a824f001c0368075087611b41f784111f9630ba07ec041027603b40c08e650ea203ec02a80dd1056151429f8d4b1a9a3f0401983b11c3103ee003806d00aa0074012817102e605d46578c2f1a9a03ec07e815b0152351420980331a92037409340cb81da0604732875102760104003806d00aa007401280d5019605c40b98175195e30bc6a680fb01fa056c0548d45082600cc6a4812782ba3862065c0d51c9a10ac07681811cca1d4439e874d0eca12cc09d8041000e01b403a8055004a20ac05e8d47073a12dc6a585451ee214ec6a48d451a9a103423640bd80fe01b403a83071a9211b41f7809b185e10446a2835b07520dba003c05501da001c07c80f701f603f467e8cdf0082060409d80bd1a92032c64380d500fe09340938d4b001e039c617802d02e604a46a383711cca1d3c415874d0ea212cc70c809b075214146a284a11a990dc60738c2f005a05345c38b89095a139c75e8d4f1f4e127c24e87311a8a3e846a64129817a352409381291a95049e12680cb190e035400380f719be04ec07c8cfd0302010402a80ed004a0dc46a383751a9a12846a2803307663dc438b8751141a049a1bac0d502760604076802502ea14ec0ce882b0eb212b4506839d085639121b8c0cb190e035405e8d49000e03dc66f813b01f233f40c0804100aa03b444f83ad0ea238647b8802d1a8a30bc0738370849b032c64380d5017a352400380f719be04ec07c8cfd0302010402a80ed077e0f2c1e28d471a96351444f8f710ea1032e05e8d49000e2e1c5c480e306e235140078d4b06ea30bc126874d0eca032c6a3835b1f5a0ecc1f7836e8197038c00e8025077e10dc7d6839f0196101431d8e8d1b2d093600380bd1a92038c0078d4b01ee337c09d80f919fa06040768025024a) (ReplayFast.packedGroup 6 0x291c50c8a5f040235243e342cb8df21c444cb42a78df20a9c34287111f3a28b2153c61901021b3c37c828f06121a3435782c90e221c3c52386dd1f3a37a44cb8a970a060bfc5168a7d1fea055c3c884f10f021e1c23c82a7059629cc0d681c71f720d445128d09200e40445484fb98c6a081413b8fb89a93181c04b8d489463143451850118c5e1aa47404fb99f7209b2807c4ab09060e0a806c0ef1ea53df63888f7c9c231b547084f6f8d9e36521f2c6d307c936b63698dac919f17ac4674dd38aa20c0a69ac60d1edd1ebe3678d34834b06943d74ba98ce62ea209ec13d1ba510061eb85050801402e3068654a01304fc7a950078d1a3f261478fc9111d40161e5846c8b0f1a8c2c350038e1e2aba800c52b08d93ffe0d381e09ffb177c3714ffb86c20e0a77ec60f0c6a3bf27fcc63308913fde31785a91b12103432b4d238c66348a2ffc4a3094a0df42ff4ff582ae0c327f9c5e7084d293e2288455149d3fc628f86e09fbf1b3c7ef4fef878e12a22ffc11b00ed158634185ff0ac13fb63a984cc9987055c6614e4d82ae1434726486b9f1a21aa7e1c6331f8508ce61c81731a0d088e11182330be93fae0a281309fd3082413f4fe589fa1d227efc6411a693f6e0ab89e89faf183c32a4e31861638c436c4fd58f020a9a1ccc3990b193f4e2f686d50d4a048c7334fd183f237327e7c39506d53f260e687910f0e0b2a7e1c45f1c293f0675c81349f733eb41234701879a11b226fc6af0e02137a7d8c2031f613ede237816c9f671d4417545d388de0592279c60b0dc508360ac86cd062608343c885d309e53ec631683d30ff13ebe3538fab8dde18f42984fa18c1236221bcc37906d53aa630782489afb153c7544d69837a35a46be4ea585363a927cec61906721b7a7cdc70f13213e660568d47011214027cac6b31c5619627c5c6a50d013e2630586dc9f0f0ac43404a9383fe2a4a7c2c039006e0b12697c1451a5d18e61cd86a90c722eb23edc54f0c5207343ed4f838c66117c32b4daf8da618d46d74f7f871a14d2708c6351c213df637c870515392efe31a8bbe82c707b413f416182c605846fc4f798e0a2a527bbc6d10c7e36ba7bac70f13ed199e33383309ee70c7c2fa4e9b8c1a117c74d4f7193ba14b44f24f6f88be0f6c2114d43866a350a278c6cd0d1a0a3c2788cc29d0311bc7404f6b87322eb27afc2990692308619b8c208ee71dcc3ee4f5986962c322c3c6370b0d34d630c80811a693d36308856c9a870d2c6a14f4987be10923f0c54f0c4e0f643f04f078c6a0d5a77ac1ff04413bbe7c680ac8ccf08241a245d58baa199c1854ee98d420bcc3604ee386620cb414983449dbb060410e4ed98d3a161a76ac6730d813b26025804d0b193b162f982469d770d245e94eaf8176283e507819c843b01f406c817304391e5e3cb8af8914f1b3414787c70d32229a755c15704060c3a754c6270ff13a9614e802887cb19041f285f49a1f0374415478f82e2343a278c20d0f2213c42e9c5d30f1d1de62e18df684a309443bc8576862318dc3518588841b1b343eb87dd0f1e38dc2ea831083af08340eb81aa9d47008401281649d370f6c2124e95804a05ba740c12302dd36b63068dac8443025c30382209cf701c4035827e815703940554e79997e05ec6264e7783f209fa737c0ff01690d8e1b183ec9cdb08241498333065d2f4e1998bd29cc301b403583049cb70d2c107832c9553167c55444098812106c2fa4dd78696375a61ecd0d02e630f2728cd0f02e63102726c3d709e1392e7c680a89c8f3db4042824a9c5703940574e258bb2179c20f4df783f20c120bcc179065d37ae6f5817d1bed385e617817319f921b6436817d02fe30126fbc175192d37ae65981711a050e66026839900513766073815e9b4707ec1434d918246059a137c2491f5a09ba6c1c67f063a14026bec5c90ad135a66a58075079206f42b44d4f8ad235f42b64d4b8ada3b8c0de45d787ae175c3f08e370fb222226a4c7930ee208826a3c0850159351630786588f130b2c128877b0f112f361038bcc9a87083c4754d2f81ee04ba696c3df0c1a1d22693c3df1bed33ae014804d0e95329e5c58eb0910f07fc4434be79b4e17a43a34885910a00aa5dfc2050c1e17d25c5c01f0046059a5c4c1ff1da608825c2c773104509563168254959f039c74a40118b7a0042555c5531d0122be36a88ae8e931b5465346c98a9e1b222f7c5ef0e9104a60fd812886eb0ecc1ba4aa5827e3762511c13b1ee9281e1d48b8a83a7079c0e94001808a00024c9c5531d75231e02688c6905703d4415492b82e624aa4aac5db1ed523d609d8eaa91e703dc47a48ef879e3a8a473c4f51db1233e30b8e2a9107176c441474b8c6e1d2a183c0d7060d227e09e889e9143050c78348958276255241ac0351de9206e09f8ea88fcf079c75747b58a0e3942383c7091a5d1bc638386f08e2b039438a463b83ee18ea3d9c43b150104461f0811086e704641b947af83ea3e623d3c5db1ebd1e960b98f4c8f47189c40d47a183e638923cfc1470f41047e09c811e8cef07b433b478d83f21f9a27fc6a709fd1dae0418f7e8eab07ac76445dd877a2efa00cc5dd00311d4e1de88ee8ea300e4473474b8d462eb23a4c123012605ba3a3c3491da90ffe14b83fe8e7b05ec65b45b784ee35a21bfc5b706fd)) (q (ReplayFast.packedGroup 6 0x42c1e583bf079a2f6c5eb8bdf095e1f9c2b98009071d042e0a08b290e9a03bc337867d0cea154c0858bdb124e231c5eb8f5b113d042e5bb8141165242ac3a688d30fea042c337867b0cfa19d42a9814f212e2f7c08f84ad118e2f5c2b984e70d5e12a42d286431d31047e08f8f5ba1522f2a469c5530aaa0e9c5b38f5b212e2f7c1d788d317ad425e0fe86b91aed3d6e1d3866f0cfa19d42a9909717b51ce65bb8141165204e48558043005e19bc33e86750aa61ce47ad8073029e2f6c06c872116ce425e1d68927212d1ce639c806f01a21c845b380e3215e2bc25b3c5510aa62d9c5ec4f5b971a050459487391eb62bc406990af830a297a7adcf5b179607e413082fd1c460d3c5c08e6ca15b12ec099414182822e325b3c3b716ce2f6c35c8f969d3f178c377414183f2051c7ad8b7700861fd401783051d3e2f6406e90ad17b605041db90ab0e4142b65ec86af01e61ae45eb8bdf16ce15cc0f386450b493a7e0a381f9060a19bc7908e9f01d222747d284bb02613d6e7ad82d5179542ae0f28b5d21322e327adc2c90e9a19bc33e8b2905de3d6c854cb8d214f061457880e104c22e040c08b42a14b154c7108bcaa147010c0f38720a143010c0208b7705b22ca27a1d06f1e860ebc074835f17ad2d0637f8f7c833f010c5ae8f45033e2d0284fc3a720de0ebc8218bd6a13b19f481882c11ca9426e04180a6a0f7127483d5099a0622eda84bc8c717ad425606a8ae2950f1be437f8a86a12707c46bb50238cde408c35e50918b2616444d1508f8302060c56d508d8cde1af435f814d1c39422e1618344a04f19bc2a88553204e1af2844c5530aae07b40ee5087806e155c2aa808b01f200a2718c2011c61368e81b8da2a10b05ec55e50838aa6155c840c1f103b941fe58f8b330ae62caa83ecef700b6057a83dc54717b541e60398075060941de8388be0a0eb10ac3a94e439c860eec1dc8bec9c87390c5fa5073875e0eb45fa4f258aa21554792507197e215cc5bd506f876a0eec5ed50178296405a836c5530aae3b9a1d0c5530aaa0e84293839ea0d72f5c2ae8b5ea0d319bc3f982fe897b07e425e4f218aa2154c1e68f20a0cf0e0c25346678e0e199a832c54716f9418e1e7905aa0c305ec0b98b00a0bf178c2ed86550cb22e0c82ec1fd1aed416e0fd8fc6a0b315442ab902ea0af2d8455e83f916b9414e2a8855303fa414a76dcedb070541565628bb707f22ef2829c3c90b8d0bde17b8010a0a306fc15b8248a09f2c6c56ec18515b941360f881da9efb41347be8996a09b06247be89fca09707b446a504980de01b47e350478bc6176c32c504588220e0a727cbe90a7e2f8201cc5510aae00e40f98e4f037d410e2a98555097e0e825a7cb4f0aba2dda005c03b0aa215541e2800b05e941062f185db0ca639a407482f4a07f19bc33e85530aae0ba433b8e5c9f5307dc7d4903d879e10a281dcab9165a0fe4594503983e2235281bc5510aa640d6037806d0b8940ce337867d04c2097c17350318aa2155c117902f83e606fa785cf0b15ad40b633786bea0570f1c25250298006206a813c6bf079e28ca812c42b01993d9e07f8f66a04719bc2a885530b8207c45ba5021879e17125bacb750b89407e2a8855300da11942e2501d8aa6155421580b707120e9457950038df227e27bec18f032e24526bbc3cd1f8d2ac62a485471aed2abe388871313452a762f085e90ca91bc638289f889bf1bc426f90028de327e43788ab0944b289437f8f7d0e162ac23bbc76f0eed199e54e8713155d0cae333832a9c2711fc709501b8d3e136c35d501989b61a7c23f814b028e383c2668f4b072a1d4a80bc2b905f9361e7528d869c3b16f42df8076915718cc026804707b63872438c8ab031e21c280ac6330bbe10cc3294ed98b5a3b627d4c0391f51094e0ff8252a0271ab414d8680a0231c444d150078d421dfa757c17b00f63aba7fac0a9015e183c7c64aad81ee2ab21afc04d06bd15e60e685790fda360444749a393463f560cb89f89f93203c02c88868ba317443734d798c1637a22bcc6950af1233634b8fc88d1f1a3c46648ad840633dc4568d789f8f154c2a885c690d71b4c435420d88f208327dfc1f7037d3ec67c680a69f0b05cc61d4ce79cf634ea645cc8b030a339a69ec2ff1a79391e0ff87da8af3189c2bc4e3b810a00a23a4c3330e9130963a8858d184a16223a4c2931f0a1d220d9c043036538563188e148e931d2473645b78c1e16da708c6cd1f611d263a48bd29bff194c32a80e908d935262f9841e82c7038412f81628507039414145cd8a1e1732690c60f09821962612c3c303ee172a3a4c3250e92391c0da8dfe954718347084a9b8b3216445514a999dca1962525c6310d36159a4e3c3c10741222e525818f138d159e30485b51f7e222c2b386531c761af2548c4db0a6129f6045816e94e70f347e34023803e008c0b6425783da069c12b81d8836707940d94a5f80f602e2516c133025a1a7c75c4a259efa2a6437a8a9a94330f1c01d804701c21caa3f1c2350af51ec619b8e848f030394143468d88be107a335c0ad1a8e085419745cf803a01ac08e44f18d96202423c866a880334840d88fd5103d0d461078c2485970f5c0ab851305961ec43ea84ee85970f5c0ab851309de1f7471b87e30a92173c20042a79efa0a9c16586f90e22) (ReplayFast.packedGroup 6 0xdc08784f91686034c2748f5b00fe1a341d08bd7095e25ec3a7854500f201f45ec81bb159501fe27484ad06ba1d3c03f8af08d1b042c7348f5b074a2f6c0698bd90a8a24221d2c10f00121274587435d89d212b4293874f1cbe01f4565410f97ba15040048b0f006e19ec2f58501021a2bc407c80d31212061459487230945034e01b85eb0cf6034c5ee850102fe2edc56587e31719034e0858009161e19bc069849d176e3e4c35f40d3806e13e45a180d3003a06ec0b98aca81a700dc0048b0f0bd619ec2ed80d317ba140420f817f01f220d456540d397b200dc0048b0f09f22d0c5db835d01a6042c0048b0f0cde133c1db86bf113a0ae4087885d1651043e0a18f5b01ea043c26887cf1cc9043e2a98555095a12bc7f38bd68217042c08789f882ef05340b1c3cb09cd042e3d280370a5200245878d2f16523d6c29581630216043c4f241638aa627d4087c5410e722f72085c5530aaa0e945eb810b00122c3c6978b290aa212bc1c48bdb13be05342738593079e2f7a085ca0513ce0e244f140378bb6042c51f8009161e00dc337868d021e12745ed854713f2227435f8f211719043e0858009161e1a340b185eb0bb62f743f784270f56150407984db17ae043c287817511c23bdc5a1410f806e00245878553131e21544bd8ef707122d0c4b7843b1a5e423c484410b82c61fd40048b0f006e19bc34685db01021b7c36e86b3159612745ed810f0a8e042a087c009161e0ae47c7885d16862ca40b985470302242201bc0370cde178c37781770d1a2f645ed854313f21afc0048b0f1e663d145ae810f01ba050c2a183b70aa6155c26b87d1171a386433b81e516ed1fbe33d84a282ef1fbc0048177161d1fd629285bd17b91fbe0b18009161e17ac2ed849d17ba107c2de468d82c6002458787110fde2f7c3588f1d17b605dc24e868d17b91fbe3578009161e2e940fe8e49176d1f9e2a98551079e416c7cb8b828f6b15442a98a82806f00dc3d2c6f91ef91d9e07b8df88d1b15442a985090a1e2a3c2c98a888b7b1ed43f787a4838715442a98f3a823f14fc0bf8960806f002458787670d1a14cc01b8525093a2f6c08f81c30b79047e0048b0f093a2f6c08f85bd8a8e27e208fc009161e12745ed85db0dbe12b42a885530b7e16f443c901905722c9c42e80ed1652249c08f813c806f1d9c29a8009161e17ac2ed866d1f8622ac22f81fb0c9e00dc1ae89f8806f00dc2ed80671b9a4232346c76702c619ec2ed8bdd0dba128c3d584db0a5e1a343da87e70fdf14242868a5c8d1b17ac2ed868c8fcf2654282853d12d6117c5ec47ab93f2141c28489a88f4b1ed44ca850512d51d9e7be87670df727e437d89a28ecf3df40048b0f0dea1bf437f8a950102070c6d18b8c838719bc35d81778bb6127436e416380122c3c0b18bdd093a2f6c2a38177031227a20bbc17713061c2c4c541778bb6070c36f808102ee002458782b91749070e0b18bdd0e72070a3a6c4130d651ce6004907b161d070e040816317ba28440e18acb012e148c52841c38102058c5ee85231c562e320b1c1630a8223444c1850300122c3c2f585db14f6145c52881c3084d16964c5851112bd097e289851514a9070e77b81751685067e2ed86dc82ef24742a889850aae24cc0e181b116b9058e2ed85030db90436023908682171afc4fc40d3893a2f6a004c009174902ee2ab8555006a38ea059c1ed04be235204cc4bb09cd0196136834e80132e3400480bb016605ec0be8acb0ab22f72004c0bb00122b2c3f18bb68013034c00484b300ca2bc403d8099043202cc07481f920b22d7413f824f1e422f7c0f4810b021e1d0c01785e30bda04fc08680ef1652427c392873b14be429439c827080cb034c08580b31e422f7c05d80090e86011c2d2808b16ba07a409f8e71021a086407680ef1bf22ca403287ef213e04b40b1824f0592067c5bb40d3816602ec06981768217036405980bb001212cc085809900f605de2be8af0828309845c0410b854a22e45ae80b31e422f7c0f4810f005e08640d884bd0c86042c09b814f17b641bc35885a682170a9445c8b5d016607e410c8f21097a190c0d88bdf03d2043c01785511c3e1abc09f85a710ae3d0a05dcb4302162b2c0bb80f1016600243a184b3027e1e940868219176e0a945c681f901d23c8405d410f808642848368b76821702cc0738b4301e200243a18f29027e04341528bb7171a07e47908235017709fc8348347067502ce5c6810f15e20504565807b0012042c5bb80b30086047c5ec84b3005e04fc84c817b16ba03f40f287250eba1cec05d8739179502ee05d844d03391ce68538183165239bc5a14141821e2bc40fc810b16ee02cc021811f005e15442ab87a101ca2d740f28bb7046a1f8c13f8b43049e01fc09f81830e4a1cec05c410f82820024059813f0e8612cc565817b0e72086404c8003021d1ce60fc8e231795169645c82b7176d050684d8bb6823f0e9c5b340098012042e83682d3179500260178b770086050459481392156234c3908009016703745ec400980122ddc0a08b29027242ac017804311a61c8407780b30216036456540b3849e03443a687ab07960efc1e68bdb17ae2f7c44f84af0ae602cc1c8902515e100265bb8141165204e4855802f0086234c39080dd17b21ce4565814111a62ca45bb87670f56))) (q (q (ReplayFast.packedGroup 6 0x154408b85930b3a20c402b4117807a15442a988e91066168c02b410f8aa2154c2cf859911d1042e02680bb151e390c41f810b0f8a1f4c26b8bed15ee2f942168456821717ac2f1804d0892012c01e80bb151e390c2a9810b1e5a015c4178833150641da085c0bb151e15442ab87a10fc6224402b803116a9015608b8009074202fc721883f02163ccc02a88a110ba04741be874f091e1abc08785011699043e00483a11c86043c3ae8a1709ae2cbc5b18041006207a4392475d8eba06740c0908f165a3eb41f78eac8e9f2284721883f001200ec78987bd0a03154c5a48b35163600c40f480410e4e12b425789c11689015608582b900aa101659e8175178901562ed810b057219ec2f5850100120e8405f8e43107e00ec2f180550cae07e40728b3d080a050c5478bed17e601243b38dcd0bfe020c1de8af708922f94216874f12d910162f185db00120e8432b80e505723ccc5078ae901061dac13b80c680ab042c15c8b3d02163ccc08b8009074202fc41f803b0aa6155c08788490d5e3ba417c81dd112210143b38a8f00aa04646fc4055808e00f402a476780921d9a202c89100120e8400e80831e5e01540968a8e80ab390c5078af715be00c402a410f80120e84721803b0aae15545fa84050286012407b8a0f0052020c57e410b80120e8405f8e43107e00ec33785510aae15543608a3f02162074087848f1092012407b8b4d0052020c57e8a0f0f422e72087ca3f00120e842f1867d0aa2176c2ab86570f420afc0538083021d207600483a1017e2cec3dec1751265042e33780bf0d82045c00483a1107e217408e837d0216123e3de8f3486fb00741d0803b0bc617b42a885db0aae195c24780a70f423b941be8f6c8f7b2124202448f803a005c2f185db0cae3b94072827b00ed101600485531666278c41584ad1381045e00483a1017e20fc01d867b0aa2155c2aa807300e201740358137070617fc2528117164e2a140e080290106042c087ce431676283c572410b967605d45d840bf801219bc1e4810f017e01c40a588811f8d02fe2a8855500120f241c183ef021e0e8441f85530216050c05f804d0ea6270477b842b095a0edc5f78b4702ea20ac2648b2c876f0edc22b8e5309a102fe08585510aaa00241e4838307de0e8405f8be102ba07f45d340bf821615442aa800907920e0c1f7810f074220fc337867b017e10140ae8b4701763bdc2668b2d095e2322202c05f03f63bdc59c40bf821615442aa800907920e0c1f7810f074220fc05f817517de05740fe8bb082bb15442a98fc70b8a1abc321881c817f05442a8855500120f241c183ef074200ec2a9855702ba1ef47e385c50d5e190c05f804901ee101424747bd83fa2eaa0aec3ad008a050c2a8855500120f241c183ef0aa60574321845d103a1f043578a170b8e18ec26881e3095a12bc3928d2f00622c720aec3ad008a050c2a885530b8a17040f181f70d5e135c3e587d1142e283470c8ead060e00c456f410b8aa2155400483c90706043c1d0883f0aa6042c77b8b490f7a2f940ae8a33172d1ef65f981750012154c4e084ad10561324597415d8c86002408783a1107e0f242a885550706042c77b8b4917da0fbc2f583ab08ba1ef4506830715ee037c0ae8b96860f060c183410b97da011c0268f1511562bdc5f2842d117d02fe40e8b4717c2042c596400b879215442a98b5b0016414a05cca1115ae2b4c56a8abd028614ec05c407b81aa154c00483c5124e27041dd8a8f1c4e0e84508807b15ae2b4c56a8ab9159a2af429d84af017307a4393407b80120e8450880d50aa215541e2838307de00ec2f185530aae01ec07e87310e5a1c9450681e31122235402581dd049e00a403b80b901d202fc0c282d316451d7e2a98009078a249c4e083bb1c4e15442aa838307de19ec25283a10076155c7998a111512011c071810d0052373403c81e303f21d7c54ac0d915811d7e547875f0e4212cc04d8ad30a762b521ddd07317ca0eec5f54a8f828604ec597475f9c321c843af84b3033a026c55c818115752a265088e2715fa2bdc57d8adf15662b6c57983bb028614ec0f480d9095e1c9a541cae3085a2e3a52ec04500862de252acbf107f62b5a02ace1900aa1d7c256819d1a5e423a51fc143175d2846018802d1579283e01f80090aa6060c507819d049e1d643af8a0d1c8a10ac3a988d51c3200c45b0830716bd23560f188d51121283e0c18a0f09a5281606e8f608ec310b43b049e3969a2fc45998d0f13bf2fd47b48bea931715442a98a6714d2167c530498583fa37324bcc645173924ce2ed85e30ca622745f78bf712662fca4b5c4370ea51ed63da89f89267191435889a291a72fc42168bea913f10d43a947398aa61d4c1d08f250e7104e609c900c90af17045ad86be8feb15442a9865114651f3e16c906c8f5719ec2a8855520560e0a3a7c95d015e142c04089788a7319642e040b181ae02c42a98753138210ac22b84c90f7a423c29c47398bd615442ed8555077a0e0c21a84248d1b1afc1d2c5e30aa2176c2a985c120b619621d0c5510aaa0f14822435d8aa21554042841919063d5205dc04901fe02ea087c67b0aa215541e48eda821712bc41540d38cde19ec03fc049009a133201bc04719f100260858009161e00dc594814501ee217409682f3174900de1d28bdb0286) (ReplayFast.packedGroup 6 0x15479f80ba80ab001400485510aaa0ef41c1841909423c942a28f2b00aa2b4205dc14309a20edc3e98ad1162600b40bd885300ad02e60a18009000a3c942a885530aaa2fc479880dd01721d4c1de89c108560e0c25683ef076d02e60a18009000a3c9479880b915ae2fc406e8e4317d6011401687210e8601f42508727163212b44ef881b028e03b409740b997d6011400480051e4a2fc406e8f310286390c2508b19005e1c9c39089df0e8602ec7538b4c80fb002400280b900fa28fc7928e430aa215542508baf17562b0c584854501ba10640178383077a2e9c02287270e4212bc3a18b231d4e02ec59d412b81e23d4a05ccbb303d22e0c5a984a1213901f6002800900fa05ec2508b0880fb00240028f25175e01f406c802d0cde1b0451f8e43118a219472c407d975e00240028f250a8a2eaa02ac0090aa6270426488f51659002e00484a1000b001433d84a5001605fc2d1400b800a19ec252805515aa05d455d8ac51f1e2b0a002c0b900aa002c0028009078a1fd4560400580aa02e400483c500161fd454a82d9000a04c42a8866f0aa600b442b858f028600241e285510aaa0e0c2ed855308be1b743a98a5d0a8e25044c6896f132a263c34b86270bfa1a1c2af87e50f8615dc3d1857503920eb4393407b88d240da005c1310aa2155400480b9078a0e0c0958005026219bc005807b20da1b040e7407b801601545608f2d00aa2a540028131028615442aa800901720f141c183ef0cf6129401d8553005a2ab449389c10776297439087f10966086404d80fd00f201f403d8df901f22ce203dc5510aae017c02381bf1511002e002813100aa15442a9908900f6012402680d310c2216c426907f13be12bc2cb800b159901ee0029089026219ec00480b9078a12942a885550706015401d866f0e9e002c3968fd10d81002e00290890262050c2a88555001202e41e2838307de19ec25280550aa600b406c8aad124e27041dd8a5d0e421fc42598219013603f482c807d151204345a58b4d0a761402002c1310cf6002405c83c5094a15442aa838300aa00ec337867d0aa6155c005807b02561ce439680d9000a073c33b81ed1b9a01dc0a282e8839f2e742478b98825715442a980e908d22e745cc853b1e190016004803b01720f142a885550706002c0e9807b0262050c02a85530e721cb4016812b12d60df400282e310f504ae02a80b90aa2155400483c5070604c4005803b00f61ce4396802d03a6050c1dd8a5d039e1c94398800480f7002c33d80b9094a012400b805d1ec61d7c799807a800b002c1648131028615442aa800901720f141c183ef00aa00ec2a987390e5a001404d89c100f2249c0958df883a719ec25285510aae078c4488f2d1e66070481f804901d217fa002c02d013603f40028afd15c2074c579474f8cf615442ab874e839f002c1648131028615442aa800901720f141c183ef0cf6129402a803b0aae011c07187390e5a03640e7874f83c622442ff81c08e7319bc17a86c0839f043401687250e2e1cc404d8079000a01f40e78b368e5b2b5c56a848f8a763cf21d3c5510aa6117c786437d8aa215541e283830aa6011401f885910be2bcc57e85910ea6117c43142e38012154c44f83ba801704c405c8009078a1fd45cc853b10aa002c5c142d980960b62098c131017200241e287f5172d0b668419093001640b2098c67b001202e41e284a50aa215541c183ef00aa2b4c06c837d096604c40168bf505b20eec5be82e321450df604d80fd00fa2bdc0868b4885c7228451f82b917810b6605c805515a604c45fa8be50aa2155400483c507060fbc16c8af701662e5a16cc0d9005a154c2ab80fd0e621cb450682d903b607741278a5f030a2f441718b2e85b3078c0f78a3f1f4d04c639c8008823f178c2f685530aae07bc0ed81dd1b7a0b4c0748bc2817301542f585db084a0df405c8bf315a60fec08f40b986fa037400485510aaa176c02a85eb084a0e0c1de83c9074e01cc3d5883f028604c426887cd0fa21e743d682d9091e1d3c0bf8175159a2aec562804511b60af405c474f95aa168e0b98b4b178a3e3c5d8448f8f5a03742d1848f005a0fec5f480451c3207a45d88f3316c9123e5668045091e02e22d1c5510aa625944b1859108b90b6606e80090aa215542ed85eb084a0e0c1e483a700c200ec77c8bf714aa3ed2098c37d001215442aa85db00aa17ac2128383077a0f241d3807500e61eac25681311a5e277a098c5db0bd61094337813103d2167416c86c1176205fc1fd81c312d10b662a985571e6622445af81dd095e0b6458e459d891e2af2098c5db0bd6109425681310b3a00b4508848f9e662b0a098c0451c4e2fa4566848f10ba03dc098817f1dd221922cec14301ba20fc26bce190fa20b6a247cbe9159a05fc1fd81c286fb00242a885550bb601542f5842507060ef41e483a70f5620fc5f68ad117e22f840a1802d01b201141be81170e4d0df60f48bab1e662d8208bc4ad095e34bc596405580120e8402a80dd140a2e4c087c083014e2ef202ac67b00aa1292085c1830ec102fe05f8b4b02e22c5a05fc17502fa2c0202ac0bf00120e842f185eb00aa043405d8ef7009a034c79b844907de042c57e89df11a622ea085c04d01762a3c721883f0216043c08b87c50fa611745f68be1165a12bc2684117807a)) (q (ReplayFast.packedGroup 6 0x1243958ac280af176c00480010936127c3d585eb0016109407483c7007607a40f3805715863eec55f4057801200041e385db0936127c3d585eb001610943fa800507de03f404e821920b222440598ade80a3002400083c70bb6126c24f87ab0bd6002c21287f5000a0fbc58b8ad517ee01f409f80d917d201141d7805101fa026c04e8afb000608640598f5320b22242028c0090002126c1e385db093e1eac2f5800b084a1fd45fb807d17d20ebc56a80d9162e04fc01780050e6212cc3a28fa72146032459880bb1761013e00580090002126c24f87ab07de013c2a08ad501b201f45f4805700a22d2a03ec0f30001015e00480010936002c2a08ad501b20f1c2ed849f0f5617ac21287f517ee013c09f802f000a0fbc1d7805715f603f439884b30e8a428c0648b7f16621f3c5d840578012000424d83c70bb6127c3d585eb001610943fa854117ee2b54027803b008e02cc7b38b7f1dfe2cc2029c0d900a33a9c6f082d8809f0024000849b093e150458b400b8012000424d849f074201440058b170a7e2c4a005c05100161f8c00483a10002126c029804f0a7e2bec5a58ea701e61d047278a0d060d013e00483a100a2013c0004053827e014400587e301ca00241d080050002126c1e3849f007619ec33e8047010602cc6fc80ed02120524821807714ba393c0f181fb00a63d4c1d583af17e1014e0cd805180120e84000805101ba281450c8baa80a3002c3f1800907420014000849b093e1eac1f7805116262c0402b8ad9030601f439f8a0d0f8a1d640ce805308ae02c42168b1080fb060c0048001093e154c1838e4520ea2c4202bc0090002127c0288a191611014600587e301ca0024000849f007619ec33e8051008e020c50c8df90212052406390332159014600587e301ca00241d0800500020f1c01d80510e562b9402a80090002039401d83c70e56002c3f18b3a80ab03c40c18aa480a304fc024804d00aa01440778aa5211e2b72028c0090002126c24f87ab07de2cac56d8b1b0756042a005c0e50aae15443d080090742001400083c70076002c5cf8a190e5628140248051164a03bc552818515d1015650280090002126c5f78af5165a06145114051809a012c01e8049140a0024000849b1c9e2ef40048001093614fc1d58b6516622dfc0f28138809f126c2a08bee80170024000849f1615001600480010936127c78880050fc62c2c0048001093605f45e240058012000424d849f017d000600485510aaa0014792800107920e0c25083ef0832002c0fd8051009e057458a817b15a5014600480051e4a00041e485510fd215547a5858f0a0626344ca85fd0d0e157c3ef881f0db1002e00480010792001479285510aa6002c8238b5a801700240028f2500020f24005404f95a205ec589400b8cde1a32000c5510aa6155c03e800103c6002c0278bf500aa07a40f38b9716fa1e840e7906d00a2076a027c00103c601f400480050bc617b42a885db0aa6155c02b81e9009e106408b906d05a6076c5ac88b9037e1e8415b826e822f15442ab8f2d0f422242027c00100ae079c005807d00120014792811716f6151402741178016000402b81e900fa078c0a08117039f3ce48189085160505062f685510bb6155c5a890511171045e2a9855703b641b41698b5900a315442ab81bf20623d942db8848809f045c028804f03c615442ab8b051e5a2afc4488b1f02f622e40df82a5043239c444a875b166e06740c28ae101722dca08bc7cf1e5a02ee3e7889120622dba02bc00100fa015c45c82b7178d02e6070814080af224483682d317a901565fa81e916c5000600480050942000458a8f5700fa01540988009000a3c945f680dd1c8604ac5a4805706ba2b4a02bc001001200147928e431eae2c545f680dd00fa0154098802f0e421d0c47a881b165e03b405a8bd080ab015400480051e4a00045f680dd1c8615442a985550ea60ef4215838309420fbc20c8f57162a115c56981d302f61f04429872480ab00240028f250fd1000600480051e4a1fa403e8009000a3c947218055017200041f78057017604c40a181d309ad02ee00280091e4a390c03e80550aaa154400083ef0942015c05d838300e601bc09880b902860d747d680a9003a045c017812b0e4e2d1425684af025e2c6a08bc14316222c0456c8307039e1cea05dc131028600247928117162600bc393405780123c945028fad1e7d000600480051e4a02ec00280091e4a390c03e80b900aa0004098814305c60e440e980570e4212cc16c837d09422c421becf25094210ac5898b01085a2b6450e8b0680af04c40a181d300ae1f141be439180123c94250841916262c442168fad15b10b8e00280091e4a390c03e80b900aa04c40a1802f0e42015c25987430f8a0b8c1be84190e4e396408b86af08ba190c2cc898a86fb00247928fd915a10b8e0bd82dba052026a16cc1731f95074e0178031005a167455b413194ba1f3c71340018286002479280010262045c22b87c1039f285c16d4117895a050c0048f2517c201142578b2d028e36ec5a3812b022e2c4a095c171025504c60048f25017703445028f3f01063d52000c14309a21f2c32f800101ba28145f08b93072202cc838400189a21f441db800117c1015600480051e4a15442a985550ea60ef44e0842b070612b425083ef0832) (q (ReplayFast.packedGroup 6 0x17423d4c3cd08e915fe2bf87a88fa30f741b547cd8e720daa3e5c08502c91f1607c8164823f16f412f8a7a821f043c08f4767821e1d9a3e1c10f20811f060878e1c86bf043c1af47bd821e361a3d6c10f1495159e08785668f57043c691479d821e3daa1ccc10f07311e660878fe48ec7043c7524761821e34b23afc10f19d50b7608782dc87ff043c1ff472b821e1caa3aec10f1df11d6e0878ec28eb3043c4734753821e22ba3a7c10f11051d1608788bc8e87043c4544369821e0da217ac10f05e90fae08783ea8e7f043c703473b821e37ea39cc10f1c151cd60878df88e5b043c6de4727821e36a2014c10f005101de087807685b71c9c16d8d5907f2354a16dc3fd05b51c9e61a8c3307ee30c2392c6311e0d1b663438a2e8d871b447c546c18c7e18dc0ed46af821e0f2c71c468988fe23ca2e6c1570b9917be31185ee836712b480e4031806206ca200c68908011a363078fb8871702441c5405582e201521a8c6d506a1097e284825e8c0b155c80944d185261342062c3e70189134e06a84d28bff01bc80f448989123f3a2bac47f0ae917c60a5814d0d8517be2fd8b888baf11bc6db45b18c1a3fda10fc5fb043d16be2f585ee82530f3409445a38066281a118c2310af50b661fc82d88b3b1a7c47c4161821e058446b4597830631ba2cac47f09b612922bbc5d90bbe11222bac04d0092136c34f84cc8abf21cc283887c8a8b0f241c085c68717043c109838a847b08a411e8447888e10fc2fa44ab828e3dec168812d0266132c75c424d9452111c1264457852212aa00cc60d043600ac2a9801911863b7c22b82571b92192a29dc5b11031146e0878a728a3316f47e2898289571ab447c41258302049202ac0d500a9111622281bb0955140635086c089db021427c816689af01bc03685c8885f15d42f8842e85cb0b946c282e885b3036416c44d186660afa108c2970589031610880c5012912ce22a844f148912be08780770e5607ec35e447b821e03a423d872b0d79123e30485b50ad11176174867705d5115e306862f08ce16bc32944378bb217a412543c798220ef60c28bf88777176437743b7851a1d8c40743af805616b4350801305a61af21d6c5470a92332a1d5c34f1c7d0e9e0bd817118290e8636e861906750e463878aaf13f10bbe14c82ee821f043c41b819710e90df63458d3286bb0b5c34082ab0ff50c1e36585d685c7182c318865485b70fec6a8426f862e17d210dc62f1db103f6339860b0b5a03f435e41e58d0e180a09cc0410271074e34e85ad0d75067637f89f881e303c4213419b8a9a20320c6c67f095105763d7833a828319c4254410f831e0624428410b9de213b207ec2ab0dbd03c61ed847281df300c0b98c9a81a3181471840bf8096011c2f985e704e102ee1de8ffa81631b3c36a833e813b1254340409b853a042203ec227179d00de01b800080af00042ac803786da19ec2544035806a155c2aa8036805b19bc33d802d0999014633d8f5d000100ee000836d0fdd00b61df8926800700ec06c8ac50076036400180d5156602cc55f8f3f000a2b5c0168acd0ae600042a8855320622af42ae818d13fd013e13087b28077000c06e803b021e281201dc557000603542a98595007619dc576403b81aa165401d8af700122bcc0008003000a2bf42ab85510f422b7c2ae866f0aa62b842b9804f0d762a7a027c0050d622bf201dc0d50b2a002457980010006001457e85570aa21e8456f855d006a03442a983cb00a200ec570857311d2013a028c3cb01aa1654001803501a20124027c72b15c900ee02590890e5640fa004c435001100b621b8008801700041b6906b0ae62d3a004c5530aaa086a002c3cd0fe9000e84a8a9501ba16545c9400180060024000849b173215040048001093e126c00583a11e22000c54a80050f560fbc016804f158100b6004800100160f1c01d802d029e047c02880030012002c1d08a95000a04fc017800116d2428c1d780f3171d01460018b830002002c00190971739013e259874305b500b60018b828017000c5c985db0bc6000c005865712f2264400280030012000424d817d1731002e0048001078e072c0019046800b000c0048001093e2c1a001c0090002126c24f87ab078e00ec2f585db0016109407487f500062c6400281e716123eec582400580060024000849f1612002c0048001093e000c55b80d9005a0f1c2ed849b0f5617ac21287f5163203a400283ef007628643958ad9009200f402680fd15fe2c44398813b1d11000e00480010016000c06c80d5156628645614003801200041e385db0936127c3d585eb001610943fa80e9000a00ec00187310e8a03240278bb316660124395404f800a00240008003009e014424d849f0f560fbc39a87990a3213a428d80570e0a2a444fc4057800a0024000804f0bb6126c24f87ab0bd6002c1d384248007013c2ed80090002126c24f87ab0bd6002c21280050aa6015c001807d159a0e9c3a9407d80ae000c00480010bb6126c24f87ab0bd6002c212800507de014c07e80010012154c03e896b0afa2d1203ec0f315e5015e0048001078e176c24d849f0f5617ac00584250fea00141f78ad700a603f45a6857d15f9000e022813f0bb60024000849b093e1eac2f5800b084a03a400283ef078e00ec1d7805702723d4c001809b1572) (ReplayFast.packedGroup 6 0x1c3c4fc40f1879603c24acc3c114e1142e4e989e90a1627ea288c5050a2227ba39ac5e11a910426084873481933a9c0648cd692af1cfc2fa494b8082252a4a9cc79030a3352021c0410085249609f8924929f0c5434047ef8622231a1dcc3b90fdd25362ab868087730ec41dc8d54873b0d941ce436181760d847064043808a010c66e494b808600fc63143bd83020ef24a3cc271902336c0c28eae928b325c0c08c92920734040c08ce28bf721cc0c089028bbb17ec2ee44d39a3e134c647411383d2079c692402f805e044a49dc7091275250e47984ae90a3011c428493f809601da3f7cd5b076a35422fdc1830302316a2b0c5610bf511f625487ef08fa01da49ec6ef0a6513566dc84d5069d24ee505870d13f524e63228ce4858f07cc0fc82c681bb30dc3228c3281b3036406e8c329267115422889ce81ab036406e80d517f5249e389870913f52076350881c924b04ec64a492391e601da490c04701be01da48cccb50c8a32c248bc1f303f20b0a481cc9300aa3192479c7130e122382474c70f0e2627e21e4c3c906c202ec2d5839e81e303c423a48e78c7a36720cec475086a10cc02d819c91a7030c07548bd992a061462f46678c861bf433345dd98ba0614648458b830a335a1b3c5dd073a0d9c254455b8aae176c33e858b058501e603c855a9177039c23a48af9d323c5c1e584a69117132409a44bf878212fc440c14909cd211e36886d30a6520be2ed85eb08451ff6159809c8fcb17d427e8e808fc307b40ec47dd9222025c4d946838d52133230fc91b129a016449d40ef8ffa03ba2fdccd3030a31da2b0c183030231a2278c26717c5123e1798b6c85633f145484279830e032a10fc2fd06920cea0cec36b07fd03f67ce821f108e1b341488673033a0ac44a08991123e21543058a1b01fa123c10087c70556263c4c687930d7a1804719858f00c624a46f4888113061f043f0827907e625ba158c18f056235e448742b1831e067448782b10dfe2452158c907052223f442382b11c6e1f1c47b42b18026087c24780fd0c16211c3668295052e0a44149867d0cf21f7441c890b11ee24341a7860104021f1c3c987e1120614b43d5890504b220243368900833b06748088990833b0a440ce89410e2225220cec291108e0674445860b0dba140c14482b10ac2291c6f484f102b20c343ca871b09de0f5c38889608ac31c4448444f18e22260a158c60b124a08043e387950e360ac44bb84f11bd22622278c3d91c5e2442158c52b0a5a26244bf891108f239020cec84705221b9415882a703390ac637f8940843f22bc10f8f9d05621be427889a285631bf410fcf9d052222bc10f894b0562211c3668917040213c44a48947122e17ec0d6867314ea1b7c6c9893b0bb2250c612854d0b3e25142b0861f0fca1fe41e983d7127a14ac49f44f18cf219cc33e867f1f460ac4278421f8cf219cc33e867f1f460ac410f8f9d09e3364c417421f89e21a0c4d5405984021f1c02c821e8d0722bc15882951f3a29d46c98fbf0ea206fc4b4899d062201d403689a12122268c23a89f908aa35c2278c8af0ce60ac40d68847117617642fb86170c22186461286e10a3e13c44b0870d12cd13c636682890e1e269c4c889871336248c4cf83d70a9a1a0c100909109e215844be87e50a5a35f44ba48bb85621b7a457c2b11435222e4a582a71355211e14988af12b6254438989570c161b74423851f129d211e1488293127222bc4ad89510e26255c388895901fa222c7ce89190c161b7c158848f12a6180433982ab0d7a211c45d8a47129922ee36584e90c160f5c7238879110219743e0827907e614c245cc377005122be149870b12a116e633986bd0b7216ec03b48a98d461ee2267c69d099d228623f84d9094d098e514853704c60984377489f8cfe128a44ac5eb0bc61122441c04d07862612344c6891a5d21ee07383c51f991e5e71781590f2d21d66638af890e731c40c28ccc90cb32740bd8c1a8547007c15148638302061463e415787ae055a42fc073023a1fba42cc51f1bd2177c7e248578a923472429c54918b121460708076907f05544848fdb1389055641f895102aa292241fc15302b2260a41bc4e51d7e04ba397c5490a8e359a151c01d054507c602581f100ed0c3e24e8ed082af055c397830e906711542268974906326444b0844f12dd20be33982951f7e1af2278c69909e112ce2598a4308a22902416cd010c8a341240fc1570e6711e408546e787ae1cca349c17b18751a462a385491ae9009e2a38d36804b009401382a28c5718ac37386910d1e1a4c51a43078402181c18345a78aba0ed42d3417985260cd40bc4487890e1b0a40ec2f30d790c2e146830a9017202c4d7481b8d02128c1b6800090330d24009480b9426062c490478585161b2c23c812110161e146d94589975a162405d8e83094d203e0ec81ef03e21af2406c69b0f7238fc5ba86bc8feb07dc0fe82c28fe316a47d047ef9fde12923efc4db13f11f4e15c885c8df707e40fa82428cd3182c3188652824f3e3409345198a0616f452883ef0a32145c08f46638aa21a0226fc4df0df21bea275c3d70a1a13aa2e8c69d0b561af2187c157061d133e2d688c31dbe3b2435e86bb0796053c23d430f905a1e541868669061d0e1634e821b0b5a0e1435d84cf09610c3e085830f0cc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ae2c7806d0c8603ac22584350852071c6f5865d0c460dac40187750c8d0dae47b891d123e246c2828152861b14946f583e88537026c321829b0d3614c442c82db8502380c1a0429b8a622164240864308d6026c271869b0c860d141a08dd306060a4c2a984b284f303ac538872d0d7909ce47982f50ec61af40f882ea80a732cc16d8d0300a630d211ecf27162504060be8175193d026e080852b013626ac0408525006d026e0808a350d361b4411e8dc50102186436e849109361a0404d8047087e110c22384d506d6082c3b1409b8c861b4434d84e309ca28d43768101047a371419c80810c321b74248849b04e61a04295830d1046026c10287af112e09b41f384330b7202a47cf8d3e8137020434086190dba140c19c8dc50c860d3c164809b0536116c3cb82290bea30a41058841086a09e2420c36b12851e5e1e8873f10e2213c3cb884088b71c4c484430d8c861b4434d84e309ca28d43768101047a371419c80810c321b74248849b04e6116c186834f0f5e10cc54f430d8102186436e84910d02126c27182d701360b7c14d86bd061a29ac23a8433086a01b41148c29085109ce112822f0bea30a41f183e7087a250c1a78b5704e6097443149438d020b5c16f876311a71af402f8428904711546e288730a92055222dc6d10d360204340861906723714376864308b61ebc40983e7087a208c1178b5704e60974614886388521af2411c205089614ac44b826d0b7202a47cf8713107e33ea2dcc20511a6091c39685b91bbd116e04086810c323714321834f05ae026c16f829b0d7a0c341d38225045e07ec2fa8c29087a10a2186c61901023cdc1168956847b04042958a350dda1b442928037061a10ec21f823d146a14ac292803708b614643688eb7008e1394271869b1bd6208c70180c3067e01dc17c8d409047149401b869b1422149436883151cfe1c4c2cbc2db12c1116e11b845a861b149418683e9924e29440a9430d823e098e4938153949e218c2cb4101946a1bb4271869b0c8614c442c81530e4632b44d5879f0202369c2a985510d7a0c3419f41538a622164321846b146a1bb434d86d11566081470183e91cbe098c0a98903124d12ce4bc830d8fea17120a9c33f0902114422784b3145e054c3bf8f870512091c3e6830d0c2a0ac471b89e30a06208c36c86c487d3216419f864308d613942718aa50efe0aac35e8943040a225c1368a7104823e342fa83e907fd250e13a894295672164321846b15522a940668a29206e25e2552c64308d62a9457a8b47165a061c4934aa588a22a942274aa989021a6c3bf8315069e3b2c19f4aa5945e423c11a8872946b1a6c3778fab0bce178c24088591f8a26ac24d86430d361bbc31e846b0c7e17a42ec86d1154a397c06680cf1452091c036801f146a3f7435c8d3f08a206242274aa58ac2249a02acd59191232c4680854100a925e64bc8b9295433b8c1a04a9f9a0205c46584519823e14624c4c9890922126c4178680931300dc4c445a582fa05d464d45198b7a169428c4a9b823a2b9c00e8d970b212a56295816892ff3ac44bf4a9191fe23dc02c88fc951f346c0c08cf295130f6c55a4a839a9a05fc6174a7b995e05ec6174217869e226c1488fb28347085c1a781a3113529ce2288d6087c30f8404a4a23944631340b98d1694e307c413480ea8ad305fc62444938ad236242498fa294c329840bf817d17fd29266c18342948329045388ca4874f29241d3817317fd29c60bd8c2294d729ac6048173193d29ae0b8817b1839298661a817b1965297e2ed85eb083d16462ed85eb084d160e0c585908837160c01b84a9083620ca45cc03706ce048c39dc73b11720ee252ac319068129462de85a51305257e16d895e84bf13e4292411f84be047c28b850f14a125ae3688d90821319f433d810881ef03dc7f5444f926625ac22789dc949f218c66c40f181e21082478c23711e1292e4088ca302e630324d5c149135529261d38c96948b305c0bd8c988b37166c0174a4380ea3a82520c17102e6303a51ac5d90bd2178c7c38246945f418455b8171157516460c489f50b2227ca511c17f02ea306250cc09d0566261a4ccc1fb10a1168638489948b3716842cd8998942f1c24489498b81e6225222ac90108aa24223adc17b02fa315a1bbc7cb1f89036e05180a501b5092615e824683833a2c239846b1d2e016c30d82431316092421381a31cfe0ddc0e082970eb50cae46d832b067d284e0c4819710ed092e2ed85ed04951ff63fe8ae694230d3c44d833e941f048c18c8fb6940b154424f89b30ad927fe11382390be9278e5278a6b149e113c52b49cf8bb617b412449b3829a3754739809c935f313c0bf8d7293571b440978cad0d4e3ae24cec0db0151262e2ef8cc48b3f39e40be817f180516662cf859914c12576321898a90671b4409185d288a3190c418883308a225724c5cf011e310f061e083a2845308a462849899cfe10824c3c14d15cd160e0428f90873b1b441888587073a160a212c61b0849261604780ce92ff378c72d81d892fb18fc136423f8e7e112207dc23f01f509e66588d01191209e467147cd8bbe3b121dcc7cd005104ae1dc8cb11aae04ac680497595362aa4550412b808a04fc095494d9fba39d44a6496d99fe0604670496b9266274a4b3c49505ad25960108e9492b7) (ReplayFast.packedGroup 6 0x1af450b8187173e20da0c3ca471b4a0cfc27284e311e611ec0c3421787b618f45238643195a097410b826988c20f6c31e86d10826105401b8f8d1b2e370413443978bc217b473f8681092203c212ec33f068a186c6e081110212017c78a87f2833b01b42d983bd1b2d028639385c501420e5c3af418d831a139427182670dd600bc2468531148e190c12e88131ea2044c0ce892684bb063427284e304ce1bac017848d0a620f6c31e86d1195a0a6c224804d061a1b440c68cad04ba0a6e0238eb70106042212ec02f148e32b416e41a38c36109424d8422831b00bc12e82670dd600bc24685310c7a291c368829b131210a40d18da505e606341a041a38da226245238643195a110c35c878d0345110e368898909ca138c52386430d7a0b0c3fa871512420b72214c3db0c7a0cfc1a2878b0c3637041f4cf5113150a6e1ed863d0da219f433f8315067e0d0476582699d1a239a133c02f091a291c3218e3f1f563ebc34d8cad11de2a2c32188ef0e1224ec4ba8a8e828338940a086ee84c717647f9418d847608b4161867d1d6a10240c6425d948e085e07781ef8e2616820d7c1af0306162a0d7cc7b030231b20d1c2db124d06764c589ab00b1061e6438cfd030e337a09fc6bd05ae1fca089c0e51bde017c25740d58dda17d2064c2611451010e33e8037057e0472017c8e90086190c34d84e309ca00bc35c80c901b2266481389ab01aa12740778c8b08b5035602186e10559032601786b9008634ea017c4e509c61a6c02186d10d7a00bc2a98e3f0c6e0c442c3836b132607bc169897f05fa0324248849b15563e8c12c8eb30d6e203c13480d510b214c421a8217105a098c13340d58c861494766829a8193010c01783110d361af40f7897f1c7e36fc12e402f8d361af427284e300861b44321819d1d3a07e442880d903461274248849b01aa03bc12c83e9055a216436f85311f56176c30c842b1c421a0416b828112961fec0d2824f054a116c2ee80eb005e04fc0648741141a134c089859a805f17744a583b10c8a04fc2a48947005e26340d7891e87d326ac3cf8e9e855b1c243624259855a198a0d1c4e509c6067434d86bd03f221443218e9d00861b440d1879f04b20dac2f583e793160ac21b5cae7055e027212cc4e50dc2138c06c86bd03f2214412c80ef07d10c3607284ae84b300dc35e84e309023f1425482d70bbe0964763419d8d361af427180430da2190c12e849d0922126c1b588bb07aa0304235806d00b614ac21985251f561b7c3cf830d0bc21d1416b8095033a1fea1b5c04304ba1274248849b0d361af4368897913561a0415681a50536216436f85310c320b6c1b58fad015a15dc1dec021138d0dae077845a85b720b40c0893912050a6e4bc86d10a4a14ac27b829b0dda0b6c72f82dd80b2249a16dc6430486249c30e805909e217d2156ceeb0ad60ab40fa8bc8853725b4493426782e23302131c645153d097634d86bd09c6010c32186e103461e7c12e83d508d614ac219851904c50976370882d011a05d4528852b08a2249c0c08cec84b31af42498892843f047c52841cb80c2017427341c5823e292a0d1c6ef1f56179c7e241538e1226a438689948087010c474410182762cc2021c0430d361274080814d0da2190c0a9814d0d361b443fe9027057207e417e8da5067d054e36e85db0ff904ae15c86bc8203010c34d86d1025614ac080412b8086053434d86d10a62235c3fe408d811a3562080c14d0ffa176c2f586dd0a322e62075c9530306060463540d981ca3cdc25740c3846a38aa060c3cb08e9026e34086bd05561fca046c6451ab9016643981830302319202ac50b0a22276428389d080871394271869b00aa011c021805381c212ba021c055053610ec27186430086072c4bc404385360154221843b0d3614ac7d5809b0da2010c24885250db61a04223831504ce02340d1833a808726ac3b580470d3614ac7d584e509c6014c70180c304d20cec03b8043054a078c17c8deb1a82036402c890308b501664928455128a00bc29e845312c1014e34d805306820cec5b880ea80a71dac6f584e509c61a6c36883151cfe1a04029852b0ed6257c18b83151b4a1a6c2de8b711be6016408080c1101e007c063806d043e34fa060c76b01b2011c0d58739018200340f18d3f1df604aa080c53d0b2d01663ff81c50d79015634d829b0a563eac31e809b09c61b44321830d1356015474e8e2b05020b6c701881304ba031412c833b00b2124424d86db0d023e1c2b685f5055610f446982dc80b3138c36e8b710aee013405d84a9031a120c39c815b03561ae40d680590c3e2a440a981010a8220fc686410187f60ef4609405983aa292c1b581010a7a271402c89be86d71c4c4d640558c861b4434d84e3053614ac7d58055061b19f433d898b08ea22ec2ff805b0d7a1e7c3a240558d360a6c2958fab0c7a026c36889ab061a015424886db0d020c54777852b074e085a02ac29b0a5626ac34d80551c0637ac10bc45b10e61c4c41f41d582a605f42ee405589c60a6c29589ab061a1b742f085df16e21a6c7d5809b09ca1b4432180eb067601546d2831508ea02bc3408577012a120c24288c706be1d7c2d981d5062103ae19a848f042d015603684e30a560c3436e85f716e218f4272869b043e1af407586b31bd6015422d85490bf5)) (q (ReplayFast.packedGroup 6 0x1b4401b88bb082a2b3c1928e8082270674089808d07961a6c01786d10c86068c3768187027e13ec29584f9095211ac2398e8b006e0d9c207805b207a1e6413287e4827f190c017869b011a0f2c0ce81a30dda06943c5813e834b02342988435030e190c017869b079606740d186ed034a291c3d49035027e0d245c5874a834b190c017869b011a0f2c0ce81a30dda04fc321802f0d3602341e5819d03461b44191831904ce124475e8f3903dd061e046802f0c86061c27d852b09f23b042354187811a190c0ce869b005e0f2c0d1818718a6364a0c3c6430d361b44376813f0aa20c8c18c81871d79068e71f8fab0dde14ac27c846b08e6098c1c09034833b1a6c35e8113005e023413481a3034a291c32184bd0339069637686430d360304235806d0a5604fc34d86bd09ca1b4419183491b3e2e2c0df86631b26061a0d1c2690dda0234321869b005e0c6409f419d94f607ba09fc169119613ec2958037095211ac20788328227044c35c808d0796190c09f8e9d01d207ec0ce8284827f190c017808d0796044c35c869b0da204fc27d852b09f212a42358e8b006e0e045238f77101a2aa40e0413f8c8600bc04681130d3614c47d5863d086a10cc09f824303ee05a43c583490efa1d5481e413f805e1a6c6298faa82271a6c35e84e5011a0f2c0178643022603a477681f9050a00347d2852b0f1605ba089c643005e1a6c04683cb0d7a044c09f8037139e050627c8c52827f190c017869b011a0f2c35e81130da205041218d9b0df604fc0c3c49104cd04fe35e8fa3027d0506321802f0d3602341e586bd02261b440a084fb0a563a2c13941418c8602341e5802f0d361af462981138da23eac37784fb0a5613e42ec85e90bc61a04254846b1dda091c1c081a4811b0504046869b005e1b443218113030e02142768d97206e048a0c3c6d1005e1a6c0a0803702461f2c34d802f0da200dc0918141030e021412e4187822600bc0a0808d079e1a6c3688fab0dde13ec29585e31d7a048c3e584f9010a351c14f8d9700b622e2089c02f0282023434d86d10c86044c0c381a3010a1a6c36884f909da124413c88cb0a62048c052878b018e262a0d1c69b011a00bc368803702460504321811303461dfc19187ca83471a6c01786d1006e048c7008140830f1fdc18c8123119600da089c4e50d720f3c34d86d11f561bbc27d84f90bc618fc0898ebd0952048c16e84c103ee061a0adc8f3077105060a0869b005e1b440ad81f1148e26240d1832314aa232c133415b82821bb4046869b005e1b440ad84fb09f212a401b81231cfe175c19185631d463b3a0adc1410d3600bc36881690632056c370849104f1056e0b4831904be099a0a0c69b005e3eac37784f90bb21b74156408d811a1a6c01786d10bca13940a084f909da1c7c091830d12f1050634d815b005e0234042803702821bb4143841a82831a6c01786d1006e048c0ad8a8b0bca291c04680851f561bbc0a0877f0bb217a41b088f30e760a7c3e542dd810a0c740b2415b811a1a6c01786d102b613b46a3825f0102048a0adc69b005e023404286d1006e048c0ad87cb050f1a6c368812304bb0c8c3bf816682b71a6c01786d1006e048c0468fab09f61dfc3e582931b3239ac03687fa811b00bc34d808d04ba07c43688a471312068c35e867d0cfe0c8c0ad84f904ce0aac19e427386ba1af2046c02f04e6023427c86e104cd0236139869b0bca09a40178531011a12440ad898b017225e20adc69b0da2048c340832302b509e60b4852506462bba046c5310dda1b4437080370b3e29440918169171602342eb8dfd06460d246ed87ef0aed09ce34d86bd0bca09a4376802f063209ca0adc69b0d7a13942f286ed0a6229f42d7896502de112400f815b138e1adc13c82d3075509ce368816911963a8c27d84fd006e12a4340883307060aac3088615149109a634d802f1f561bbc27c85d90dba099c34d86bd005e3eac27c86ef0bc61dfc2ec86dd063a0aac19f42678b3e07ba12ecfab0dde13e474741f187be32aa0cec6d1204e0a1c6e78f770a61063641681711231061e2b2880c81b705dc24f8420814319f433d8744805f23a413386eb005e123429883db0c7a291c3688643030e34bc05084350876118406d8415031a04640f88a05093e1394271836b033a1af402f804b207907c60788926833b2b3c7c68bcf040e0ee20c6cd2f09ca138c523811d002e0c3416e40f1a11e413a06dc49d093e139427180f10b2217843098ae706d6375404e83e10d7a0a541dc81f100be40f2050c495093a127c27284e307b618f4368842114be036c39a8a890ed62b9c1b58dd5013a3b2c22486bd052a013446f819d061a09b4050418789ca138c13386eb005e1234298818d086a10ec230818704e611841ed863d0da20974209841504d200dc7c685f51b6208b46cb425d88c20f6c31e8a470da2097414b829505260a4447380c511e61cea12ec4e509c6291c321839704b909ce0248cad00ee20740fb889a84bb0f84321825d0d7a0be4491425d83e21fd412e858d1b8617d20c3c02f091a14c40c6843b04ce1bac0c3425d9e2a042210bc811149605d40bf8bfc830f139423084e30c7a291c3688643042e369419f818701de104c78b8415006e12a47c689ab090609ca0c3c4e3148e061c47982f4830f291c6d2833f0da2) (ReplayFast.packedGroup 6 0x5d635a817f02ea305235acd0302e630d2342ce5102fe05d460b46678cce05f40ba8c988ccf1e3c65d466382fe30ea32fc65f197605ec620465f82fa05fc600461d8c0e07fc30e46458e7a30e231fc2170c4f0c64436461f812e0f5c2f744eb839a0a2c3c444718c3e13aa110c20104421db43ea84711111187e3b98ef48c3b3b4c77a46158ce2129a2efc88f0f2a1c6c4668a690bbe29fa309c2fb0d7d17ee1008ded0f8d175623885d51c2117de52390668ae329dc51b8a1f0ae228aa2f4c9f911d23de2180c7711de9035e06b83011c89179677a8777152509e61c482788bbf11e472645c581b61b822c3c66f0b0d16f63828994883f2f3c0578d970a223ad4204860d0112107a2ddc20f1fd10a9e37c82a688a327e438784508b5f05344ac457992f625bc4a08951125215e44c745a790fe18cc30785a70b5e00447eb45b98c6a09dc6a245b3948e030a2d7c0e50b4e1f041c18fc31c55169e4558f3685f321940b98171180906d619f8341052a06d4161409b903a1af417c809a835306a440740dd905a05cc06e45a58bbe179c329450b8a3e142a2d0c98b0a5d143653c850d14b50f7e36985df0bce0f7c725459b9b2a3f022ccc00106da20ba2cbc2150129162e80784a48b0f19f433d881a8b0719f482c82c485fb24cc17e4489944a1c4c24445778d4236522b5c6b50d0115a668c818119dd15964fd850f13d1158e39c8c61005114f607c80288a3303ec288c0e70d662f3c176450b9ffa3f12283c0e71cd5141678489968a030a441798d7b0d423eca278c6a11edd139e69489f689a7150455843618dea265a17dc2fb06c1133e3e086ba898311a42338076896701cc3ab41e983d2169a257c20700510b4616885008953117c1c68e9b0bd2089c6a2435d8cce0d72249c6f71221123e3078e08878318cc22f83c10cd912267c4901088f7104c6a244738a4a126c69a446181922a0432c43b78d0a0eda22ac0a30e750a9e52682a71479114e176865888a31be454b444b8a12144c52943a580020ff41fb8ad085df178c2ed83a50ca50ba614c82ef05d1110e38289fa886f18c46a242ef829e0bfc78f8f1b0e5a0bba217c70b0e22282a214c7cd048e082c1dc4425999e06146394421879e0f2c32b441b99e20614646441587960f521d4c001076a0ea45f54047802e0054023804902ce28bc207c0f11071100e35c8b82878f15245f743c184b611221dec38306890eae150831b0f550cf619e886887331c2c43e439787060d021c7c05f00b609fa1c1c27b04fa01da1bcc60d0cb10dde37a89fa86d7100c32c43678c1a3e0a1b0c2f900ed0d763838daa867b1bcc42a42fd93aa11344f04053808e014a071c0b1129e0cfa006c4d909ba0032060c0e301810bd638986fd132d049632f838e811b05c404640f581ea04920efc9110df224520d2c1df03490b7630584ce8117022c3e24125827604920cac6b903290aee1ee8378855f0f8c24442ad8cf22ea2143c3cb08f509e6313842e84e71aa43ce42698d520e62121c24302d1099e38986fd13f909960ba817315a9098e76b8a2c84bb0ce43b542598e261c3c3ef42438daa34aa0d5c5f303561cfa0c3c75b030d056e2cc815a8383397c7a88fad0ed60f6c7ef41b7836e169465f41b78b4a05c468b41a58eaa078414a82be834715a46b7419d8af6167a0c3cc0702fe33220b7c92f018d056e7a38a64827f204c14040db87420cfa046c17b078d010e522817302e23002017c6d10c8600bc046814d01f2127402180db023a127c24a815b093e053407c811d010a12740e881cb02ee26740af8ef71c4a177c27e813f17a63eda0adc0850d36138c0ad8e970a56059a0adca5f06061f2a06dc043011a127406d86d1005e023434d8043093a127c24a859104c61a043778323152a023424e8043093e108432184e31dda1a6c3688591143205341b58d3a808723a4017808d093a03e40a686d10d36010c042811d1e6e20d46a384e3061a28641b589b309a23a1c1bb816c80871a6c017808d01f21b4424a8043021a1a040ad863d0a561bbc1918a7c82b700bc0468043011603e4575878b02c9010e321815b0da200bc046869b030e05bc30e819d0dda03e402185530bad061e24e86dd0dc2176c50c4043811a00bc0ce818702de138c32185c503ee1bb435c815b093a03e40a686d10c3a068c02185d6834700bc0ce815b14a905be017808d093a061c5b886d10d36154450c8f810d7205ba0cec18702b6138c0468495093e1a6c24e86d10c8638fc37785d90bc61b743408a19033a28cc54181ee833b16ec2b682b51791061e271808d092a127c34d802f093a053436886bd1f1e09643708187055e2aac49381ef0b0626ba0c3c08d1dc200ba0adc08d029a00bc32181870d720674376815b0346176c2f69037204e408c7d48246834700bc04681870d721a6c24e8f810da22864370816f9916249a0adc6ed005e023424a849f0d36127407c86d10aa216ac5b886630c2a30a4191846f036e05bc29584fd0782056a0cec1870d72138c34d86d11c7e1bbc2ec85e9140a2034519883a830f125424f869b0da23bac35e8f8f030e1bbc0ce8f330495067637d8495029a1a044b382af05f9061e37d85e3086e1a0415d8e74827f186c2eb411383ba204c0ed408d91d200bc0898643011a0f2c74b852b0d3618f437788bb0826))) (q (q (ReplayFast.packedGroup 6 0x3ac305808906761b7a075c089067603ec0778707144a04a4119408981f602240d580eb167a065c41f40eb8112366c07581ab059e28942f486d110ba183c3be836302220b9423f86a50a5a0dc426681270e7211ea093c0a50c1e081c11389ff04ee049c20485a50ed20d3c44f888305d5081e052860f08a63f5c6a28207040a1604441887b069e227c17542e58efa14c411c866c8223127425484b90a6103ae07d808914460b3c0d58499094214941f7849d0e0a1c1c42e85e9144a1dcc2db81290a62173c3bb82e5028612b42668111069e01343de835901d60d0e217844313f103ae075818b06e90b3e04480fb1e820b3c30c80890dbd0b3e04480fb035603bc0db85250816104c51286d10bd21df44ff84368357022407d850b035614a451241ab811203ec240848d03563d0446b895509420b3c2b28b9e8357022407d850b03562894369808901f6142c24683430bd20d8e30786311c96039c2a543438da604a404480fb04650b963758d5e859f07441ef41ab811203ec285848d0da61fbc51281ab0bd2074430786311c9506ae51285e90c1e18c472586970a95022604480b08253052c17f86a715cd02c60c48aaf1eea27e2044c089067e186404080b101f604a41a1822d035606746a241ab824e067642c877c82530cfc06d85230252036c044849d067e0204058819d0c6210dc478827b09ee392425080fb03121cf441f89d3182e30f41fc8d0a833b04a406d8089093a217419f851f09321df429985351a8a0e6c13d82771c920d54172875482530cfc06d8523025218c406d8089093a0cfc04080b10a3e06ac21988f1067e036c04481290162127428f819d035721743bb85310dd61cd20cec33f02520b8c1e683d501b60224250851f0c62217430c8081016203ec21a84330a5a123c7ef8229040e067437586a30d4e1584167871113ce26e44e585df138506765738dd500ba10a2094c0db0112127442e833f0a3e12642998535086a1334356875481130cfc0ce823b046a04a406d8619010206ac228833f0a4602c42f38e4b1e3e01ac0448f370fca147c0e080fb06c614b41f1881302662abc41f89f9084a3dd21b1c0890a620d8c437825907890f8e036806f0bce0f8c29681d109a638fc3778d4f0ce217da269c0fb0dd60d3c3b18681092e15b42e5818d078b2abc27341ab8162067406d833f010204a428f82350e2a06ac37680fb155e0b3e41f8cfe845f2abc4fb41ab825211420cec0fb02521144269804305fe387c4098ddc82530cfc30c8081016204a411a822d033a1df40938d44825306743be80fb067e020405881291a8a08bc4788277078a010c17f8e1f0d4e01743dc82d705a60b3c242847f035614c21e2c0fb06aa0be2094c33f01b6148c0ce877d010202c4269827d045e23c40948801102a40541e2886f0a61134e07d83a6833b03ec42c833e81f7067407d833b1196111637085e8833b03ec19d816909fa232c0b5819d01f2238c77087a902ca161c2698d3a833b13cc27e819d0fde351c0af8dd9144a183403782ef0a7618c42fa40fb82d213f4465816b01f603e44718ee10f52161c3248e850bd20594048816b09a63aa207dc8cb0c9203ec74285e8832b168c5dc40fb82d219243f7808509fa232c0b584f3144a18c4307803713fe03ec6908655088a065469d4649867e232c2e244d38122192c26989f90c921fcc4d746498c92193423747f38d62358a1efc49d1446235c1ef8fc48f97291c3e547ef81de13e42cf47e581ce1f7c21c8e4a8d2f014434b418599a2061463a47df882611aa2e7c0cf0b9e03323eec4131e091f563068f488f972dc45da444f889e27da3e2c06d00e224da3e0c48d0d6d1ea607c87ca8f3b0e343bb445588aa14923ccc259005d1b164fb89c913d626c436289d4868708d439d83428eef14c41b8853485971ddc4eb89c313960b2c4f647979a6a0f6c4e083c08f1f1dcc2924789907e341a3bec6310c6614d23bbc7dd13ad1dd64f889cd13b61b144da4683969205cc5694239847203944238e4b03e227fa1b3c3670a8a34d21cdc39b0d051dce69a84a11d351db63678435119e130a2b2c01d164e129a284c5650a1214544f744e18d9e1d343f48680879311fc5238e0f079213823afd01b0b5a1a7c23f8e0f09b63fb20e2c52503891d6e1408d3a8eaf32e43588cbc8eab065c153474b805a1fa2153c2a713f1114655784508bd32abc2f446fb8d621bea3a0c381094d1cf62a4854718b205cc42b41e1a00a11b41e284a683b307840ec453b8bc223020f0c53b03c11cee52386b68e73039439c40bb899a02ec251473980fa392a2c0c581209912e625c8986824f039c0934735896600b457343f187e23972172c6ad05c91cb636a8f728e4f17ac1ef4715845a09042fa470d8c32185c6a3417182e2302c0b98ca082e305ec0b88c1e8e0b1c1468a4707967e05cc563470582e6312a0becd6502fa32da37dccb902f630fa286cd0702e232da011c3290045112e225850c894b1284211407d81ca01f475a4407894a101c25345bf94362aba20cc6310c1a1b440db80ef081610647c681bb1c2a19642df864f13fe09fa34bcf8d088913ae34b862909d51be6146881e8de7147c2e242dd8c5e0b72362c201012e181c51341c59f5a071206bc42d01ad198e4368f8f0cc51ade05685cf015d1ad6616817f1a81) (ReplayFast.packedGroup 6 0x6f633482830cb105be07d8007003e02042ed86dd0e9a07042f1855708a219647ca865305de029c29080610786007411f8534803f0d1407d8007011208d4512866f0bc61bbc70183191ea2007c42e812981e20d0a00fc0fb000e289401b85e90bc6176c32c8655082635dc02885250a52290a003c0fb02de007c0448007025237140de82da8253007c094816e837b29d435b401f82de03ec04483370e760ba40b78089066e001c07d86d51b4a379c18e828106461b6c3a6852305fe3adc05780ad1dde01bc036806b0042007c00e86ed0c6e18f436081bd1ad204b426b839f0ac206344de89b11402280c452882686470bfc333431d8c1618c40be8eee85d305bc044833701f61b541748451063a14840b98534863b1b6c777851f0ef90ba60b782e59f1211420b7c00701f6022436a8eb702de28946f182e510ba0bfc07fc0ff06850b960b780070112289416dcde305fe1432121c60d0daa114c32c82090a2105be0b780fb068a090411a808904121b5451280d50bd105f6318860d0a223ec432c41738c1a18cc7d8866c800f03ec044800702e605f438686de82fb05f4276810709f21b5418f83370486351c75a86e908a105f627c85590e1a1b543be87390cb105ce07d80070e1a02243718337148e351a06ac63108a5001e00385e881271b5419280d4800f03ec04984ed09f2097c205841d01121b543be872d00fa001a049c5e902e603ec04486d5144a18c427f817b05fe060c2bd89ff02fa03e404941838cb235143068d4682f71b546ec850704120bb20b9c5e9011205bc18f80fb0fc60d1412086d508a618c4512416f8bd203ec1a280890daa0d8c51240fb811203ec0bd816f02e628bc42e83430102060c172417385fe2cec0b98ac28307178c2ed83470306194c32a80e91cee40fa0c1d03907e105be0bd80fb145e217407880890cfa17b419885510aa605bc22885c10bd20d2c04085cf050234a421d82da82df19f42f6833103060ba41a585cf08760bbc037807302dd0ba642e85e30bb60d5c5128261033e196424e843b005a14da0c1c67d0bda0cc42f185db068e13fc2e78a2508760204177865900ea388a0bdc0fb02f6060c17f82068307022407d818305cb3694228417b830603ec044817b0bd237142288de31cb60bfc3ad417b82f603ec04482e906920b9417f868485d3060c228417b830603ec04484511b4a05ea126c5f5088e26120c1c18301f6022427f82ff049a1a14119820705cb1b5437583151a610b3e17f80fe849b02240c184ff05fe03ec02140c7819e09341f980c684e3286c51242079f0a34220eec4211101060e0cb82e482f70bfc02141518c6617d4219865881ff10940c1818118cd03ee04480fb0cfa17b42f1866f01fe11440a88f590e8e1e9c14082ff1705054618c86ee81ff03ec2ed80ff0dbe022436a80fb035613e433783190f7214cc0a8885d11b63b84039802d05dd054604486d501f606ac27c800106da0c6433787b90a6619ec25388a11f020ba417f8f7d00021544543905f20b6073c2ae8bb281ff022436a80fb035613e4000836d0bda097c69a853501fe049e3a382ff173d03fe04486d501f606ac27c800106da097c69a83190eed03ee07d80ff0112049c654812994361142093c0ff040e022436a8323024e2f9c37582ff0d021264322412788a203ec07f8a1a81f7081c07f808902a217a412f84f90daa1ddc3b9866d071a11cc22f83db02520c9c07d812682a317a40448325040e097c07f84f90daa1df4306838d0bae14d407c874705fe191207fc20709f2022418e80ff0a6a14c423f86c281ff077404482cf040e1b6c07f83db02a21cb207fc1dd01fe054631e845081ff081c27c82cf0db6022418f86d5088e0d640ee833706322e2c28181510e5a0f4404980ff01f2114471f852d1b4e0bfc13883750e5e0bfc4fc86fb0eae05ec6214375805e0f12138c58f210223bc138837486b310cc21c872c83bb02241678337040e1b6c18c831d063e13e45c5871f0a06054436a877d0eee1cb41c684470f5640541e8843301fe03e42c7865903f60d6427f88a90a5a07741388e7b1fc60dd61ba82ff0e5d0dd617f857109de1f643b8837513a626b477a89b686eb1a4c45e435981121b5429984b50d220b963d289f8859f17a4103825f01120c6418f84f90daa1e72103c207088a081c27982070b3e236c035805d00e201cc07c8ee10112289416783290c62205c04885bb1cce14ec2b19000859f081c51286310b3e236c47180f901121b541a585d70c1e339a103c089040e0b3c18c831d184218fc47188db0b861ad2167c2070bd1024e04984fd02cd081e7c483450c1e022436a8a250c6211bc39684fd02ce03e431341ab9e1e161a094c56f1bfa0a8458641278a6a14cc22f84c31ff103ae07585130a2a2762088c5031a5226f450089b11412209c145840081f738fc31e852d07b6112437789c10c2903ae4e9851713f5022607d8089067603ac7a78f41167a1dac42e87c10d6e20fc8478a75085d03ae044833b024e29d4075808901f61adc19d8110824f17a407581270efa03ac044833b01f604a435b8a250c1a1b447c68511153104a60db8a250e9a1494368860d00fa1962093c089067603ec3e0848d022302bc78f850c81d703ec044833b01d617a428580ef14461274382870708a204a42a3878881d7)) (q (ReplayFast.packedGroup 6 0x19f407f9031058600140b88081066a067c3a6849d118a27e446585470d0505c600f80ff000a19f42ab866f0aa6117400f866f025e1ee40b983191bce05c20b9c3411dfa0d3a094c01f0aae19bc09787b90aa619dc8188173046a1f8c3b5812882e700041b685eb0bb6109c0b18a55063205ca0bac34102e71a341a7417186861ecc078412f803e001c07f812f05723df4000836d0bc619ec2a885db144a2a1c040819f02e2194c83184a682e30004002874d039e1574785416384ca2d2c0bf8aba825f001c00f80ff0cfa19bc2ab855308ba178c2ed812f0ca6418c3f48a25066a0a9a097c01f01fe19f4003903105860014512819f093a23147ea40ffa0be007a063c13b164503160b4883f167502b682e8658811b216429740438ce23a44253840d0a49007e00f80430d9e1982045c149097e058c22440438116001c063804304ba0234344823e811b031c5238173011a1a9400380c700860974045824111f102360218007018e0cd4045801f10b214c404680b10c1605f2046c043018e022c42c8531087e05cc31e800704ba0cd404686db04b60e9c24c8ecb09aa25b2046c007018e010c12e808b02ea085a021c0c7148e001c063833502e6022c00f80430a52023418e80ad018602bc00e806b016201642628ecb025902c61c886c4811b05cc02186a50116001c04682b311f10236003822d11f1010e00380c702e6022c00f804305720acc046831d0161023634284990d021bac1034043818e05cc045801f01fe1b6c021831d015a030c05786b31dde0074037806d00d61bb431b85c9025e15840c6822e8087022c11f808b05f2031c003801f011605cc07f86db066a06741a681d50cfe13d429880c5090a120c24b8491011a05c40e286b10086290415b81fd0ada0c14039805d0b8e075c01441d58116001c0b986eb045a1a020e2c2cb13f10676003801f01fe1b6c19a834f1d9613d42988497092205c4046819d05020e9a0cec007066a0d3c375819d056e0bc4169856d038a29ac2a189c513d2274c11089ac838b1bb4375843508c611942c685c704fe0b8a0cec29105860bac0d0875103d61fc40ed40ff96e2085c057806f03a2162a063c173000e007c1a082930116375c07f80c70bd2049e318860d02fa2f8c12640c7803e03fc063834102e6022c00381270526375c29284990a560c0c5f186eb0661049e045801f01fe1dac0038175018d03fe063808b0d12001c15c80fe818f001c00f8341052605cc06386a511f1031e0b9808b003e0d046d280070526049c0f880c7033a12ac0998135058601ac00e8da10085031e00382931bae17a4318860d0bea0854063419d86820d0c2f485610c621834137412782e6022c00f83411b4a049c255813300d602bc021412782e6022c00f8341000e0a4c6eb83430bd206746fa81c5042e14ac27a8be3019a28a40e88126833b001c2b086eb0606075427a852482e7067451280070a4214d41ed861703ba022c228817307821db4120c2b3045b0aac021419d83ba001c51283350116007c12086db033a1a24228800710b2115c29a8353054e05f42b087750dee0b2a0ceca2504821b6c0ee8007066a022c00f8451045a0674777423f8956010a116c00708ae0d4c17c417d887e05f20eeca2501162164299417d8c6610ec12d865882bf132c26283028117022c003815f0a5214b462981690eee0cd42f4415f800e289419a88cb05c9022e003817d01f20acc00f808b0fc61ea46a3815f1bb21fac2768335063e01b40e8868109461024374823f09bd022e003817d023636ec159822d05060cd40b488cb011613ec7c486810dd6077216dc2fd089d077655789f90e1e07744fb428383120d0a116c53309f209020bec00702fa08b414186a5119611fc181428382fa13e40038283066a05a2141c22d02fa007c1a08a5504be0c7c27c85311f5607c431e838d0ce21cb420b8375094d08b60be800711960cd4512417d845a05f436e870d10d905f6120801f0506351c0be85e8850708b4436424185ca289211fc2430cb618bc2a28e24845b007c0038c5314aa148427d8f990dba182c22886eb0d020aac32f41dd8cc6106a0e0c3810c9d049e318824d0c1a149429584a7019e008409341a79efe14920b7c60d06d617d2046c08d0bb9049e304860d1cfa3c8c32d41118a5611ca07bc5e1034e076206ac4bb03b9007e0038339003e08d4120822d022217a436880d506c5007e07b8225003e0444368800706660ce42f4863104ee23c427b8525071a07c40e0877681ef007c08886d1000e0ccc19c816f05660af43e684991d961b0c34080f70dd617a436886310c1e049c5df85f50416031c11bc561068505be00f8007066605ba0e0c457069d05be46583a6803f001c19c85e9000e0ce4199811102de08dc112801f024e001c0bac2b90d09049e07c8126803f085c2f48631003e05a20b7c175000e0ce4199811114c203e42f481278da218c430785d28223001c19c8a24820b149430d84a481f71e3c3bb40898cf204147db401f8da636d2003c0fb000e19f42f68089003e0cbc0938dd90bc6176c2bd85530aa2057c036806f0b8e195c0b7866b14ea25e426f87470221049e0038089003e17b40938081144905be000836d1a8e376452f401f8112007c00380810cde178c2ed80fb0dba1d340b78da71c060bfc0de82811705) (ReplayFast.packedGroup 6 0x22542b28d7f155a03c416d8bbc811319bc35d81fd029600041b6867b0cfa0ae472b832b202e15941a283470692021c7a88883015222542c240858fea0b0c04282c0810f19bc2f186bb0a9640da042c23b037d01f63a7834480eb19f42a885571f7e422a038d037050901ae2f185ed0bb619641229037015d019632c90368087018402d84748047007c003802300ea010c032815f09fe23b2021c007003e01d4011804300cb286c03286310da2012434484ab036e0b046c686730cfe0a5414b859b025a222c294806b08aa107a032c6d10d1203ba021c08502d6232c344859e8047007c003802300ea18c40448043052639b4197866b010e3b941214043804601d40448007003e286c31886d11d6e010c07280711fea18347c68ee504ee089c4ff82391b5a0f74352845711f20d3c1ff856110ee157c6b54043808601d4318837900fa019403a86d1004618c47308ff480fb01d43688007003e286c7658457090214c43368525023e3532021c00700ea1b4431880230a22039c7fa841118560bb4102846708be028c00f860f179a022402181b7091a04642988457177609cc03e805f0b8e402a044c007003e18c4042817b052618c427f81830af608c413d8e3509a1021604286310da205a40b287a909fa0a5c16282310a32060a03ec007003e2f3408c85af093e12d415a8e87048a021c1dc407181ca01f47fa404381ce104c7fa40238046007c021800701de046c03a8a2309323b2c6fb823280cb007c69d4043803e385c011c01f000e01c403284f900ea18c450d825f0c1a010c04a8023058e02245e988eb1b1616ec81785f30381022616386d108de05b474080891f22084435382c11fc21d042038223205d010e03a806500e2007c27c80070086025607c80948087007c50d825f09f2008c003804317a631544758d8b1fa607d40df85b106ce14c2021c6d10c62097c306846f09f2007c003816d1d02022410886a702de14ec16081f51fc2010a04cc27b0236130203ac01f04e1019604c8007003e01d42cf80f900e202542958a1d1f120d0c032841a812b05a473388ea80e3007c003807101f2027c03a80991f12025405c8343023637dc645409f82d613e43be85d70c16183412f4099803e2a0a04ac3491d9613ec0b440758dc22892038c16b003e001c2cf87ef11961df4653871f18aa0c946c5807100ea40bc30485d702461bac36f81a680eb05ac13b860f0446175c1b4812305ae1bac1ab407183ea232c192816b003e3aa40df86090bae17d4083812305ae1bac730907906ae226440a826d0afe196a037c9f911b2164c46e406582fe3112027c80b0b26285200fc01f0cde178c33d867d0bb6001c037804f08a217a40408335012a097404f874d0dde019415c849d1bd2138406240658cfa019448b878080cb15442a985c10bc617b44bc89a300e20b543e7806480e300041b6855b118a01d40388098813f15442a985c100921d740cb87b4812b001c00f804f0bd20cd404085510aa61704228806f0cde178c05688cb0dde28bc5568d2f069a0ae424e852d05022314523846b01ba268a027c06f003e001c02780ff0b660cd4040866f0bd617b433e80ad119628bc15c8767012a02cc0708aad20660b9c13f87b306aa07ec334404f80de007c2f585ed0cfa001c04f9031009e08d43f180a701860d043b58aa1003a02d439182c300760514556874d017a12341a48ff90a69013e00f809f206201bc000836d0bd617b42ed8007015a02c43b380cd009e108c12f8525012a2a8409780c8809f035404a804f1541035612f84f9028234d43bb40cd828a1d9c024800106da17ac2f685db04fa09dc1c180d50846041412f812f019a025206ac4670f66097c08140b1815a012433e8a2f038a245c161825f028e130204fc06f003e178c2ed80b10076035407d809f0e9a196204fc767013e028c292812f0bc6176c32a87010cb104be2938d2e81f701bc00f80b100a10356037801f0bc617ac2ed800701aa05cc51783410ece165c5568659068e1eca06ac01f00de02c401d84f9028203ec02840b18bc6176c06a40ad8cde19ec33e867502c63e0440d406f803e01bc22885e9010202c4056813f0ef102b600380b10572007c03785e9010215442a985c108a219bc2f180ad0dde0504517825d0e9a03c44bc822e8163001c00f806f0bd20cd404084510cde178c0978281015a1bbc0a0826101e206742d985e9010200041b685eb0bb6108c42c80b0833b17a40408a471c5904be5c1801e815b007c037819f0bd101be00f866f0bc6176c003812f00de0ae405680811f121ee40a08a2f0e9a0bbc0de834d20f102b6003806f057204bc00f85ed015a07e401b819d038a08d43f180e5068209fc1a58aa0838b00041b685eb0bb6108c12f8a2e833b007c01b866f0f720504517818d846a1d32056c06f003e178c2ed80ad0ca905d6030805f1f8d05ce2f685db048e0af451741718bda176c12382bd1e2101be097801f0cde178c2f5867b0cfa176c2a98557000e1ee407f845d02e2194c177906303f60f0c266806f01020cd40cf8e2311963fe4094c8590a6101be00f866f0bc6176c32982ef20c601bc03081fb0aae04bc3dc85530cee40c4003812902e608d43f183411bce09fa0b9c66f0f7200041b685eb0bb6108c292825f02ea14ac1b98de7019a1d0a0b8c007003e)))) (q (q (q (ReplayFast.packedGroup 6 0x14c35e80491f1e03c446b8399007d011600585db0dba00b401a80c300220534337806b0d7a04ac7c788d709c6014c42e80f100aa0f1c022406b8aa6004400585db0dba00b401a80c3029a003c2a886b9079e28cc5d883a5043e212c0b08396808b04040444035801600da016c0350022178c2ed802d0caa1504035403580162e62016c4030021002e008849d0cde002c0168085006900b6005866f0d7a002c008866f0bc601c4016804502821bba022c01100160f3c33e8071058600d426d90270cde3df402284e50a3e014c2d04045808a0042038c5e30aa2176c2a9909d03ee1964810402d8022136c01a81fb0016409c33e82c3001e19bc2f180710dde00b40408e23131604a2016c66f0bc61bbc33a85db00ea0cfc11a8277069204446568461005901c600884db006a07ec005867d058617b47be807101020cec1988e2313160232038d027079e011600784e5067a0ef201acb8300170044007866f0aa2154c2aa814f0d72025401a80450796043c26d8891138e0ea400586b90bc6176c32a806b0cde178c0a086ef1681011600886b9012a003c2f185510bb6194c0358043008a266a021c00103321574154403f9192238446c88d103ca22c201ac0110d72154c2aa803509b6271c1d483cb012a053c0878891001e19bc2a8803f00170a1c024886110b6000c83f800b02722c6201fc0110d7200d426d83cb007e154c2aa89c7075204c404a814f021e224400785e30bb6000c32a806b00e2291c06080430e8603b48048b0680e3003c0f7884480d7003c035403f8bc619ec45784130e9a030c7eb40358aa6155400884db138e1ae42f185db0ca6003c01f878d006a01ac04f8713133d01ae4c880458f320bd201fc0110d72178c2ed8653001e25e400e4011802240b200bc03f01662972008c05100e20144022866f0d7600145c3814b0572047400b80871e6619bc2f685db0d7600140fe851b048e17fc0088de9202e0cec6d28534808b01440228f8f00d61fa4000836d0bd6176c211800f014102260008bef16962b5459883f91db9011600780450fd20224051c00106da17ac2ed8423014341544b040898fd200041b685eb0bb6011421180511e66003c2a882b9126a25844c690570362247c0408010808b01443f4866f0d7601140a5800f011221542678991001e07ba04ac00106da19bc33d86750aa207d415b894c80c3018402d846c810f22740a58675012a161a041cb3d164a0604000836d20aa2b1410e8b3c80fb092c000836d0bd6176c211855120aa2d544b189310362246a032c143178100c65aa803116dd01162f185db01ca019201fc045007e2bca02bc00107620ecc5f640358cde19d402580b30f9e0282016c40f01410076694890e801f00b402b814d006a19bc0078a13050d003e5c38057005a003c04182b9006a19bc00e400f805a015c0078ee120fa0ccc3d4400f80ae00b401a84db0cde003c15c801d825600145c1400f80ae00b40a68035093a176c36e88d701ce154c2aa89c7000200cc337885d023a14cc2988003002e0074007802f08760a1c05481e301e219b41f789f70a122fa40c98a0680af00d403e8f3900ae3d02042c0050d7901f601b8085145e00b426d866f0bc601f2042c02d006a0f2c3a68e990fba020427285a680f700041b680f9093a021201cc09f06ba00bc3858aa6806b00b433780390d7a01ec2f185db0ca600041b685eb006a108c04182b91e9e1b7c086849d131606240434035806a01ea04fc54920ed021652f883480f700e480d866f0bc601ec79c8f1100fa28ba03dc66f00721af4016807b006e00b427c88cb0a6214cc3c583e880f7178c2ed86530cde3d0411e878d00f6262c29885370dde1e7c24680f105b501ee2f185ed0cea3d4414d87cf0f3e09aa01cc02d0d7221e4016807b006a020c000836d0bd6176c211814d079e1ae433785e30cfa15442ab849d0232058c36e810d131614dc37780850cb2027c15f81a31f7e00e413b85490aa622fc464888d11ba06cc43b409f8632059400a8396810b00b4017898b0bb61b7435c85ed204e408c4be80850316021e07582db17dd02162a98a6f144229b44fb81b31519020e24e8f0e806b020c016800106da17ac24e811914be00d441a83e6810700b4000836d0bd62a1424e82b114be3eb44c5407b805a19bc2f1807b1e723c4451784db00fb13e40a0893c80f700b435c867d0aa2155c042802d0d7221e441e802d079e19bc2f6803709ca01ec523851d0a6214cc4c580531ea2037c04188250f160cfa03dc02d079e19bc2f185db1e6e3eb4186898b0cb240dc73580a9047a007416d872301e100b633786bf00a200b4038c06b0cea052c7c78587113a13e42ed86df04be166403d871f0a3501ae07c867509da161a016c66f0d7e01440358f4f05722c9c07681630fa6000434183b30cde1aec0fe858f02960db433d85ed0cfa154c80b80110102291c28f833b06620d247be8533095a00b43a586c9027a40ec52c40118cde1aec0fe901705722c9c00b814b0bb601f472b8345000a0d1c043801100e101ae33a858700a2052c33786bb012a022403540958826039c79b851a8113176c040873b05721b7a035c7e90cde1aec0288f330bda19f4044832f167a20fc246806b01ca014433786bb110617b4799814b00020db433d85db1e6e3eb40578f6d0022) (ReplayFast.packedGroup 6 0xee0028ef70d66235c040821e8013002c0088005006e005c0bb802d00121c040cf8527043d005e008802d000a000400b875d17e20fdc29f8960805b0044002800b000200cc1b68003006e053401d8bf7076a00b452f8591079605dc0738ef7095a01dc5a581e309762cc4020813b159203d2016c005002200dc01d800b005a05dc02280470796001400585e30bb63a746ff852d0911011e0028b98808b00140088037029a00ec5fb804300161ed44fc802d079619d42a88553001e011456a81ab012e2f14027838302e101160028011006e053401d8bf7001e00b41e580e70a0e01dc20287c505722ec2016c005002200dc0028bef00762fdc00580010aa2154c02280f317d200b422683f915aa01ec7d68039112a25cc4bb859312e100b6000835b000a2fbc5fb83b50006002c2f185510bb6154c016815b06de195c3b2879b0f7e1cc422c842b085a2bec50e8fad16960b6456a4045800a2fbc5fb800b0002178c2ed87b5001e195c02183f915aa01ec06184048087002c4fc85510aa6295c2c98a588077001400585510aa60f3c7cb8bb080730014005801f080900d60e1800b12d100c600585510aa622dc45a8593116500b600585530aa2056c531909114cd005e00585e30aa2176c2a990630a71004601d8005800a016c00a8017010200b424e851f002100b6002800b002e176c36f801f0059005e01a8005002a005c0dd8030806b0014005886910ce1c0c42a4031800a002c00f8f4f09f21c7a016c0d3001605d402680490aa2154c426886710b621842c989de802f002c0028175006a007c00b849d005a00e200bc00b02ea013402485510aa6034c3f488c900de277a008cd97008d003e0058f3c8013002c8244005801e176c36f80530062014400480170086127400780050022011482c849d0012005c02285510aae1e84005855302a623144fc89a1134616dc066904b125a40fc83281cd1291014e02880310016010c007867d0aa2155c0038053057e1e8482c8f4f0102097c04c85e880a7003c2ed86df002300c40218f3300a203a400780530086052c799800500a200241d4800b093a003c018824b0826004429284df0a561f7a028c00f0bb61b7c002800b0bc6176c32985e88087003c5cf80310086014201fc0e9007d014e0fc800b0cfa38d473b88131449014600785db0dbe00c4007802d000a00d600585e30bb6194c0a9884905522642016c00b0cfa15442ab80071e721e84162400f806240c4005801f000a000401985510aa600b40078035093a002451f8017118a27e4001854717ea2d8c4ae81e8808b28fc00580010066054c46289f90006151c5fa81e916c500b601a802d02822e8c018804381d2014401fc3cb0e5500b60168031006a0634074800b0cde178c2f5867b0cfa19d40288523082a40143a284bb011500b60188035031a002c00f800500020db401f804301aa00041b685ed0cfa0d145508917005a156a021c0350062002c00f803f031a00041b680d5000a00c4818800b003e00fc13b88d5006a063413d821900120ea400b80010066014435781370292053c0018109158601e4390403f8016054c4d240358016007c00280310002178c2ed8653109200d45f88ad7055216641fc8960806b002c424878d176500162a985510062002c2ed803f0dbe416c1e18073000a418c02b85c10bda19f43f48051006a0cbc0218bbd17722cf40228f4f01450116715876b07de1474574815501ad010e2ed86df0fd2014402b8043008a092c0668f33018e020a022c67d0aa2155c3d08011057d010e00589f9000e16f2008c5510aae1e8413b904b0432002c70f82a5002100fe018800b000a418c000836d003e1fa4028800f007e16cc2918f0312c100fe018800b20c6007c00287e9132a002c3784031807e00c201acef70b32097a018c00b0bc6176c0188034807f176c36f800b20be002c00f85510aa617044248b9c8073002c2f185db006b19542f440318016154c2a8905f0b8100b60fc800b0cde19ec33e86751c52388c3a2401180ca000c018400f83f23922005c00f00162e7a007c02d00160044007866f0bb6053c36f803500860a1a01ac0110d72178c2ed865300723ccc00586df001e07bc01a4039806e00b42a88557001619f401f82c50f42176c008814f001e00041b6866f0bd600e40228422807300b40058011029e003c3378039008b0a1c2ed86df0087215438588688073004435c85530aae00fc1798ee7001600b42c1814f0cde176c36f804300a615544c5839f008a09d402d800106da383c00785e30bb6194c2a985250e9200e42bc404580221ae42a9855705e63b9c01681f9029e003c1af82fb0aa6215404f88608087138c008403f806e00b400886b9029e2d5c0218045007e19bc72a800b0bb61b7c007807d01d20a1c25e900510d2044447240458022010c271802d1caa053c005866f01b2092a021c02d0022053c5ab800b0bb61b7c0fc800106da19bc2f5864f0086108c3d3828704fe204c7be88e51cc5010e01685db0022053c5ab800b0dbe07e435c85e30826194c6f7881306b900fe0fc8781015600543e140358aa2266c0218990805b2e1c005c01100020db433785eb0cea176c005802d006a053401f8a5f0b22193c002823502562a6a01fc02d006a00440a6800b09b619bc2a885db0dba01141e58005050e)) (q (ReplayFast.packedGroup 6 0x1eb44f986870a9a1a6c01989ad0c6201044e288a7051e11e406889e901d61234306809e808327dc48480230072286c4fd806313ca1a6416480f513fa004c34d8033135a18c43688e03136e07fc020860d03e20064049803d13ea034c19080ef0112163c35d404193ee24240118039143627ec07a89fd10ee1eb44f98033135a274c0758ef5170a1b6201cc0f513fa27dc484802300261a6c01989ad0c6200e44e28da7062e380c4df89b7008227ec1a286c700c601944f284770d3201bc4fa8019070a274c18087c880df00cc4d681ff01ea27f443b89f70f5a27cc30086310da2242431487db0bca0f444e9860d0079010601989ad01ea27f434d89f71c0626dc0ff86311b4e26fc16e8a3b13ea13ac4dd403993ee2424011803306120d0419d8f89007226fc06284911afd00e64fb8909004600cc184834105ba27d47c48503067603d44fe869b135a1b4414787c70f2638cc01c803b01360aac2c7887913ca207c3d189e90a56277201cc503061211dc27a89e9107e042a019c9f71212008c4fb860f01f200e44f480331bd227ea019c0f9007227a407a89fd13ee004c30786310da221dc36b803301ba0294393808700de01cc06480c1069e2a7417b8d3a8067242436b80f913ca03d44fe89f7007227a429589dd01f627d41c488770f5a27cc30782190c6200cc329858f1d261e8c07f87ed00821c643ea80f70db100ce48486d701f2279407a89fd0d3627dc01c89e90a56277407d89f50712004c10c86310da21aac07f8041030e0284019806f066612cc02a4033867e00cc6bf834e8083004c34d860f0c621b4427b84f5008201c41a780b9067d03fe6238191125605fc68984f91ad903ee295860f043616b401588c31dbe07b413e83bf127e0e742f88225044e1fba01cc9e501ea27f443b89f70f5a27cc30786d109d214c407d89fb0d0e180c4e980570072037a07dc9f712123e246e28f9d0a06271437c89ba81f303d44fe89f70d361b44296806313f63e247ce8879008e002c3af406393ee03d44fe852913d212b47b883d910ee1eb44f98013121217f428786d90b9a20844e28e3309b6020480d834b03a626fc2c789b700c627d207ac9f701ea0ddc6e289c51f12140c48485230a3e274c0ab89e881eb400c4fb80f5138a26b437280fb13e60ddc50d8f8901f20cd428f858f137614cc1fa8081137d03ee37285b506ee03e67c4851f203614ca07bc5031f1203aa07ac377200626b44848f8905ba27d42a786250a46147c4e9830713d103ce1a48fae80af18341ed86330cda015c0608ee481e31c2c48940ef8c5207341284047808e0c3a057c843015d003e76a800f16d50146028813481db11fc04640e9910e1e0c1be403988be00e2067c33b1435023e5f1808f019d039e23f869f09b6165401d84cd05662172072c20b095d038e307804081c339ec8178df7057d000e2a6868b0005023e047803c81bb18c406e8f9480670cfc0198340800300040be40938002024a06fc0010f2d0376000836281b3000409340d780020932011c00100450356000815081a7000420c40cd80021cb2064c0010e29026e000809a818f00042bb40c5800213c2061c0010781030600089fe817b000428840b98002365205ac001075502ce00080e28163000413140af80023ef2056c00111e102ae000896a8153000450740a3800208a2050c0011431027e0008832813b000424340998002115a04bc00106a102560008aa2811b0004361408b80021672044c0010139021e000886a810b000480340838002096a040c0011c2501f600087aa80f700047024079800236ba03bc00108dd01d600083e480e700046d6407180022efa037c0011a4d01ae000838c80cb0004181405780023e3202ac00115cd014e00082d680a3000475c404f80023b2a025c00105590126000877e808f00046ea40458002130a021c001096901060008dc0807b00042fa403b80021a0201cc60d1dbd00de315868f12e500d630787490e4a2f4a019c60f040a09dc12485b6806300040a58ba10ad500b600086d506062b9a00bce030cb900460d780c90ad1003e00082d08017000425540098fc20762002c25701ed000e34c87848003002400585510aa60044000885b10ce164c43040018012012c005817500020db400286750b0e072c256800f0022154c2a8806f002e164408b83ef000601340c9801f0329005e02d804d009600540008553006202a428983fd157e2b342b98860802300240248003001605d4026804b000a00041b68b3317d604ec00883ef0b22045c2d140118012002c33a80050b0e072c256800f02ea016c00a800101522b5c01a83fd1095003e0058175009a0ea40248003009600f4002800100662cc45bf8be917ee04ec0f3835b0ae6049438b400980120014000836d0022164400b8ef7005a150401c800e802300442a0802c80230014000836d001216440088a5f002e3bdc0058177006e001425680030eba2d3441584bb166500de00587e70021005e0028036801300140168009006e005c01d8541008100d6005817f0069010600580010086003c1fe8035803e2b1200bc009005a004400b83a5008600d429f817f15a1005e00280370b1e002c2f185db1dee235c10f8081015e38ac0e8865704b2112c4244009805a001401b8017001200143ae800100762b5c1fe854112c1) (ReplayFast.packedGroup 6 0x204c14e805305be023c43c8007001a028c056810305c6196413483cd00c211b4014806d0b8e0dec7a6400d90b2148c0768a1b06e20074409865d0d9e11fc02988790c16023c170833b01ba1a94006801b06ca133426c84dd07060082006c8590a4603b450d8371003a204c32e80110d9e11fc02988790c16023c170833b01ba1a941f680230cb2152c13d800d0e5d008e29186cf096601540f0827d00431f340d6805911fe24441db88fa803b009415183ed02ba0d3a00bc021055621e2000c8590efa003c367852d002e0134263804507260e5425b84c900460084003801d0002077a00ec00f10b21df400b86cf008a0e54305843d007a013400e402388fe159c0258878803b1b3c04c829d01ca033a00bc52d001e11fc36780170076022c02186ad09960d4c011801103be158421d8690802f19cc00b8021000e00440c7801c8003182c367835300021582010c643004603f200ec0330a5a19cc00b80070926245200bc47f0d9e136c266800b10f100567c486dd0c22185c00e80150d9e005c34f8450802f005c005887908a1007600a86e109b6096400f89a31b1e269a00ac6e101da1a940078015148e2dc400e84db0f32007c07e83a0803b31fc00b82e115590056352801c801f003c35280ed002a1b8418a801d87761b7200ac00f01da0a7c23f86a500ca14b40408523002a286c72d846b0042001c17f8a730039008650d85230d4a11fc367901b10f201a436f8047101e364c2ec858916b5005623f800f0d4a01946e280ed0a5a020436783151bce0dc41408d3d203621e4023800b07923bea007c8590d9e14d400a80210ce60a8414f800f06360cdc18a86db004e00b404b80bf0e7d00b618d829f08a202d41c780d4804f11fc26d857510f21cfc005803d08821332007c021053e0a841498673002a216429a808108fe1b3c01684db0aea286c01383570c720cb410a8029055e0e541bd84cd01623bcc00740278aea1cfc50d80810d9e19043d78027203621e40348b9b16b500b60108293000e16fc008402788fe18446a58e1b093601fc39f4021802a216429a808108fe1b3c01d808b00861aa42658df10d9e0cd436d801f05fe00e43978439086610ec04b803d06ae3ffc32e8561004e23f40e6890c802b1b3c0bc87b1002a022c003848900a1005600a86e0802f11fc05d4015802e005401082a102f211fc016885f096e1f2a00bca47053e0a8433988590a6a11fc5b8801700520e54370802d853e0a8442c85350d9e0c6c073804108a1005e02f805b00ba00b423e4011802e254401b8935051a00444bd85c50a061bcc4a88983107e1cca01cc01712a200dc49a828d002225ec01c80db130620fc2818732806f00443678f9d006e01446bf80c705e6013c24a8db080a3005c4a8891f040200444bd8039148e260c41f86e712c1013e14886a11afe207405780a105d6226c3fa8751034216d42e8899102260bd201bc0171f3a247c008890912a200be4bd894102420a3c34c87c7059a1e4200bc01700a224d200bc011121225ec00b8039009e1e2c4cb820f005e25046e886fd0f0e2644414860b05ba01d401b4051802e00e4027878b14761412027c0171252013c19a8ff0809f005c01c8dc5123e07fc0178941126a0a2c27580e9131e263434e85ab0c22224a017c01700720a6404240178022013c4cb80f3009e265c008897b121225040908017005e0d2c6a18de705fe23b4674402f9282005c4fc8a4712c200446e2891f0c0e260c1eb804f132e1b2c48486cf0cba391c4c786371c7e1a8c29880511f361b3c3058a1b1476000405482ce802f00444bd89090242291c4b08dc5123e181c4c183d7009e265c23c86cb0d9e1a6c3c580af002e07fc723898f05ba2644140802f0c462c8435d87290ff2163c38d88050bde191c1fd8a38809f00443728532802300444cb90030022141443c86cf08fe1a7c80d858f09b600444cb82dd131e002c36440118a5214b44b78a4712c20f4c07682890d4a260c00886431f12286c3dc80fd0a060c5449a883f10ea2542008c98312de00cc3678991106211ac310804f002e05a441f8d011a1a002c008404f816e10c43db87bb1b021c74189825312a2371448f40418d9e182c03e40398082256c6bc8990806700cc01c82668083007c7f8403980c6010401c80330c86242435385290a5600bc4ee862100de274c16d85f9009e204c35d89b70b1e191c40388050ede175477a89c51ebe26b2027c041007224240038481009d01be031852100830104037883f138a27a401c890900c6204c4db80871d5501be019826700720d240408fae807300cc13380330c86242401c89fb0126271438789f91b8a1e2c4d689b70502026c4f4806f0d96187c3328470813700cc3118643121214ac29089dd08d60b6c4e983d3172a2e4430e4093807227ec4df80330c860c24366870f13f21a6c04985290a5614844f2802f13ba0b6c4e986990d7618841e985f90b1e09e44fa86371c7e16ac1a789f30a9a026c2fd89ac813718643d784f70db9024e184890913d220fc66180878f2a1c6c518806f948e274a031c03913f50106133803280731c24019c033135a03d44fe86d113ee242443b80230d361eb44f98039143627ec0318041137e206440989c5136e3f244dd80af0a0101064fb8909004600e450d89fb00c6279407a89fd10ee))) (q (q (ReplayFast.packedGroup 5 0x5c05082eb036a044a010c0150d0e080c0198935051a0c2c106879313061dec2958cf712dd007e4cb801d8dea005200dc1c7039a00ac4c740018066065c000401580222652000c001002a245200cce6d1d761b44307800500ee007c055400f88fe21e40188594800300cc078803300021a6c01140018066116c48780250066116c487860b004e37a44838a47120218c43778a1b0282000448288090fae38f423c85310d961b4406e890b00420b74057890d0d2a0074014803b0906124424284990456003c3288e21075a00642a38549019612c44298d39070e072447a400f80ce03541f98317001e006c19d4029851203f40cd88fa803b372c35e8669003a0b8a013c45b1f12243a012c00d00471c44488402192221c44019400f801e039200fc00f00690076007803e8037003c309400d801e1eb2004c00f07d500160028631001a117c00483170dd601cc032847f0a610026002800906e2004c51d86311b4e07c4010897b0e162602006c29301da001430686310da2003418b81f10079003651d80050c1a18c432c83331b4e1b44009860d03e2025401e80cd01060072004c013003d001600782930c1a18c43688005001a002200cc5470a9233d2002c00f0c620a4c30686d1000a0036352809d011a1d4c245807702cd001600786310cda183432a8659079a11a400686d1000a1ee471f8de5102e19c4749857d00323e5c15d838b0eed001614986d1000a1bac01d4019801e0f34149860d05820afc0fb863b0982171c61587d1022a06e401480bd00ee08541f04005801e18c4336860d0caa19641e68469001a369c3ac8004801b003c14986d10d36019430980430eb214c2004c00f05263d643188da70c1a002434d801900ca07c40d287590035002600782931eb218c46d3860d00463ac4736832f001239ec07085f31bee003415f81f304fe1304327863b0ca5008e011800f0da218c4306876100ee1bac05540238c62205c6f287b90ce238fc00982931eb2369c368809117a63b9419482930c1a037c00780e11cf60dfc6fb83a305820aec29e40218da218c4306803d012a038c51d84ad019a036400e84ad0cda1234298401d862e39ec0998236800b1834368853103e219b4061806b012a08540028317014e38fc06f40058da201ac10980051f860f0c318807b0cda183400e86a300ae037a00ec2930da2231c00680e080371b4434d802b0a62019c46380c2802f0224160400f9426003a00ac6ff0065003e41c818f10a900362d48310800f183c2dc8efd00e209dc46188a3079a2052000c0150a46003c42c847f0d9e182c3be80010a6a03b450d837101ba005c19d801d0c0a) (ReplayFast.packedGroup 3 0x344a0898d003615342fe86870006001400c8961123e07fc12a896f0a5614b44c1860312f5000e010800d131a005c4a8881912821a6c0098631126a0a2c074891f01c6000c4c184fd09ee002418a80488007005c4a880211032250449a800d131a0a2c074891f0c1e00cc36a8631049e082406b801b0d36004c008800312f614b44b780b7011611fc05981a9190900863788014802f007c00b80330a5214b44c188ad12dd005e00a836112f6080c00a8309049e00443788013001a0d3c4c68017126a00841858fc90d2a1e4c48f898f0ef6183c10d88851dbe18b421a896e802f1a6c36882911afe0bcc1d78737015e)) (q (ReplayFast.packedGroup 2 0xcc184815902d20d0459f8d1119fa341c130800b0309002600f80150da6000c32e800900f201c437882770c1e18d400988c3069a16e477e88a3079a371a004c033000a2544001865d123e00840098529069a00ba002c0030cba005400f834b00261bc2001c01f002e254401980150d8e18c401088190d36) (q (ReplayFast.packedGroup 1 0xe00a86f1000619740028277040a183c0048635003a265c36880130d360d340038efd01aa003c2984005801600144a8400b802200244c180030cba) (ReplayFast.packedGroup 0 0x14000818f000500160c480008007000c4c8801103dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29931 : (runProg 6 (evenMask 217) (s29931,get4 s29931 0) p29931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h16 h32 h64 h78 h79 h96 h106 h111 h112 h122
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u31 := (R u64 (R u32 (R u16 Z1616 16) 32) 64)
  have u30 := (R u64 (R u32 (R u16 Z1622 16) 32) 64)
  have u28 := (R u64 (R u32 (R u16 Z1625 16) 32) 64)
  have u24 := (R u64 (R u32 (R u16 Z1626 16) 32) 64)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29931 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3809,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1032 53),(R Z5043 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1948,(R Z6737 u28 28),Z1948,Z1948⟩,(R u53 Z2760 53)⟩,⟨⟨(R u1 Z188 1),Z4134,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R Z1230 u96 96),Z5837,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6957,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z427 65),(R (R Z4739 u78 78) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1443 u96 96),Z6106,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2346,(R Z7337 u24 24),Z2346,Z2346⟩,(R u64 Z3275 64)⟩,⟨⟨(R u16 Z706 16),(R Z4874 u78 78),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u106 Z1755 106),Z6442,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2649,Z3566⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5294 u112 112),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1972,Z6775,Z1972,Z1972⟩,(R u53 Z2809 53)⟩,⟨⟨Z258,(R Z4344 u112 112),Z258,Z258⟩,⟨(R u121 Z1280 121),Z5855,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2180 106),Z7063,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 Z3029 121)⟩,⟨⟨Z512,(R Z4762 u78 78),Z512,Z512⟩,⟨Z1484,(R Z6185 u24 24),Z1484,Z1484⟩,⟨Z2382,(R Z7490 u28 28),Z2382,Z2382⟩,Z3351⟩,⟨⟨(R u65 Z840 65),(R Z4895 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,(R (R Z6496 u28 28) u30 30),Z1815,Z1815⟩,Z2678,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3988 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1122,Z5521,Z1122,Z1122⟩,⟨(R u111 Z2020 111),(R Z6835 u28 28),(R u111 Z2020 111),(R u111 Z2020 111)⟩,(R u117 Z2848 117)⟩,⟨⟨Z311,Z4548,Z311,Z311⟩,⟨(R Z1337 u122 122),(R Z5982 u24 24),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2225,(R Z7135 u30 30),Z2225,Z2225⟩,(R Z3102 u122 122)⟩,⟨⟨(R u4 Z561 4),(R (R Z4806 u78 78) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6260 u31 31),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u64 (R u16 Z2470 16) 64),(R (R Z7639 u24 24) u28 28),(R u64 (R u16 Z2470 16) 64),(R u64 (R u16 Z2470 16) 64)⟩,Z3412⟩,⟨⟨Z914,(R Z4962 u79 79),Z914,Z914⟩,⟨(R u68 Z1853 68),(R Z6550 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2713,Z3691⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4032 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1163,Z5693,Z1163,Z1163⟩,⟨Z2060,(R Z6891 u30 30),Z2060,Z2060⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z366 68),(R Z4668 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1379,Z6050,Z1379,Z1379⟩,⟨Z2278,(R (R Z7229 u24 24) u31 31),Z2278,Z2278⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z644,(R (R Z4842 u78 78) u112 112),Z644,Z644⟩,⟨(R u65 Z1689 65),Z6378,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,(R (R Z7691 u28 28) u30 30),Z2582,Z2582⟩,Z3475⟩,⟨⟨Z969,(R Z5008 u79 79),Z969,Z969⟩,⟨(R u117 Z1907 117),Z6630,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2741 117),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1058 117),(R Z5052 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,Z6742,Z1957,Z1957⟩,(R u117 Z2780 117)⟩,⟨⟨(R u65 Z208 65),Z4194,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1235,(R Z5841 u112 112),Z1235,Z1235⟩,⟨(R u121 Z2123 121),(R Z6976 u24 24),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z436,(R (R (R Z4744 u78 78) u79 79) u112 112),Z436,Z436⟩,⟨Z1447,(R Z6126 u28 28),Z1447,Z1447⟩,⟨Z2352,(R (R Z7344 u28 28) u31 31),Z2352,Z2352⟩,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R Z4880 u78 78),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨Z1782,(R (R Z6456 u24 24) u30 30),Z1782,Z1782⟩,Z2661,Z3577⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,Z5388,Z1107,Z1107⟩,⟨Z1976,(R Z6806 u24 24),Z1976,Z1976⟩,(R u53 Z2819 53)⟩,⟨⟨(R Z276 u78 78),(R Z4394 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5866,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z7086 u31 31),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u121 Z3039 121)⟩,⟨⟨Z522,(R (R Z4777 u78 78) u112 112),Z522,Z522⟩,⟨Z1495,Z6202,Z1495,Z1495⟩,⟨(R u111 Z2439 111),(R (R Z7512 u28 28) u30 30),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3357⟩,⟨⟨(R u65 Z851 65),(R Z4901 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),(R Z6508 u28 28),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2693,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4002 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1126,(R Z5559 u112 112),Z1126,Z1126⟩,⟨Z2026,(R Z6842 u30 30),Z2026,Z2026⟩,Z2892⟩,⟨⟨(R Z329 u79 79),(R Z4596 u112 112),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1341,(R Z5996 u31 31),Z1341,Z1341⟩,⟨(R u111 Z2233 111),Z7154,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z581 68),(R Z4810 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1592,Z6274,Z1592,Z1592⟩,⟨(R u64 (R u16 Z2474 16) 64),(R (R Z7646 u24 24) u30 30),(R u64 (R u16 Z2474 16) 64),(R u64 (R u16 Z2474 16) 64)⟩,Z3420⟩,⟨⟨Z926,(R Z4975 u79 79),Z926,Z926⟩,⟨(R u68 Z1860 68),(R Z6564 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2717,Z3721⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4044 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1172,Z5699,Z1172,Z1172⟩,⟨Z2072,(R Z6908 u31 31),Z2072,Z2072⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z379 68),Z4676,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1390,(R Z6062 u30 30),Z1390,Z1390⟩,⟨Z2295,(R (R Z7239 u28 28) u31 31),Z2295,Z2295⟩,(R u111 Z3254 111)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4846 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u65 Z1703 65),(R Z6402 u24 24),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u122 122),(R (R Z7733 u30 30) u31 31),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3505⟩,⟨⟨(R u4 Z986 4),(R (R Z5029 u79 79) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),Z6638,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2745 117),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1065 117),(R Z5165 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1963,Z6748,Z1963,Z1963⟩,(R u117 Z2784 117)⟩,⟨⟨(R u65 Z218 65),Z4248,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1265 121),(R Z5846 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 Z2163 106),Z7037,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z464 u42 42),(R (R Z4748 u78 78) u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1472 u30 30),Z6142,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2362,(R (R Z7353 u30 30) u31 31),Z2362,Z2362⟩,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R (R Z4885 u78 78) u112 112),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1790,(R Z6469 u24 24),Z1790,Z1790⟩,Z2667,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3950,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,Z5417,Z1114,Z1114⟩,⟨(R Z2001 u47 47),(R Z6821 u24 24),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u117 Z2834 117)⟩,⟨⟨Z281,(R Z4488 u112 112),Z281,Z281⟩,⟨Z1319,Z5872,Z1319,Z1319⟩,⟨(R Z2210 u47 47),(R Z7112 u24 24),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u64 Z3069 64)⟩,⟨⟨Z543,(R Z4787 u78 78),Z543,Z543⟩,⟨Z1499,Z6218,Z1499,Z1499⟩,⟨(R (R u111 (R Z2449 u79 79) 111) u112 112),(R Z7580 u28 28),(R (R u111 (R Z2449 u79 79) 111) u112 112),(R (R u111 (R Z2449 u79 79) 111) u112 112)⟩,Z3375⟩,⟨⟨Z882,(R Z4917 u79 79),Z882,Z882⟩,⟨(R u4 Z1831 4),(R Z6518 u28 28),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2699,Z3671⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4022 u78 78) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z5680 u112 112),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2038,(R Z6848 u31 31),Z2038,Z2038⟩,Z2904⟩,⟨⟨Z334,(R Z4624 u112 112),Z334,Z334⟩,⟨Z1370,Z6006,Z1370,Z1370⟩,⟨(R Z2264 u42 42),(R Z7178 u30 30),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z599,(R (R Z4819 u78 78) u112 112),Z599,Z599⟩,⟨(R Z1601 u96 96),(R Z6354 u24 24),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7661 u24 24),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3427⟩,⟨⟨Z940,(R Z4994 u79 79),Z940,Z940⟩,⟨Z1871,(R Z6582 u31 31),Z1871,Z1871⟩,(R u53 Z2729 53),Z3729⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4068 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1181,(R Z5800 u112 112),Z1181,Z1181⟩,⟨(R Z2080 u112 112),(R Z6920 u24 24),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z392 1),Z4708,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1422,Z6070,Z1422,Z1422⟩,⟨Z2320,(R Z7261 u31 31),Z2320,Z2320⟩,(R u64 Z3265 64)⟩,⟨⟨(R u16 Z653 16),(R Z4853 u78 78),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1735,(R Z6412 u30 30),Z1735,Z1735⟩,⟨Z2622,(R Z7757 u30 30),Z2622,Z2622⟩,Z3531⟩,⟨⟨(R u68 Z1006 68),(R Z5035 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1925,Z6666,Z1925,Z1925⟩,(R u117 Z2750 117),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R Z5177 u112 112),Z1076,Z1076⟩,⟨Z1968,(R Z6769 u30 30),Z1968,Z1968⟩,(R u117 Z2788 117)⟩,⟨⟨Z249,Z4294,Z249,Z249⟩,⟨(R u121 Z1274 121),(R Z5850 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2169 106),(R Z7057 u28 28),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u106 Z476 106),(R Z4754 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1476,Z6162,Z1476,Z1476⟩,⟨(R Z2370 u42 42),(R Z7364 u31 31),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3331⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4889 u78 78),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1805,(R Z6478 u24 24),Z1805,Z1805⟩,Z2671,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3976 u78 78) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1118,(R Z5490 u112 112),Z1118,Z1118⟩,⟨(R u111 Z2011 111),(R (R Z6829 u28 28) u30 30),(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u117 Z2844 117)⟩,⟨⟨Z302,Z4510,Z302,Z302⟩,⟨Z1326,Z5962,Z1326,Z1326⟩,⟨(R u111 Z2221 111),(R Z7123 u28 28),(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3098⟩,⟨⟨(R u4 Z548 4),(R Z4799 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1544,(R Z6246 u24 24),Z1544,Z1544⟩,⟨(R u111 (R Z2453 u79 79) 111),Z7618,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3384⟩,⟨⟨Z899,(R Z4934 u79 79),Z899,Z899⟩,⟨(R u4 Z1837 4),(R Z6542 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2706,Z3683⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4027 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1157,(R Z5688 u112 112),Z1157,Z1157⟩,⟨Z2053,Z6869,Z2053,Z2053⟩,(R Z2909 u128 128)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4652 u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1375,Z6030,Z1375,Z1375⟩,⟨(R u106 Z2270 106),Z7184,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3183 u30 30)⟩,⟨⟨Z615,(R Z4823 u78 78),Z615,Z615⟩,⟨Z1659,(R Z6366 u31 31),Z1659,Z1659⟩,⟨Z2560,(R Z7674 u24 24),Z2560,Z2560⟩,Z3469⟩,⟨⟨Z964,(R Z5000 u79 79),Z964,Z964⟩,⟨(R u53 Z1885 53),Z6606,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2737 117),Z3738⟩⟩,⟨⟨⟨Z175,(R Z4102 u79 79),Z175,Z175⟩,⟨Z1218,(R Z5819 u112 112),Z1218,Z1218⟩,⟨(R u57 Z2095 57),Z6924,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4734 u78 78) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1435,Z6084,Z1435,Z1435⟩,⟨(R u111 Z2325 111),(R Z7321 u28 28),(R u111 Z2325 111),(R u111 Z2325 111)⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z659,(R Z4857 u78 78),Z659,Z659⟩,⟨Z1744,Z6422,Z1744,Z1744⟩,Z2639,Z3539⟩,⟨⟨(R u68 Z1013 68),(R (R Z5039 u79 79) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,Z6715,Z1937,Z1937⟩,(R u53 Z2756 53),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),(R Z5047 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1952,(R Z6738 u30 30),Z1952,Z1952⟩,(R u53 Z2761 53)⟩,⟨⟨(R u65 Z202 65),(R Z4162 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1232 u96 96),(R Z5838 u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6960 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4740 u78 78) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1444,Z6114,Z1444,Z1444⟩,⟨Z2348,(R Z7339 u24 24),Z2348,Z2348⟩,(R u64 Z3276 64)⟩,⟨⟨(R u16 Z707 16),(R (R Z4876 u78 78) u112 112),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1761,(R (R Z6450 u24 24) u28 28),Z1761,Z1761⟩,Z2658,Z3568⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,(R Z5296 u112 112),Z1103,Z1103⟩,⟨Z1973,Z6777,Z1973,Z1973⟩,(R u53 Z2810 53)⟩,⟨⟨Z264,Z4364,Z264,Z264⟩,⟨Z1282,Z5860,Z1282,Z1282⟩,⟨(R (R u106 Z2183 106) u122 122),Z7064,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u121 Z3036 121)⟩,⟨⟨Z514,(R Z4764 u78 78),Z514,Z514⟩,⟨Z1485,(R Z6190 u28 28),Z1485,Z1485⟩,⟨(R u106 Z2391 106),(R Z7492 u31 31),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3352⟩,⟨⟨(R u65 Z843 65),(R Z4898 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,(R (R Z6498 u28 28) u31 31),Z1816,Z1816⟩,Z2681,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3990 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1123,(R Z5525 u112 112),Z1123,Z1123⟩,⟨(R u111 Z2021 111),(R Z6837 u28 28),(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z2859⟩,⟨⟨Z317,Z4550,Z317,Z317⟩,⟨(R Z1338 u122 122),(R Z5986 u28 28),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u111 Z2226 111),(R Z7137 u31 31),(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4807 u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R Z1551 u78 78),Z6262,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u64 Z2471 64),(R (R (R Z7643 u24 24) u30 30) u31 31),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3413⟩,⟨⟨Z915,(R Z4963 u79 79),Z915,Z915⟩,⟨(R u68 Z1854 68),(R Z6552 u30 30),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2714,Z3692⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4035 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1165,Z5694,Z1165,Z1165⟩,⟨Z2062,Z6904,Z2062,Z2062⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z367 68),(R Z4670 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1384,(R Z6054 u24 24),Z1384,Z1384⟩,⟨(R u106 Z2282 106),(R Z7232 u24 24),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3208 u128 128)⟩,⟨⟨Z645,(R Z4843 u78 78),Z645,Z645⟩,⟨(R u65 Z1692 65),Z6382,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,(R (R Z7692 u28 28) u30 30),Z2598,Z2598⟩,Z3489⟩,⟨⟨Z970,(R Z5009 u79 79),Z970,Z970⟩,⟨(R u117 Z1909 117),Z6632,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2742 117),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1059 117),(R Z5054 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1959,Z6743,Z1959,Z1959⟩,(R u117 Z2781 117)⟩,⟨⟨(R u65 Z212 65),(R Z4226 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),(R Z5842 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R (R Z6982 u28 28) u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2955 57)⟩,⟨⟨Z440,(R (R Z4745 u78 78) u79 79),Z440,Z440⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z6130 u30 30),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2356,(R Z7345 u28 28),Z2356,Z2356⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R u16 Z762 16),(R Z4881 u78 78),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1787,(R (R Z6460 u24 24) u31 31),Z1787,Z1787⟩,Z2663,Z3579⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨Z1108,(R Z5390 u112 112),Z1108,Z1108⟩,⟨Z1977,(R Z6807 u28 28),Z1977,Z1977⟩,(R u53 Z2820 53)⟩,⟨⟨Z277,(R Z4396 u112 112),Z277,Z277⟩,⟨Z1315,Z5868,Z1315,Z1315⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z7095 u24 24),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R u121 Z3040 121)⟩,⟨⟨Z535,(R Z4778 u78 78),Z535,Z535⟩,⟨Z1496,Z6206,Z1496,Z1496⟩,⟨(R u111 Z2441 111),(R Z7515 u28 28),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3359⟩,⟨⟨Z859,(R Z4902 u78 78),Z859,Z859⟩,⟨(R u4 Z1825 4),(R Z6510 u28 28),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2694,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4004 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1127,(R Z5567 u112 112),Z1127,Z1127⟩,⟨Z2030,(R Z6843 u30 30),Z2030,Z2030⟩,Z2895⟩,⟨⟨Z330,Z4616,Z330,Z330⟩,⟨(R (R Z1363 u28 28) u31 31),Z5998,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u111 Z2234 111),Z7158,(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z586 68),(R Z4812 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1594,Z6278,Z1594,Z1594⟩,⟨Z2507,(R (R Z7647 u24 24) u30 30),Z2507,Z2507⟩,Z3422⟩,⟨⟨Z930,(R Z4976 u79 79),Z930,Z930⟩,⟨(R u68 Z1862 68),(R Z6570 u31 31),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2718,Z3725⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4046 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1177,(R Z5732 u112 112),Z1177,Z1177⟩,⟨(R Z2077 u112 112),Z6909,(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z384 u80 80),Z4690,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1391,(R Z6064 u30 30),Z1391,Z1391⟩,⟨(R Z2316 u47 47),(R Z7250 u30 30),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u111 Z3256 111)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4847 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1706,(R Z6406 u28 28),Z1706,Z1706⟩,⟨(R Z2610 u122 122),(R (R Z7737 u30 30) u31 31),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3506⟩,⟨⟨(R u68 Z999 68),(R Z5032 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),Z6646,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2747 117),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),(R Z5172 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,(R Z6753 u28 28),Z1965,Z1965⟩,(R u117 Z2785 117)⟩,⟨⟨(R u65 Z219 65),Z4250,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1268 121),(R Z5847 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2164 106),(R Z7041 u24 24),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z466 u42 42),(R (R Z4749 u78 78) u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1473 u31 31),Z6146,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2363,(R Z7355 u30 30),Z2363,Z2363⟩,(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨(R u16 Z771 16),(R (R Z4886 u78 78) u112 112),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1796,(R Z6470 u24 24),Z1796,Z1796⟩,Z2668,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3954,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1115,Z5462,Z1115,Z1115⟩,⟨(R u111 Z2005 111),(R Z6823 u24 24),(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R u117 Z2835 117)⟩,⟨⟨Z289,Z4492,Z289,Z289⟩,⟨Z1320,Z5954,Z1320,Z1320⟩,⟨(R Z2212 u47 47),(R Z7114 u24 24),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3086⟩,⟨⟨(R Z544 u79 79),(R Z4791 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1531,Z6226,Z1531,Z1531⟩,⟨(R (R u111 (R Z2450 u79 79) 111) u112 112),(R Z7586 u28 28),(R (R u111 (R Z2450 u79 79) 111) u112 112),(R (R u111 (R Z2450 u79 79) 111) u112 112)⟩,Z3376⟩,⟨⟨Z885,(R Z4918 u79 79),Z885,Z885⟩,⟨(R u4 Z1833 4),(R Z6526 u28 28),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2701,Z3674⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4023 u78 78) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5683,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2042,(R Z6852 u31 31),Z2042,Z2042⟩,(R Z2906 u128 128)⟩,⟨⟨(R u4 Z335 4),Z4644,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1372,Z6010,Z1372,Z1372⟩,⟨(R Z2266 u42 42),(R Z7179 u31 31),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z602,(R Z4820 u78 78),Z602,Z602⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6358 u28 28),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7663 u24 24),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3430⟩,⟨⟨Z941,(R (R Z4995 u79 79) u112 112),Z941,Z941⟩,⟨(R u53 Z1874 53),(R Z6584 u31 31),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2731 53),Z3732⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4092 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1209,(R Z5801 u112 112),Z1209,Z1209⟩,⟨(R Z2081 u112 112),(R Z6921 u28 28),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z396 1),Z4730,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1424,Z6074,Z1424,Z1424⟩,⟨(R Z2321 u47 47),(R Z7263 u31 31),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u16 Z654 16),(R Z4854 u78 78),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1736 u42 42),(R Z6414 u31 31),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2623,(R Z7764 u30 30),Z2623,Z2623⟩,Z3534⟩,⟨⟨(R u68 Z1008 68),(R (R Z5036 u79 79) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1929,Z6674,Z1929,Z1929⟩,(R u117 Z2751 117),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,Z5185,Z1082,Z1082⟩,⟨Z1969,(R Z6770 u31 31),Z1969,Z1969⟩,(R u117 Z2789 117)⟩,⟨⟨Z250,Z4308,Z250,Z250⟩,⟨(R u121 Z1276 121),(R Z5851 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2173 106),(R Z7058 u30 30),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u106 Z482 106),(R Z4756 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1478,Z6170,Z1478,Z1478⟩,⟨(R Z2374 u42 42),(R Z7368 u31 31),(R Z2374 u42 42),(R Z2374 u42 42)⟩,Z3337⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z4890 u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1808,(R Z6480 u24 24),Z1808,Z1808⟩,Z2672,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1119,(R Z5492 u112 112),Z1119,Z1119⟩,⟨(R u111 Z2012 111),(R (R Z6830 u28 28) u31 31),(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u117 Z2845 117)⟩,⟨⟨Z303,Z4520,Z303,Z303⟩,⟨Z1328,Z5966,Z1328,Z1328⟩,⟨(R u111 Z2222 111),(R Z7124 u28 28),(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4801 u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6250 u28 28),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u16 Z2467 16),(R (R (R Z7633 u24 24) u28 28) u30 30),(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3385⟩,⟨⟨Z908,(R (R Z4945 u79 79) u112 112),Z908,Z908⟩,⟨(R u4 Z1838 4),(R Z6544 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2707,Z3688⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4028 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1158,(R Z5689 u112 112),Z1158,Z1158⟩,⟨Z2055,Z6884,Z2055,Z2055⟩,(R Z2910 u128 128)⟩,⟨⟨(R u4 Z347 4),(R Z4654 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1376,Z6034,Z1376,Z1376⟩,⟨(R u106 Z2271 106),Z7213,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3204⟩,⟨⟨Z620,(R Z4824 u78 78),Z620,Z620⟩,⟨(R u1 Z1663 1),(R Z6368 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2573,(R Z7676 u24 24),Z2573,Z2573⟩,Z3470⟩,⟨⟨Z966,(R Z5001 u79 79),Z966,Z966⟩,⟨(R u117 Z1900 117),Z6610,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2738 117),Z3739⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4114 u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1221,(R Z5821 u112 112),Z1221,Z1221⟩,⟨(R u57 Z2097 57),Z6926,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4735 u78 78) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1436,Z6086,Z1436,Z1436⟩,⟨(R u111 Z2334 111),(R (R Z7332 u24 24) u28 28),(R u111 Z2334 111),(R u111 Z2334 111)⟩,(R u64 Z3272 64)⟩,⟨⟨(R u16 Z663 16),(R (R Z4869 u78 78) u112 112),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u106 Z1746 106),Z6426,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2645,Z3540⟩,⟨⟨(R u68 Z1015 68),(R (R Z5040 u79 79) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1939,Z6725,Z1939,Z1939⟩,(R u53 Z2757 53),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3826,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),(R Z5048 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,(R Z6739 u31 31),Z1954,Z1954⟩,(R u53 Z2762 53)⟩,⟨⟨(R u65 Z206 65),Z4170,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1233 u96 96),(R Z5839 u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6961 u30 30),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4742 u78 78) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1445 u96 96),Z6118,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2350,(R Z7341 u24 24),Z2350,Z2350⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨(R u16 Z710 16),(R Z4877 u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1765,(R (R Z6453 u24 24) u30 30),Z1765,Z1765⟩,Z2659,Z3574⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1104,(R Z5297 u112 112),Z1104,Z1104⟩,⟨Z1974,(R Z6797 u31 31),Z1974,Z1974⟩,(R u53 Z2817 53)⟩,⟨⟨Z270,Z4366,Z270,Z270⟩,⟨Z1288,Z5862,Z1288,Z1288⟩,⟨(R (R u106 Z2185 106) u122 122),Z7066,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R u121 Z3037 121)⟩,⟨⟨Z515,(R Z4765 u78 78),Z515,Z515⟩,⟨Z1487,(R Z6194 u30 30),Z1487,Z1487⟩,⟨(R (R Z2398 u78 78) u112 112),Z7495,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3353⟩,⟨⟨(R u65 Z845 65),(R Z4899 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,(R Z6502 u28 28),Z1817,Z1817⟩,Z2691,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3994 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1124,(R Z5535 u112 112),Z1124,Z1124⟩,⟨Z2022,(R (R Z6839 u30 30) u31 31),Z2022,Z2022⟩,(R u64 Z2876 64)⟩,⟨⟨Z323,Z4552,Z323,Z323⟩,⟨(R Z1339 u122 122),(R Z5990 u30 30),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u111 Z2228 111),(R Z7141 u31 31),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3105⟩,⟨⟨(R u68 Z574 68),(R Z4808 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6266,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u16 Z2472 16),(R (R Z7644 u24 24) u30 30),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3415⟩,⟨⟨Z916,(R (R Z4972 u79 79) u112 112),Z916,Z916⟩,⟨(R u68 Z1857 68),(R Z6554 u30 30),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2715,Z3696⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4039 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1166,Z5695,Z1166,Z1166⟩,⟨Z2066,(R Z6905 u24 24),Z2066,Z2066⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z372 68),(R Z4672 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1388,(R Z6058 u28 28),Z1388,Z1388⟩,⟨(R u106 Z2284 106),(R Z7236 u24 24),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3211⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4844 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),Z6386,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,(R (R Z7693 u28 28) u30 30),Z2602,Z2602⟩,Z3498⟩,⟨⟨(R u4 Z973 4),(R (R Z5022 u79 79) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1911 117),Z6634,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2743 117),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),Z5146,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1961,Z6744,Z1961,Z1961⟩,(R u117 Z2782 117)⟩,⟨⟨(R u65 Z213 65),(R Z4228 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R Z5843 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),(R Z7005 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3003 57)⟩,⟨⟨Z461,(R (R Z4746 u78 78) u79 79),Z461,Z461⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z6136 u31 31),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2357,(R Z7347 u28 28),Z2357,Z2357⟩,(R u64 Z3281 64)⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R (R Z4883 u78 78) u112 112),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1788,(R Z6462 u24 24),Z1788,Z1788⟩,Z2665,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3885,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1110,(R Z5402 u112 112),Z1110,Z1110⟩,⟨Z1984,(R (R Z6818 u24 24) u28 28),Z1984,Z1984⟩,(R u53 Z2822 53)⟩,⟨⟨(R Z279 u78 78),Z4416,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1316,Z5870,Z1316,Z1316⟩,⟨Z2189,(R Z7096 u28 28),Z2189,Z2189⟩,(R u121 Z3041 121)⟩,⟨⟨(R Z540 u79 79),(R Z4781 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1497,Z6210,Z1497,Z1497⟩,⟨(R u111 Z2444 111),(R (R Z7568 u24 24) u30 30),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3372⟩,⟨⟨Z864,(R (R Z4914 u79 79) u112 112),Z864,Z864⟩,⟨(R u4 Z1827 4),(R Z6512 u28 28),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2697,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4016 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1128,(R Z5571 u112 112),Z1128,Z1128⟩,⟨Z2032,(R Z6844 u30 30),Z2032,Z2032⟩,Z2898⟩,⟨⟨(R Z332 u79 79),Z4620,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6002,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2239,(R Z7176 u24 24),Z2239,Z2239⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z587 68),(R Z4814 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1597,Z6286,Z1597,Z1597⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7648 u24 24) u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3424⟩,⟨⟨Z935,(R Z4978 u79 79),Z935,Z935⟩,⟨(R u68 Z1863 68),(R Z6578 u31 31),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2724 53),Z3726⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4054 u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1178,(R Z5734 u112 112),Z1178,Z1178⟩,⟨(R Z2078 u112 112),Z6911,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z2935 121)⟩,⟨⟨Z387,Z4704,Z387,Z387⟩,⟨Z1392,(R Z6066 u31 31),Z1392,Z1392⟩,⟨(R Z2318 u47 47),(R Z7251 u30 30),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u111 Z3257 111)⟩,⟨⟨(R Z650 u78 78),(R Z4851 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1712,(R Z6408 u28 28),Z1712,Z1712⟩,⟨(R Z2611 u122 122),(R Z7750 u30 30),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3527⟩,⟨⟨(R u68 Z1002 68),(R Z5033 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1919,Z6654,Z1919,Z1919⟩,(R u117 Z2748 117),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R Z5173 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,(R Z6767 u24 24),Z1966,Z1966⟩,(R u117 Z2786 117)⟩,⟨⟨Z225,Z4252,Z225,Z225⟩,⟨(R u121 Z1270 121),(R Z5848 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2166 106),(R Z7042 u28 28),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 Z3013 57)⟩,⟨⟨Z469,(R (R Z4750 u78 78) u79 79),Z469,Z469⟩,⟨Z1474,Z6150,Z1474,Z1474⟩,⟨Z2364,(R Z7357 u30 30),Z2364,Z2364⟩,Z3319⟩,⟨⟨(R u16 Z773 16),(R (R Z4887 u78 78) u112 112),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1802,(R Z6471 u24 24),Z1802,Z1802⟩,Z2669,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3973 u78 78) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1116,Z5476,Z1116,Z1116⟩,⟨(R u111 Z2008 111),(R Z6825 u24 24),(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u117 Z2836 117)⟩,⟨⟨Z290,Z4496,Z290,Z290⟩,⟨Z1322,Z5956,Z1322,Z1322⟩,⟨(R u111 Z2216 111),(R Z7116 u24 24),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3087⟩,⟨⟨(R Z545 u79 79),(R (R Z4792 u78 78) u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1533,Z6238,Z1533,Z1533⟩,⟨(R (R u111 (R Z2451 u79 79) 111) u112 112),(R Z7597 u31 31),(R (R u111 (R Z2451 u79 79) 111) u112 112),(R (R u111 (R Z2451 u79 79) 111) u112 112)⟩,Z3380⟩,⟨⟨Z895,(R Z4920 u79 79),Z895,Z895⟩,⟨(R u4 Z1834 4),(R (R Z6536 u30 30) u31 31),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2703,Z3675⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4024 u78 78) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1155 u31 31),Z5685,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2044,(R Z6854 u31 31),Z2044,Z2044⟩,(R Z2907 u128 128)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4646,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1373,Z6014,Z1373,Z1373⟩,⟨Z2267,Z7180,Z2267,Z2267⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z603,(R Z4821 u78 78),Z603,Z603⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6362 u30 30),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7665 u24 24),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3441⟩,⟨⟨Z947,(R Z4998 u79 79),Z947,Z947⟩,⟨(R u53 Z1877 53),(R Z6594 u31 31),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u53 Z2732 53),Z3733⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4094 u79 79) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1211,Z5816,Z1211,Z1211⟩,⟨(R Z2082 u112 112),(R Z6922 u30 30),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z398 1),Z4732,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1429,Z6078,Z1429,Z1429⟩,⟨(R u111 Z2322 111),Z7278,(R u111 Z2322 111),(R u111 Z2322 111)⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R u16 Z656 16),(R Z4855 u78 78),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R Z1738 u42 42),(R Z6416 u31 31),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2634,(R Z7782 u31 31),Z2634,Z2634⟩,Z3536⟩,⟨⟨(R u68 Z1010 68),(R (R Z5037 u79 79) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1931,Z6682,Z1931,Z1931⟩,(R u117 Z2752 117),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5192,Z1095,Z1095⟩,⟨Z1970,Z6773,Z1970,Z1970⟩,Z2805⟩,⟨⟨Z254,Z4310,Z254,Z254⟩,⟨(R u121 Z1277 121),(R Z5852 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2175 106),(R Z7059 u31 31),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z487 u78 78),(R Z4760 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1479,Z6178,Z1479,Z1479⟩,⟨(R u106 Z2379 106),Z7383,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3339⟩,⟨⟨(R u16 Z780 16),(R Z4891 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1813,(R Z6486 u24 24),Z1813,Z1813⟩,Z2675,Z3625⟩⟩,⟨⟨⟨Z88,(R Z3984 u78 78),Z88,Z88⟩,⟨Z1120,(R Z5493 u112 112),Z1120,Z1120⟩,⟨(R u111 Z2014 111),(R Z6833 u28 28),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u117 Z2846 117)⟩,⟨⟨Z306,(R Z4526 u112 112),Z306,Z306⟩,⟨Z1331,Z5974,Z1331,Z1331⟩,⟨Z2223,(R Z7126 u28 28),Z2223,Z2223⟩,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u4 Z555 4),(R Z4802 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1548 u96 96),(R Z6254 u30 30),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u64 Z2468 64),(R (R (R Z7634 u24 24) u28 28) u31 31),(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3386⟩,⟨⟨Z911,(R Z4948 u79 79),Z911,Z911⟩,⟨(R u68 Z1848 68),(R Z6546 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2709,Z3689⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4030 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1160,(R Z5691 u112 112),Z1160,Z1160⟩,⟨Z2056,Z6885,Z2056,Z2056⟩,(R Z2911 u128 128)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4656 u112 112),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1377,Z6038,Z1377,Z1377⟩,⟨(R u106 Z2272 106),Z7220,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z621,(R Z4838 u78 78),Z621,Z621⟩,⟨(R u1 Z1677 1),Z6370,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2576,(R Z7683 u24 24),Z2576,Z2576⟩,Z3471⟩,⟨⟨Z967,(R (R Z5005 u79 79) u112 112),Z967,Z967⟩,⟨(R u117 Z1903 117),Z6614,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2739 117),Z3741⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4116 u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1224,(R Z5822 u112 112),Z1224,Z1224⟩,⟨(R u57 Z2100 57),Z6928,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4736 u78 78) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1441 u96 96),Z6094,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u111 Z2336 111),(R (R Z7333 u24 24) u30 30),(R u111 Z2336 111),(R u111 Z2336 111)⟩,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨(R u16 Z665 16),(R Z4872 u78 78),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R u106 Z1749 106),Z6430,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2647,Z3543⟩,⟨⟨(R u68 Z1016 68),(R (R Z5041 u79 79) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1942,Z6732,Z1942,Z1942⟩,(R u53 Z2758 53),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3827,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R Z5051 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1955,Z6741,Z1955,Z1955⟩,(R u53 Z2763 53)⟩,⟨⟨(R u65 Z207 65),Z4186,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1234 u96 96),(R Z5840 u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2121 121),(R (R Z6972 u24 24) u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4743 u78 78) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1446 u96 96),(R Z6122 u24 24),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2351,(R (R Z7343 u28 28) u30 30),Z2351,Z2351⟩,(R u64 Z3278 64)⟩,⟨⟨Z716,(R Z4879 u78 78),Z716,Z716⟩,⟨Z1773,(R (R Z6454 u24 24) u30 30),Z1773,Z1773⟩,Z2660,Z3575⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z5312,Z1105,Z1105⟩,⟨Z1975,Z6804,Z1975,Z1975⟩,(R u53 Z2818 53)⟩,⟨⟨(R Z275 u78 78),Z4368,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5864,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7085 u30 30),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u121 Z3038 121)⟩,⟨⟨Z517,(R Z4770 u78 78),Z517,Z517⟩,⟨Z1490,(R Z6200 u31 31),Z1490,Z1490⟩,⟨(R u111 Z2438 111),(R (R Z7502 u24 24) u30 30),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3355⟩,⟨⟨(R u65 Z849 65),(R Z4900 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z6506 u28 28),Z1818,Z1818⟩,Z2692,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3996 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,Z5540,Z1125,Z1125⟩,⟨(R u111 Z2023 111),(R Z6841 u30 30),(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R Z2882 u24 24)⟩,⟨⟨(R Z328 u79 79),(R Z4594 u112 112),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1340 u122 122),(R Z5992 u30 30),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u111 Z2232 111),(R Z7143 u31 31),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z580 68),(R Z4809 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1590,Z6270,Z1590,Z1590⟩,⟨(R u64 (R u16 Z2473 16) 64),(R (R Z7645 u24 24) u30 30),(R u64 (R u16 Z2473 16) 64),(R u64 (R u16 Z2473 16) 64)⟩,Z3417⟩,⟨⟨Z917,(R Z4974 u79 79),Z917,Z917⟩,⟨(R u68 Z1859 68),(R Z6562 u30 30),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2716,Z3719⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4040 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1169,Z5698,Z1169,Z1169⟩,⟨Z2068,(R Z6906 u28 28),Z2068,Z2068⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z373 68),Z4674,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1389,(R Z6060 u28 28),Z1389,Z1389⟩,⟨(R Z2293 u112 112),(R (R Z7238 u28 28) u30 30),(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4845 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u65 Z1700 65),Z6394,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u122 122),(R Z7718 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3500⟩,⟨⟨(R u4 Z980 4),(R Z5026 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),Z6636,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2744 117),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),Z5163,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1962,Z6746,Z1962,Z1962⟩,(R u117 Z2783 117)⟩,⟨⟨(R u65 Z214 65),Z4230,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1248 57),(R Z5845 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z7025,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z462 u42 42),(R (R Z4747 u78 78) u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1471 u30 30) u31 31),Z6138,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2358,(R Z7349 u28 28),Z2358,Z2358⟩,(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z4884 u78 78) u112 112),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1789,(R Z6466 u24 24),Z1789,Z1789⟩,Z2666,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3930,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1113,Z5410,Z1113,Z1113⟩,⟨(R Z1998 u47 47),(R (R Z6819 u24 24) u30 30),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u117 Z2833 117)⟩,⟨⟨(R Z280 u78 78),Z4418,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1317,Z5871,Z1317,Z1317⟩,⟨Z2198,(R (R Z7108 u24 24) u30 30),Z2198,Z2198⟩,Z3052⟩,⟨⟨(R Z541 u79 79),(R Z4785 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1498,Z6214,Z1498,Z1498⟩,⟨(R (R u111 Z2448 111) u112 112),(R (R Z7579 u28 28) u31 31),(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,Z3373⟩,⟨⟨Z877,(R Z4915 u79 79),Z877,Z877⟩,⟨(R u4 Z1828 4),(R Z6514 u28 28),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2698,Z3651⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4020 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1129,Z5657,Z1129,Z1129⟩,⟨Z2033,(R Z6846 u30 30),Z2033,Z2033⟩,Z2901⟩,⟨⟨(R Z333 u79 79),(R Z4622 u112 112),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1368,Z6004,Z1368,Z1368⟩,⟨Z2242,(R Z7177 u28 28),Z2242,Z2242⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z592 68),(R Z4818 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6350,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7650 u24 24) u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3425⟩,⟨⟨Z938,(R Z4991 u79 79),Z938,Z938⟩,⟨(R u68 Z1864 68),(R Z6580 u31 31),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2725 53),Z3727⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4062 u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1179,(R Z5798 u112 112),Z1179,Z1179⟩,⟨Z2079,Z6913,Z2079,Z2079⟩,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z389 1),Z4706,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,(R Z6068 u31 31),Z1393,Z1393⟩,⟨(R Z2319 u47 47),(R Z7259 u31 31),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z651 u79 79),(R (R Z4852 u78 78) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1734 u42 42),(R Z6410 u30 30),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2613,(R Z7755 u30 30),Z2613,Z2613⟩,Z3528⟩,⟨⟨(R u68 Z1004 68),(R Z5034 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z6658,Z1924,Z1924⟩,(R u117 Z2749 117),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,(R Z5176 u112 112),Z1070,Z1070⟩,⟨Z1967,(R Z6768 u28 28),Z1967,Z1967⟩,(R u117 Z2787 117)⟩,⟨⟨Z248,(R Z4286 u112 112),Z248,Z248⟩,⟨(R u121 Z1271 121),(R Z5849 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2167 106),(R Z7056 u24 24),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u106 Z470 106),(R Z4753 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1475,Z6154,Z1475,Z1475⟩,⟨Z2368,(R Z7358 u30 30),Z2368,Z2368⟩,Z3323⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R (R Z4888 u78 78) u112 112),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1803,(R Z6474 u24 24),Z1803,Z1803⟩,Z2670,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3974 u78 78) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1117,(R Z5481 u112 112),Z1117,Z1117⟩,⟨Z2010,(R Z6827 u24 24),Z2010,Z2010⟩,(R u117 Z2843 117)⟩,⟨⟨Z301,Z4504,Z301,Z301⟩,⟨Z1325,Z5958,Z1325,Z1325⟩,⟨(R u111 Z2220 111),(R (R Z7118 u28 28) u30 30),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3088⟩,⟨⟨Z546,(R Z4793 u78 78),Z546,Z546⟩,⟨Z1535,Z6242,Z1535,Z1535⟩,⟨(R (R u111 (R Z2452 u79 79) 111) u112 112),(R Z7600 u31 31),(R (R u111 (R Z2452 u79 79) 111) u112 112),(R (R u111 (R Z2452 u79 79) 111) u112 112)⟩,Z3382⟩,⟨⟨Z897,(R (R Z4930 u79 79) u112 112),Z897,Z897⟩,⟨(R u4 Z1836 4),(R Z6538 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2704,Z3682⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4026 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1156,(R Z5687 u112 112),Z1156,Z1156⟩,⟨Z2052,Z6865,Z2052,Z2052⟩,Z2908⟩,⟨⟨(R u4 Z341 4),(R Z4650 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1374,Z6022,Z1374,Z1374⟩,⟨(R Z2268 u42 42),Z7182,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3158⟩,⟨⟨Z609,(R Z4822 u78 78),Z609,Z609⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6364 u30 30),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7667 u24 24),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3445⟩,⟨⟨Z956,(R Z4999 u79 79),Z956,Z956⟩,⟨(R u53 Z1879 53),Z6602,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2736 53),Z3737⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4096 u79 79) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1212,(R Z5818 u112 112),Z1212,Z1212⟩,⟨Z2083,(R Z6923 u31 31),Z2083,Z2083⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4733 u78 78) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1430,Z6082,Z1430,Z1430⟩,⟨(R u111 Z2323 111),(R Z7310 u30 30),(R u111 Z2323 111),(R u111 Z2323 111)⟩,(R u64 Z3270 64)⟩,⟨⟨Z657,(R Z4856 u78 78),Z657,Z657⟩,⟨(R u106 Z1743 106),Z6418,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2635,Z7833,Z2635,Z2635⟩,Z3538⟩,⟨⟨(R u68 Z1012 68),(R (R Z5038 u79 79) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1935,Z6694,Z1935,Z1935⟩,Z2753,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5285 u112 112),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z1971,Z6774,Z1971,Z1971⟩,(R u53 Z2807 53)⟩,⟨⟨Z257,(R Z4342 u112 112),Z257,Z257⟩,⟨(R u121 Z1279 121),Z5854,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2177 106),Z7062,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z3028 121)⟩,⟨⟨Z493,(R (R Z4761 u78 78) u112 112),Z493,Z493⟩,⟨Z1481,Z6182,Z1481,Z1481⟩,⟨(R u106 Z2380 106),Z7386,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3341⟩,⟨⟨(R u1 Z814 1),(R Z4894 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R (R Z6494 u28 28) u30 30),Z1814,Z1814⟩,Z2677,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3986 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1121,Z5508,Z1121,Z1121⟩,⟨(R u111 Z2018 111),(R Z6834 u28 28),(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u117 Z2847 117)⟩,⟨⟨Z310,(R Z4528 u112 112),Z310,Z310⟩,⟨(R Z1336 u122 122),Z5978,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2224,(R Z7133 u30 30),Z2224,Z2224⟩,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4805 u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6256 u30 30),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u16 Z2469 16),(R (R Z7637 u24 24) u28 28),(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3390⟩,⟨⟨Z913,(R (R Z4959 u79 79) u112 112),Z913,Z913⟩,⟨(R u68 Z1851 68),(R Z6548 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2710,Z3690⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4031 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1161,(R Z5692 u112 112),Z1161,Z1161⟩,⟨Z2059,(R Z6890 u28 28),Z2059,Z2059⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z361 68),(R Z4666 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1378,Z6046,Z1378,Z1378⟩,⟨Z2276,(R (R Z7228 u24 24) u30 30),Z2276,Z2276⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z624,(R Z4841 u78 78),Z624,Z624⟩,⟨Z1680,Z6374,Z1680,Z1680⟩,⟨Z2581,(R (R (R Z7688 u28 28) u30 30) u31 31),Z2581,Z2581⟩,Z3472⟩,⟨⟨Z968,(R Z5006 u79 79),Z968,Z968⟩,⟨(R u117 Z1905 117),Z6622,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2740 117),Z3743⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4122,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1229 u96 96),Z5829,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6949 u30 30),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4737 u78 78) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1442 u96 96),Z6102,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2339,(R (R Z7334 u24 24) u31 31),Z2339,Z2339⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨(R u16 Z667 16),(R Z4873 u78 78),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1750,Z6434,Z1750,Z1750⟩,Z2648,Z3563⟩,⟨⟨(R u53 Z1027 53),(R Z5042 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1945,(R Z6736 u24 24),Z1945,Z1945⟩,(R u53 Z2759 53),Z3808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29931 ok29931)
