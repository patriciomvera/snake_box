import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s18665 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981902372551442484) (lf 90117) (lf 90117)) (node (lf 1414164371210584090) (lf 1022425976996937748) (lf 1414164371210584090) (lf 1414164371210584090)) (lf 57731273252903) (lf 3178841)) (node (node (lf 14161207443) (lf 9150620988537844842550) (lf 14161207443) (lf 14161207443)) (node (lf 99739700883462732043010058) (lf 1022438075651555408) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523735143) (lf 981880382318559239)) (node (node (lf 4228079631) (lf 1080983764853276750) (lf 4228079631) (lf 4228079631)) (node (lf 121510330671253) (lf 8117315072439892623382) (lf 121510330671253) (lf 121510330671253)) (lf 16712114405) (lf 1008918473160097836)) (node (node (lf 34637904994343) (lf 1008926171620704346) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832853205) (lf 118760409858116) (lf 14832853205) (lf 14832853205)) (lf 3293449) (lf 1080959575597367342))) (node (node (node (lf 303109) (lf 123153624596532) (lf 303109) (lf 303109)) (node (lf 1564857) (lf 1022418280818081818) (lf 1564857) (lf 1564857)) (lf 132506789404901) (lf 3506533)) (node (node (lf 14362534034) (lf 8265096220299510841420) (lf 14362534034) (lf 14362534034)) (node (lf 8117504253868195217548) (lf 8117288045344570212364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129454063665) (lf 1026937269984591877)) (node (node (lf 8338730055520019054755) (lf 139646433460302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1108004270019068102) (lf 7969732114849716273178) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16712130775) (lf 1117010363385823276)) (node (node (lf 62125695672337) (lf 1026943868665102432) (lf 62125695672337) (lf 62125695672337)) (lf 1040481) (lf 3309863) (lf 9150566940944269787182))) (node (node (node (lf 13624254603) (lf 8043699250522946633782) (lf 13624254603) (lf 13624254603)) (node (lf 55531042086981) (lf 1022408385884373028) (lf 55531042086981) (lf 55531042086981)) (lf 614443) (lf 3482023)) (node (node (lf 14698111115) (lf 981896877275037772) (lf 14698111115) (lf 14698111115)) (node (lf 62128917192781) (lf 7010456380421731205134) (lf 62128917192781) (lf 62128917192781)) (lf 958547) (lf 1008901980485435436)) (node (node (lf 88859811120685952419553286) (lf 1008922873085821012) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15101272279) (lf 8117423164328507850784) (lf 15101272279) (lf 15101272279)) (lf 1121531563521933528) (lf 1080989262411497516)) (node (node (lf 1499191) (lf 1144040757646032998) (lf 1499191) (lf 1499191)) (lf 6510288929) (lf 3408183) (lf 1144009971320455214))) (node (node (node (lf 1140973581) (lf 8855401025763917086774) (lf 1140973581) (lf 1140973581)) (node (lf 126458200121538) (lf 1022425979412856888) (lf 126458200121538) (lf 126458200121538)) (lf 7584194637) (lf 3219847)) (node (node (lf 1810581) (lf 9372062994310682837068) (lf 1810581) (lf 1810581)) (node (lf 14295916739) (lf 7969732111551181389844) (lf 14295916739) (lf 14295916739)) (lf 2056419) (lf 8321925164)) (node (node (lf 7046832169) (lf 8855446079352376918102) (lf 7046832169) (lf 7046832169)) (node (lf 1126020317460381850) (lf 101166881374256) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 140204511772910) (lf 819750794927980590)) (node (node (lf 9076653868811560468630) (lf 1022398488803180558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 827491) (lf 3260741) (lf 1080976068271767604)))) (node (node (node (node (lf 155659) (lf 1117010363385823284) (lf 155659) (lf 155659)) (node (lf 8523341879) (lf 1044959918052671508) (lf 8523341879) (lf 8523341879)) (lf 9076870068535266394310) (lf 3293529)) (node (node (lf 1220629) (lf 9372062982216054931510) (lf 1220629) (lf 1220629)) (node (lf 14698504331) (lf 1022438076188426328) (lf 14698504331) (lf 14698504331)) (lf 8523735087) (lf 112155421147141)) (node (node (lf 188431) (lf 1035951066443415630) (lf 188431) (lf 188431)) (node (lf 9002984002601856041108) (lf 7674701301061115166742) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121147495) (lf 123151745400876)) (node (node (lf 91277957943849737030778894) (lf 1026940570130219098) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101305037) (lf 120960238452816) (lf 15101305037) (lf 15101305037)) (lf 3326221) (lf 8043735274921919152174))) (node (node (node (lf 319495) (lf 1144039658134208564) (lf 319495) (lf 319495)) (node (lf 12819243169) (lf 1022438072027676698) (lf 12819243169) (lf 12819243169)) (lf 136905372803301) (lf 3457383)) (node (node (lf 1677910037) (lf 9150539935839179931724) (lf 1677910037) (lf 1677910037)) (node (lf 8707854109071898083468) (lf 107761535320076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13577312605488510795824) (lf 1080987063388209159)) (node (node (lf 55528894341157) (lf 9371909876321398472788) (lf 55528894341157) (lf 55528894341157)) (node (lf 1777753) (lf 104463939911706) (lf 1777753) (lf 1777753)) (lf 17114783927) (lf 1026940568519524396)) (node (node (lf 1466419) (lf 1035951067919859808) (lf 1466419) (lf 1466419)) (lf 8523571279) (lf 3522861) (lf 8486511175887282241582))) (node (node (node (lf 1155085) (lf 954863182198456374) (lf 1155085) (lf 1155085)) (node (lf 117111747289283) (lf 1044959919126413348) (lf 117111747289283) (lf 117111747289283)) (lf 2056429) (lf 3424627)) (node (node (lf 1319067) (lf 9150593979034708475980) (lf 1319067) (lf 1319067)) (node (lf 12396716473473078771728) (lf 87970459942926) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 811091) (lf 1116988373152940076)) (node (node (lf 100067236438178) (lf 1035944470850093140) (lf 100067236438178) (lf 100067236438178)) (node (lf 136904298930389) (lf 118757993938976) (lf 136904298930389) (lf 136904298930389)) (lf 1121531562716496056) (lf 1144040757645852716)) (node (node (lf 65425170178103) (lf 1022395190134030348) (lf 65425170178103) (lf 65425170178103)) (lf 53332555735073) (lf 3277113) (lf 963870381587218484))) (node (node (node (lf 3288473613) (lf 8855419040162426601526) (lf 3288473613) (lf 3288473613)) (node (lf 1908935) (lf 1044959920468590648) (lf 1908935) (lf 1908935)) (lf 7315693613) (lf 3441021)) (node (node (lf 2214813711) (lf 1080980466318344270) (lf 2214813711) (lf 2214813711)) (node (lf 14698569875) (lf 118757188632596) (lf 14698569875) (lf 14698569875)) (lf 9224480056518695862450) (lf 954863182198259756)) (node (node (lf 368683) (lf 9371972927815693402198) (lf 368683) (lf 368683)) (node (lf 68725987057755) (lf 114361021104176) (lf 68725987057755) (lf 68725987057755)) (lf 1148555360443678910) (lf 8486322024702932336686)) (node (node (lf 66524279136297) (lf 936826794463068174) (lf 66524279136297) (lf 66524279136297)) (lf 1876195) (lf 3260743) (lf 123151745400884)))) (node (node (node (node (lf 1204363) (lf 1080983764853276724) (lf 1204363) (lf 1204363)) (node (lf 69823216672815) (lf 1022418280549646358) (lf 69823216672815) (lf 69823216672815)) (lf 62129454243941) (lf 3539291)) (node (node (lf 10182981044251920580612) (lf 1008918473160114252) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 51132727140421) (lf 1044959922884509788) (lf 51132727140421) (lf 51132727140421)) (lf 16175194287) (lf 963882476215304199)) (node (node (lf 1297089471455625232) (lf 1144037459110920270) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973401683) (lf 8117504223624242528278) (lf 5973401683) (lf 5973401683)) (lf 8523800663) (lf 981901273039798316)) (node (node (lf 131404458745999) (lf 9150666044325327929434) (lf 131404458745999) (lf 131404458745999)) (lf 6510305359) (lf 3277077) (lf 8043744282121173909550))) (node (node (node (lf 1006739467) (lf 131949717749812) (lf 1006739467) (lf 1006739467)) (node (lf 12416589985) (lf 1022424878290599968) (lf 12416589985) (lf 12416589985)) (lf 909421) (lf 3391851)) (node (node (lf 3825475609) (lf 8486466156383682871372) (lf 3825475609) (lf 3825475609)) (node (lf 7449747535) (lf 127552744914956) (lf 7449747535) (lf 7449747535)) (lf 1085498367919587536) (lf 1144037459110920199)) (node (node (lf 15302172834) (lf 8855419056655101018196) (lf 15302172834) (lf 15302172834)) (node (lf 66526963769429) (lf 7969732118148251156512) (lf 66526963769429) (lf 66526963769429)) (lf 2039929) (lf 119855089664044)) (node (node (lf 450611) (lf 9372026976508780085344) (lf 450611) (lf 450611)) (lf 712783) (lf 3457327) (lf 9371954891426951331886))) (node (node (node (lf 13758472331) (lf 1026920777310126134) (lf 13758472331) (lf 13758472331)) (node (lf 1630279) (lf 1022425978204897318) (lf 1630279) (lf 1630279)) (lf 2056431) (lf 3309943)) (node (node (lf 1269901) (lf 8855464088253328293964) (lf 1269901) (lf 1269901)) (node (lf 16175079633) (lf 101164599672846) (lf 16175079633) (lf 16175079633)) (lf 2023669) (lf 112155286732844)) (node (node (lf 2751782949) (lf 9372062998708729348180) (lf 2751782949) (lf 2751782949)) (node (lf 1794139) (lf 104464611000356) (lf 1794139) (lf 1794139)) (lf 1711436585663037532) (lf 139646433460268)) (node (node (lf 93696104730989123407855654) (lf 1022413881831981068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 123709890961569) (lf 3440955) (lf 1116992771199516724))) (node (node (node (lf 5436219409) (lf 8486511180285328752694) (lf 5436219409) (lf 5436219409)) (node (lf 1777873) (lf 12751495230) (lf 1777873) (lf 1777873)) (lf 16175177957) (lf 3383707)) (node (node (lf 4228128791) (lf 981902372551442510) (lf 4228128791) (lf 4228128791)) (node (lf 48933972369429) (lf 7010456384819777716246) (lf 48933972369429) (lf 48933972369429)) (lf 8121131093) (lf 1026920777309929516)) (node (node (lf 11745452171) (lf 9372026971011221946454) (lf 11745452171) (lf 11745452171)) (node (lf 53332555767885) (lf 8117423177522647384120) (lf 53332555767885) (lf 53332555767885)) (lf 3482023) (lf 918829986730311726)) (node (node (lf 11511308765289750265880) (lf 9530269710) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1876069) (lf 3211601) (lf 8322138164)))) (node (node (node (node (lf 1597587) (lf 1026943867054456884) (lf 1597587) (lf 1597587)) (node (lf 17114325175) (lf 1022438071759241238) (lf 17114325175) (lf 17114325175)) (lf 62129454227497) (lf 3375461)) (node (node (lf 1237015) (lf 112158508171340) (lf 1237015) (lf 1237015)) (node (lf 100344827939109294114947140) (lf 6493893502061884063756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1974385) (lf 116553870327813)) (node (node (lf 87650737709102135901454371) (lf 131949717749838) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7986683991) (lf 127553416003606) (lf 7986683991) (lf 7986683991)) (lf 7986667575) (lf 1144030862041055276)) (node (node (lf 8781505959233624260750) (lf 9372063002007264231514) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8523620439) (lf 3359011) (lf 9371909855430677545006))) (node (node (node (lf 5033385995) (lf 139646433460276) (lf 5033385995) (lf 5033385995)) (node (lf 97322144410151951708749891) (lf 1022438072430329888) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 909411) (lf 3375473)) (node (node (lf 745499) (lf 9371909871923351961676) (lf 745499) (lf 745499)) (node (lf 53331750412365) (lf 7010438366023221690382) (lf 53331750412365) (lf 53331750412365)) (lf 1085498367650955440) (lf 95661001654316)) (node (node (lf 1368103) (lf 8412724220483030745172) (lf 1368103) (lf 1368103)) (node (lf 12691900407449987481624) (lf 91270202834976) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 13872496543863466164280) (lf 1117015860944044076)) (node (node (lf 31339638464533) (lf 8855473108646722584676) (lf 31339638464533) (lf 31339638464533)) (lf 6510321753) (lf 3375413) (lf 9371981913024715604014))) (node (node (node (lf 11678113930) (lf 9371900852629469298742) (lf 11678113930) (lf 11678113930)) (node (lf 12027736550504384708614) (lf 1022431476434206768) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1859755) (lf 3449251)) (node (node (lf 1319053) (lf 9150621000632472748108) (lf 1319053) (lf 1319053)) (node (lf 6107603027) (lf 118756785979406) (lf 6107603027) (lf 6107603027)) (lf 2007219) (lf 123151745187884)) (node (node (lf 3288670245) (lf 9150566962934502342742) (lf 3288670245) (lf 3288670245)) (node (lf 1126020867820241098) (lf 8117396146029278461990) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1711436585663037532) (lf 1026916379263402030)) (node (node (lf 105015777091735) (lf 1022435872064864268) (lf 105015777091735) (lf 105015777091735)) (lf 123709823844512) (lf 3350935) (lf 954875276826345524))) (node (node (node (lf 10134659219) (lf 9371954895824997842998) (lf 10134659219) (lf 10134659219)) (node (lf 5302231115) (lf 1022435875957178438) (lf 5302231115) (lf 5302231115)) (lf 7584211047) (lf 3539327)) (node (node (lf 516129) (lf 1117010363385823310) (lf 516129) (lf 516129)) (node (lf 51132995510293) (lf 8117288050842128351254) (lf 51132995510293) (lf 51132995510293)) (lf 8389566517) (lf 112155421147180)) (node (node (lf 11068532859376786292772) (lf 8412724223781565628506) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709890978005) (lf 114361960628286) (lf 123709890978005) (lf 123709890978005)) (lf 3178761) (lf 8265060175009817395246)) (node (node (lf 172627486720042) (lf 1022405086275698708) (lf 172627486720042) (lf 172627486720042)) (lf 107598678076771388835266596) (lf 3424597) (lf 1080980466318344244))))) (node (node (node (node (node (lf 548869) (lf 1008923970718318644) (lf 548869) (lf 548869)) (node (lf 1564735) (lf 1022431474555158548) (lf 1564735) (lf 1564735)) (lf 108203214782563847118798918) (lf 3211609)) (node (node (lf 12013756563) (lf 9371981917422762115126) (lf 12013756563) (lf 12013756563)) (node (lf 14698520779) (lf 1044959922079203408) (lf 14698520779) (lf 14698520779)) (lf 7449927759) (lf 139646432870405)) (node (node (lf 221199) (lf 1117012562409111630) (lf 221199) (lf 221199)) (node (lf 9003002018649834406084) (lf 96767089967126) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712114389) (lf 112158508154924)) (node (node (lf 26941189316623) (lf 9371954915616207143002) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832853197) (lf 120959433146436) (lf 14832853197) (lf 14832853197)) (lf 3326217) (lf 1116988373153202222))) (node (node (node (lf 565253) (lf 1144037459110920244) (lf 565253) (lf 565253)) (node (lf 1564849) (lf 1022425977399590938) (lf 1564849) (lf 1564849)) (lf 136904835916005) (lf 3359079)) (node (node (lf 117659959222418) (lf 8412670172889455689804) (lf 117659959222418) (lf 117659959222418)) (node (lf 8707800064226900869260) (lf 87970325725196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13577312605488510992464) (lf 1144030862041055239)) (node (node (lf 29140078370853) (lf 8043744303011894837332) (lf 29140078370853) (lf 29140078370853)) (node (lf 972895731106496662) (lf 91269800181786) (lf 972895731106496662) (lf 972895731106496662)) (lf 16712130743) (lf 117656066375724)) (node (node (lf 11215841098488869093392) (lf 9371972933313251541088) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6107619407) (lf 3375405) (lf 981880384600621102))) (node (node (node (lf 10403045515) (lf 8265060179407863906358) (lf 10403045515) (lf 10403045515)) (node (lf 11953868503918561476612) (lf 1022418281489170468) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 13355938164704931299370) (lf 3539313)) (node (node (lf 119857170497674) (lf 9371927886321861476428) (lf 119857170497674) (lf 119857170497674)) (node (lf 53331750395921) (lf 84671925010446) (lf 53331750395921) (lf 53331750395921)) (lf 958515) (lf 1026916379263352876)) (node (node (lf 100617059360931) (lf 8486529211176512684116) (lf 100617059360931) (lf 100617059360931)) (node (lf 136904298930391) (lf 104464342564896) (lf 136904298930391) (lf 136904298930391)) (lf 1121531563521933496) (lf 1117018059967332396)) (node (node (lf 31339772796967) (lf 9372063014101892137072) (lf 31339772796967) (lf 31339772796967)) (lf 6510223393) (lf 3424567) (lf 918834384642424884))) (node (node (node (lf 2214731791) (lf 9150548930943806783542) (lf 2214731791) (lf 2214731791)) (node (lf 1630405) (lf 1022431476971077688) (lf 1630405) (lf 1630405)) (lf 7584194605) (lf 3375485)) (node (node (lf 1810573) (lf 1144026463994871884) (lf 1810573) (lf 1810573)) (node (lf 14698602707) (lf 96766955749396) (lf 14698602707) (lf 14698602707)) (lf 1859795) (lf 139646432870444)) (node (node (lf 7046897705) (lf 9150593984532266614870) (lf 7046897705) (lf 7046897705)) (node (lf 1810525) (lf 104465416306736) (lf 1810525) (lf 1810525)) (lf 1148555360443678910) (lf 8043600166933097791534)) (node (node (lf 1515577) (lf 1022408384407977998) (lf 1515577) (lf 1515577)) (lf 843875) (lf 3342661) (lf 112158508154932)))) (node (node (node (node (lf 548875) (lf 117656066375732) (lf 548875) (lf 548875)) (node (lf 516143) (lf 15234924564) (lf 516143) (lf 516143)) (lf 9076870068535266394278) (lf 3359067)) (node (node (lf 46732801122323) (lf 1144014369366966326) (lf 46732801122323) (lf 46732801122323)) (node (lf 1679437) (lf 1044959922616074328) (lf 1679437) (lf 1679437)) (lf 7449731119) (lf 112155421147143)) (node (node (lf 516119) (lf 1080987063388209230) (lf 516119) (lf 516119)) (node (lf 9003002017000365523092) (lf 8117423158830949711894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147479) (lf 125351037091884)) (node (node (lf 97318524477583) (lf 9371972930014716657754) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832804045) (lf 120960775323736) (lf 14832804045) (lf 14832804045)) (lf 3178773) (lf 8855392014166615818286))) (node (node (node (lf 581639) (lf 1117019159478976564) (lf 581639) (lf 581639)) (node (lf 1515697) (lf 1044959918455324698) (lf 1515697) (lf 1515697)) (lf 16712016101) (lf 3211625)) (node (node (lf 2214797333) (lf 954875279510765644) (lf 2214797333) (lf 2214797333)) (node (lf 44535523139655) (lf 114358605185036) (lf 44535523139655) (lf 44535523139655)) (lf 132507192074417) (lf 1117015860944044037)) (node (node (lf 88253503491431971867082756) (lf 8265123246295321624660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 53332287348821) (lf 114359544709146) (lf 53332287348821) (lf 53332287348821)) (lf 16577781975) (lf 1035947767908483116)) (node (node (lf 3691421747) (lf 9371981940512506298464) (lf 3691421747) (lf 3691421747)) (lf 745551) (lf 3359023) (lf 8855446057362144362542))) (node (node (node (lf 42334217707533) (lf 963870381587415094) (lf 42334217707533) (lf 42334217707533)) (node (lf 15369609413) (lf 15235055652) (lf 15369609413) (lf 15369609413)) (lf 1941707) (lf 3473779)) (node (node (lf 14832378011) (lf 1008918475039309900) (lf 14832378011) (lf 14832378011)) (node (lf 15101206733) (lf 90169483231246) (lf 15101206733) (lf 15101206733)) (lf 811059) (lf 95665833492524)) (node (node (lf 126455515504802) (lf 1080980467123880020) (lf 126455515504802) (lf 126455515504802)) (node (lf 16711885013) (lf 120957017227296) (lf 16711885013) (lf 16711885013)) (lf 1121530463204868280) (lf 1144046255204073516)) (node (node (lf 31339772698647) (lf 1022399588180606988) (lf 31339772698647) (lf 31339772698647)) (lf 53332287299617) (lf 3309881) (lf 981884780365135924))) (node (node (node (lf 5435957261) (lf 9150566945342316298294) (lf 5435957261) (lf 5435957261)) (node (lf 1712325) (lf 12348842040) (lf 1712325) (lf 1712325)) (lf 8389501005) (lf 3473789)) (node (node (lf 4228128795) (lf 1117009263874179150) (lf 4228128795) (lf 4228128795)) (node (lf 1744981) (lf 120956211920916) (lf 1744981) (lf 1744981)) (lf 2007157) (lf 963870381587218476)) (node (node (lf 385067) (lf 1035945570361720918) (lf 385067) (lf 385067)) (node (lf 51133398294605) (lf 118759067680816) (lf 51133398294605) (lf 51133398294605)) (lf 3162371) (lf 9150404811357684154414)) (node (node (lf 66524279136281) (lf 1022431474152505358) (lf 66524279136281) (lf 66524279136281)) (lf 1892579) (lf 3342667) (lf 126450682937396)))) (node (node (node (node (lf 1335435) (lf 1117012562409111604) (lf 1335435) (lf 1335435)) (node (lf 8523341879) (lf 1022425977131155478) (lf 8523341879) (lf 8523341879)) (lf 66527500755045) (lf 3318163)) (node (node (lf 10182981059645284720644) (lf 1035940071326990412) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 44535388872717) (lf 14764761180) (lf 44535388872717) (lf 44535388872717)) (lf 17114718439) (lf 1026932871938015237)) (node (node (lf 1843361) (lf 1144039658134208590) (lf 1843361) (lf 1843361)) (node (lf 48934106587207) (lf 114359276273686) (lf 48934106587207) (lf 48934106587207)) (lf 8523800631) (lf 1008922871206674476)) (node (node (lf 7010555477762724118670) (lf 1080983765658763354) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 8523620443) (lf 3293461) (lf 8265105211006091182126))) (node (node (node (lf 1812045835) (lf 1144046255204073524) (lf 1812045835) (lf 1812045835)) (node (lf 104465954111648) (lf 1022431475360464928) (lf 104465954111648) (lf 104465954111648)) (lf 893027) (lf 3457387)) (node (node (lf 5972959257) (lf 8855401037858544992332) (lf 5972959257) (lf 5972959257)) (node (lf 5436465167) (lf 7674512145478718750734) (lf 5436465167) (lf 5436465167)) (lf 1085498367919587504) (lf 1144046255204073479)) (node (node (lf 15302172834) (lf 9150566961834990714964) (lf 15302172834) (lf 15302172834)) (node (lf 12691792317210438565912) (lf 90170691190816) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 66528440295481) (lf 1144034160575987756)) (node (node (lf 12282388643) (lf 1117015861212676192) (lf 12282388643) (lf 12282388643)) (lf 1040471) (lf 3522863) (lf 1026916380874407982))) (node (node (node (lf 13691363466) (lf 1080963973643878454) (lf 13691363466) (lf 13691363466)) (node (lf 56630687948871) (lf 1022431475763118118) (lf 56630687948871) (lf 56630687948871)) (lf 1958091) (lf 3375481)) (node (node (lf 14832328845) (lf 9150611993433217990732) (lf 14832328845) (lf 14832328845)) (node (lf 131956429430988) (lf 104463134605326) (lf 131956429430988) (lf 131956429430988)) (lf 2056437) (lf 116553870114860)) (node (node (lf 3288670247) (lf 1144030862041382996) (lf 3288670247) (lf 3288670247)) (node (lf 50033349713947) (lf 8117540260117842952228) (lf 50033349713947) (lf 50033349713947)) (lf 208915598835820) (lf 819750793317351470)) (node (node (lf 93696104730989123407855638) (lf 1022418279878557708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709622460577) (lf 3473723) (lf 100063880069172))) (node (node (node (lf 1204243) (lf 8855446061760190873654) (lf 1204243) (lf 1204243)) (node (lf 1908945) (lf 15235268670) (lf 1908945) (lf 1908945)) (lf 16175177933) (lf 3408255)) (node (node (lf 270359) (lf 1008923970718318670) (lf 270359) (lf 270359)) (node (lf 51133264076869) (lf 8117261029244364079126) (lf 51133264076869) (lf 51133264076869)) (lf 8121131061) (lf 1080963973643681836)) (node (node (lf 26941055131661) (lf 1117010363654537302) (lf 26941055131661) (lf 26941055131661)) (node (lf 68725987057749) (lf 114361557975096) (lf 68725987057749) (lf 68725987057749)) (lf 3514795) (lf 7822338317239982850094)) (node (node (lf 16711622839) (lf 15234875406) (lf 16711622839) (lf 16711622839)) (lf 57731139018789) (lf 3244369) (lf 139646433083444)))) (node (node (node (node (lf 106663500726410) (lf 1035951066443415604) (lf 106663500726410) (lf 106663500726410)) (node (lf 17114325167) (lf 1044959918186889238) (lf 17114325167) (lf 17114325167)) (lf 66528037642281) (lf 3391845)) (node (node (lf 5838921751) (lf 1144026463994495052) (lf 5838921751) (lf 5838921751)) (node (lf 100344827939107644646129676) (lf 7674485122781442850828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129856913489) (lf 116553870327815)) (node (node (lf 11208532131) (lf 1144046255204073550) (lf 11208532131) (lf 11208532131)) (node (lf 48934106488855) (lf 7010483408616565243930) (lf 48934106488855) (lf 48934106488855)) (lf 113039213253971785714155574) (lf 1008923970718318636)) (node (node (lf 1450033) (lf 1144034160576266330) (lf 1450033) (lf 1450033)) (lf 794711) (lf 3227941) (lf 8265123225404600696878))) (node (node (node (lf 9597722763) (lf 918834384776822838) (lf 9597722763) (lf 9597722763)) (node (lf 13624729795) (lf 1044959918857977888) (lf 13624729795) (lf 13624729795)) (lf 909355) (lf 3408241)) (node (node (lf 6107127827) (lf 8265123241897275113548) (lf 6107127827) (lf 6107127827)) (node (lf 62127843434573) (lf 7305586271203111387150) (lf 62127843434573) (lf 62127843434573)) (lf 1085497268139327664) (lf 819750793317302316)) (node (node (lf 56628003282983) (lf 8486511196778003169364) (lf 56628003282983) (lf 56628003282983)) (node (lf 123709622509781) (lf 96767761055776) (lf 123709622509781) (lf 123709622509781)) (lf 13872496543863466033208) (lf 123153624596524)) (node (node (lf 11363716797751741530148) (lf 9371981942711529554020) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 6510321745) (lf 3424565) (lf 9372026949020989390894))) (node (node (node (lf 1171594) (lf 8043744286519220420662) (lf 1171594) (lf 1171594)) (node (lf 12027736550504854511622) (lf 1022435874480783408) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 9224444023323630321834) (lf 3473785)) (node (node (lf 14832377997) (lf 1080976069077368908) (lf 14832377997) (lf 14832377997)) (node (lf 6107619411) (lf 120955809267726) (lf 6107619411) (lf 6107619411)) (lf 2056439) (lf 125351036878892)) (node (node (lf 3825541157) (lf 981902374833176662) (lf 3825541157) (lf 3825541157)) (node (lf 1126020867820241050) (lf 8560118003799113007142) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1711436585663037532) (lf 1116988373152989230)) (node (node (lf 101717107859607) (lf 1022438071088152588) (lf 101717107859607) (lf 101717107859607)) (lf 123709823778976) (lf 3547567) (lf 963882476215304244))) (node (node (node (lf 10403094675) (lf 8855464076158700388406) (lf 10403094675) (lf 10403094675)) (node (lf 6107537483) (lf 1044959921408114758) (lf 6107537483) (lf 6107537483)) (lf 8523751535) (lf 139646432804869)) (node (node (lf 1812127759) (lf 117656066375758) (lf 1812127759) (lf 1812127759)) (node (lf 102762974726248130400632900) (lf 87970996813846) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852564565) (lf 954875276826345516)) (node (node (lf 11068532859376786292748) (lf 8486511200076538052698) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123709890977997) (lf 118760007204926) (lf 123709890977997) (lf 123709890977997)) (lf 3211529) (lf 9371864819434403758126)) (node (node (lf 172627486720026) (lf 1022413882368851988) (lf 172627486720026) (lf 172627486720026)) (lf 9003074085041039229124) (lf 3473749) (lf 1117009263874179124))))) (node (node (node (node (node (lf 90119) (lf 1035945568885194804) (lf 90119) (lf 90119)) (node (lf 4228309039) (lf 1022435872601735188) (lf 4228309039) (lf 4228309039)) (lf 108203214782563847118798886) (lf 3227993)) (node (node (lf 14161240211) (lf 9372026953419035902006) (lf 14161240211) (lf 14161240211)) (node (lf 13758980235) (lf 13959454800) (lf 13758980235) (lf 13758980235)) (lf 7449927727) (lf 139646432870407)) (node (node (lf 516123) (lf 119855089664078) (lf 516123) (lf 516123)) (node (lf 8117540287063797563540) (lf 8117396137233185439766) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443547861) (lf 1144026463994478636)) (node (node (lf 91277957943850287122169894) (lf 8855464095949909688410) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709890928845) (lf 127556503011396) (lf 123709890928845) (lf 123709890928845)) (lf 3195149) (lf 95665833754670))) (node (node (node (lf 122887) (lf 1080989262411497524) (lf 122887) (lf 122887)) (node (lf 1564833) (lf 1022431474957811738) (lf 1564833) (lf 1564833)) (lf 136905372803303) (lf 3408231)) (node (node (lf 14362787991) (lf 8486457149184428113996) (lf 14362787991) (lf 14362787991)) (node (lf 8707854109071898132620) (lf 96766418878476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13577312605488510992432) (lf 1035945568885194759)) (node (node (lf 55528357437477) (lf 8855401042256591503444) (lf 55528357437477) (lf 55528357437477)) (node (lf 1108004270019068054) (lf 96767358402586) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17114783975) (lf 1144031961552699436)) (node (node (lf 16174686383) (lf 8855473106447699329120) (lf 16174686383) (lf 16174686383)) (lf 8523571287) (lf 3440941) (lf 9371927869829187059758))) (node (node (node (lf 13624270987) (lf 9150503894947532996662) (lf 13624270987) (lf 13624270987)) (node (lf 11953940561512599404548) (lf 1022421580024102948) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1958125) (lf 3359091)) (node (node (lf 10805797013) (lf 8486511192379956658252) (lf 10805797013) (lf 10805797013)) (node (lf 62127843418129) (lf 7010483402019495477262) (lf 62127843418129) (lf 62127843418129)) (lf 974947) (lf 1035923578652311596)) (node (node (lf 127005338427555) (lf 1026937271595335764) (lf 127005338427555) (lf 127005338427555)) (node (lf 16711885015) (lf 7969930276531855818784) (lf 16711885015) (lf 16711885015)) (lf 1121531563521802424) (lf 1144039658134208556)) (node (node (lf 34638441930791) (lf 1144046255204171888) (lf 34638441930791) (lf 34638441930791)) (lf 53332555800657) (lf 3473719) (lf 100060793061428))) (node (node (node (lf 5435957263) (lf 963870384137617462) (lf 5435957263) (lf 5435957263)) (node (lf 1712327) (lf 1022435875017654328) (lf 1712327) (lf 1712327)) (lf 8389501029) (lf 3391869)) (node (node (lf 990879889287708812) (lf 963886874261880910) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14430134419) (lf 107762072190996) (lf 14430134419) (lf 14430134419)) (lf 1859763) (lf 918834384642424876)) (node (node (lf 1400875) (lf 1008923972597448790) (lf 1400875) (lf 1400875)) (node (lf 53332555817045) (lf 107763951239216) (lf 53332555817045) (lf 53332555817045)) (lf 140204511772862) (lf 8264961095818015064110)) (node (node (lf 31339772813353) (lf 1022413881966198798) (lf 31339772813353) (lf 31339772813353)) (lf 811075) (lf 3162439) (lf 1144026463994478644)))) (node (node (node (node (lf 548883) (lf 1144031961552699444) (lf 548883) (lf 548883)) (node (lf 8523341871) (lf 1022407285433204758) (lf 8523341871) (lf 8523341871)) (lf 9076870067985174806694) (lf 3440987)) (node (node (lf 46732801155093) (lf 954875276826361932) (lf 46732801155093) (lf 46732801155093)) (node (lf 51132727140427) (lf 14496325720) (lf 51132727140427) (lf 51132727140427)) (lf 16175194343) (lf 954875276826345479)) (node (node (lf 516111) (lf 1117015860944044110) (lf 516111) (lf 516111)) (node (lf 9003002018649834291348) (lf 104463671476246) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8121147447) (lf 131948912164908)) (node (node (lf 105015240155279) (lf 1035947769384976474) (lf 105015240155279) (lf 105015240155279)) (node (lf 1008927827197329612) (lf 127558113624156) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3195157) (lf 954858786836348974))) (node (node (node (lf 9740061028098951397380) (lf 126452159529012) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 1515681) (lf 15234973722) (lf 1515681) (lf 1515681)) (lf 16712081641) (lf 3309929)) (node (node (lf 3825410069) (lf 9371900864724097204300) (lf 3825410069) (lf 3825410069)) (node (lf 5436465223) (lf 118756651761676) (lf 5436465223) (lf 5436465223)) (lf 132507057856689) (lf 1117015860944044039)) (node (node (lf 88255274378863047984037892) (lf 8412697198885266473044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 66526426882133) (lf 120956614574106) (lf 66526426882133) (lf 66526426882133)) (lf 16577781943) (lf 1080983764853276716)) (node (node (lf 434227) (lf 9150666047623862812768) (lf 434227) (lf 434227)) (lf 1040475) (lf 3408175) (lf 9150593962542034059310))) (node (node (node (lf 9887652990688889487364) (lf 981884780365332534) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 125908377247941) (lf 1022413883576811558) (lf 125908377247941) (lf 125908377247941)) (lf 1941675) (lf 3539315)) (node (node (lf 1269909) (lf 9371954907919625748556) (lf 1269909) (lf 1269909)) (node (lf 16174948557) (lf 91268994875406) (lf 16174948557) (lf 16174948557)) (lf 679987) (lf 1144009971319816236)) (node (node (lf 126456052375714) (lf 9372026969911710318676) (lf 126456052375714) (lf 126456052375714)) (node (lf 16711950553) (lf 127554087092256) (lf 16711950553) (lf 16711950553)) (lf 2089211) (lf 136347764326444)) (node (node (lf 34638307581975) (lf 1022401787203895308) (lf 34638307581975) (lf 34638307581975)) (lf 12986944727638820388896) (lf 3359035) (lf 1008906378532012084))) (node (node (node (lf 3288604689) (lf 981884782647132214) (lf 3288604689) (lf 3288604689)) (node (lf 1777861) (lf 972881979761164350) (lf 1777861) (lf 1777861)) (lf 8389500973) (lf 3539325)) (node (node (lf 270363) (lf 116556554731598) (lf 270363) (lf 270363)) (node (lf 51133264076883) (lf 127553281785876) (lf 51133264076883) (lf 51133264076883)) (lf 8389599349) (lf 981884780365135916)) (node (node (lf 352291) (lf 9150666042126304673878) (lf 352291) (lf 352291)) (node (lf 68725718605909) (lf 120958090969136) (lf 68725718605909) (lf 68725718605909)) (lf 3227907) (lf 819750798014988334)) (node (node (lf 66524279119913) (lf 1022435872199081998) (lf 66524279119913) (lf 66524279119913)) (lf 1859779) (lf 3457357) (lf 131948912164916)))) (node (node (node (node (lf 1597579) (lf 119855089664052) (lf 1597579) (lf 1597579)) (node (lf 8523341871) (lf 1022431474689376278) (lf 8523341871) (lf 8523341871)) (lf 66528037642343) (lf 3490145)) (node (node (lf 14295408787) (lf 1080976068271784012) (lf 14295408787) (lf 14295408787)) (node (lf 51132727140365) (lf 15235514460) (lf 51132727140365) (lf 51132727140365)) (lf 16040911023) (lf 1144026463994478597)) (node (node (lf 2617548835) (lf 126452159529038) (lf 2617548835) (lf 2617548835)) (node (lf 48934106587159) (lf 118757322850326) (lf 48934106587159) (lf 48934106587159)) (lf 7986798679) (lf 1080980466318344236)) (node (node (lf 8781505959783715651750) (lf 9372026973210245202010) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 794715) (lf 3211553) (lf 9150548926545760272430))) (node (node (node (lf 2885787659) (lf 136347764326452) (lf 2885787659) (lf 2885787659)) (node (lf 4765294659) (lf 1022435873407041568) (lf 4765294659) (lf 4765294659)) (lf 893003) (lf 3539307)) (node (node (lf 5973155865) (lf 9150548943038434689100) (lf 5973155865) (lf 5973155865)) (node (lf 43435743043599) (lf 5682272792713718054926) (lf 43435743043599) (lf 43435743043599)) (lf 8892402629997261095088) (lf 139646433460229)) (node (node (lf 15302172834) (lf 981901275321548884) (lf 15302172834) (lf 15302172834)) (node (lf 12691900403601495457816) (lf 6789149504627947126816) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 66527500640313) (lf 1035951066443415596)) (node (node (lf 12282388627) (lf 9372063005305799114848) (lf 12282388627) (lf 12282388627)) (lf 1040463) (lf 3211569) (lf 9371972905825460846638))) (node (node (node (lf 1171471) (lf 100063880265782) (lf 1171471) (lf 1171471)) (node (lf 12027664488512300269574) (lf 1044959919260631078) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1958059) (lf 3408249)) (node (node (lf 1810587) (lf 9371972922318135263308) (lf 1810587) (lf 1810587)) (node (lf 1728595) (lf 108861181181966) (lf 1728595) (lf 1728595)) (lf 2007267) (lf 117653515960364)) (node (node (lf 3825541159) (lf 8265123247394833252438) (lf 3825541159) (lf 3825541159)) (node (lf 12765561280206010400794) (lf 6789194543922755797030) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 208915598835804) (lf 963865983540690990)) (node (node (lf 93696104730988573316399126) (lf 1022421578413490188) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 123709823844560) (lf 3506491) (lf 1144014369366392884))) (node (node (node (lf 1543675923) (lf 9150593966940080570422) (lf 1543675923) (lf 1543675923)) (node (lf 1908953) (lf 15235317828) (lf 1908953) (lf 1908953)) (lf 15906676941) (lf 3441023)) (node (node (lf 4228128783) (lf 1035945568885194830) (lf 4228128783) (lf 4228128783)) (node (lf 51133264076821) (lf 84672461881366) (lf 51133264076821) (lf 51133264076821)) (lf 8389566565) (lf 100063880069164)) (node (node (lf 24741897609229) (lf 9372062999808240975958) (lf 24741897609229) (lf 24741897609229)) (node (lf 68725987057741) (lf 118759604551736) (lf 68725987057741) (lf 68725987057741)) (lf 3547567) (lf 7896125293534955274286)) (node (node (lf 16644513974) (lf 1022399588717477908) (lf 16644513974) (lf 16644513974)) (lf 107598678076773038304280644) (lf 3260753) (lf 981901273039798324)))) (node (node (node (node (lf 106501) (lf 1080987063388209204) (lf 106501) (lf 106501)) (node (lf 140200551833775) (lf 1022408385213284378) (lf 140200551833775) (lf 140200551833775)) (lf 13282160193960349040680) (lf 3424613)) (node (node (lf 118209782145171) (lf 7896161338824648720460) (lf 118209782145171) (lf 118209782145171)) (node (lf 121509793800333) (lf 78074720927756) (lf 121509793800333) (lf 121509793800333)) (lf 62129722695729) (lf 139646433083399)) (node (node (lf 11476967587) (lf 136347764326478) (lf 11476967587) (lf 11476967587)) (node (lf 5839052823) (lf 8117288053041151606810) (lf 5839052823) (lf 5839052823)) (lf 17114800375) (lf 1026938369496236076)) (node (node (lf 62125695688749) (lf 8486529217773582450784) (lf 62125695688749) (lf 62125695688749)) (lf 8523620431) (lf 3309861) (lf 8486484154289517969454))) (node (node (node (lf 10403029131) (lf 7822338321638029361206) (lf 10403029131) (lf 10403029131)) (node (lf 1613893) (lf 10738229280) (lf 1613893) (lf 1613893)) (lf 811083) (lf 3441009)) (node (node (lf 6107127819) (lf 8855419052257054507084) (lf 6107127819) (lf 6107127819)) (node (lf 62128917192783) (lf 82472901722126) (lf 62128917192783) (lf 62128917192783)) (lf 974965) (lf 954858784151683116)) (node (node (lf 56628540203047) (lf 8855446078252865290324) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564384981) (lf 8560118000500578123808) (lf 14564384981) (lf 14564384981)) (lf 136905641238745) (lf 1144037459110920236)) (node (node (lf 11363716797751741530132) (lf 9372026978707803340900) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 6510321697) (lf 3473717) (lf 1116988373421981742))) (node (node (node (lf 1425551) (lf 8265105215404137693238) (lf 1425551) (lf 1425551)) (node (lf 15503909063) (lf 1044959919931719728) (lf 15503909063) (lf 15503909063)) (lf 7584194661) (lf 3506553)) (node (node (lf 1810593) (lf 9372026965513663807564) (lf 1810593) (lf 1810593)) (node (lf 14430150867) (lf 127552879132686) (lf 14430150867) (lf 14430150867)) (lf 2023651) (lf 126450682724396)) (node (node (lf 7046766629) (lf 9371927891819419615318) (lf 7046766629) (lf 7046766629)) (node (lf 1126020867820175514) (lf 8117423167627042734118) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2089087) (lf 95665833541678)) (node (node (lf 9076653869361651925158) (lf 1044959917515800588) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123709555343520) (lf 3490115) (lf 981896874993221684))) (node (node (node (lf 10403111059) (lf 1026920778920919094) (lf 10403111059) (lf 10403111059)) (node (lf 6107553867) (lf 15235334214) (lf 6107553867) (lf 6107553867)) (lf 7584211023) (lf 139646432804871)) (node (node (lf 4228079639) (lf 1144031961552699470) (lf 4228079639) (lf 4228079639)) (node (lf 102762974726248130400632852) (lf 7969732112650693017622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852564533) (lf 963882476215304236)) (node (node (lf 11068532857727317475340) (lf 8855446081551400173658) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101305051) (lf 120959030493246) (lf 15101305051) (lf 15101305051)) (lf 3227913) (lf 981880382318821422)) (node (node (lf 172627486654490) (lf 1022418280415428628) (lf 172627486654490) (lf 172627486654490)) (lf 9003074083391570215076) (lf 3490133) (lf 116556554731572))))) (node (node (node (node (node (lf 155655) (lf 1080981565829988404) (lf 155655) (lf 155655)) (node (lf 516151) (lf 1022438071625023508) (lf 516151) (lf 516151)) (lf 108203214782563297027211302) (lf 3277145)) (node (node (lf 7748434236364146507923) (lf 1116992771468492854) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14698504387) (lf 15235416144) (lf 14698504387) (lf 14698504387)) (lf 8523735119) (lf 1008906378532012039)) (node (node (lf 4228046863) (lf 1144034160575987790) (lf 4228046863) (lf 4228046863)) (node (lf 9003002018649834406036) (lf 101165136543766) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523817079) (lf 119852807864364)) (node (node (lf 91277957943850287122169870) (lf 9150612001129799385178) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101305045) (lf 118761215164496) (lf 15101305045) (lf 15101305045)) (lf 3244301) (lf 1144009971320078382))) (node (node (node (lf 188423) (lf 125352647884852) (lf 188423) (lf 188423)) (node (lf 12819308705) (lf 1022435873004388378) (lf 12819308705) (lf 12819308705)) (lf 16712016103) (lf 3424615)) (node (node (lf 117659959222418) (lf 8855392030659290234956) (lf 117659959222418) (lf 117659959222418)) (node (lf 8707854107422429315212) (lf 104463000387596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 111225344864161882050265136) (lf 1026943867054456837)) (node (node (lf 55528894308389) (lf 963886876812034132) (lf 55528894308389) (lf 55528894308389)) (node (lf 1108004270018969750) (lf 8117423161029972967450) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 17114783959) (lf 1008926169741606956)) (node (node (lf 16107577518) (lf 9150621011627589025888) (lf 16107577518) (lf 16107577518)) (lf 745559) (lf 3457325) (lf 8412724199592309817390))) (node (node (node (lf 7453250302387237781643) (lf 9371864823832450269238) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11953940565910645915652) (lf 1022435873675477028) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1941731) (lf 3391859)) (node (node (lf 10805797005) (lf 8855446073854818779212) (lf 10805797005) (lf 10805797005)) (node (lf 12396644407632502292496) (lf 7674566188674247294990) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 974899) (lf 1080959575597105196)) (node (node (lf 127005875364007) (lf 9371972926716181774420) (lf 127005875364007) (lf 127005875364007)) (node (lf 15101272277) (lf 114359947362336) (lf 15101272277) (lf 15101272277)) (lf 9187586568371679461560) (lf 126452159529004)) (node (node (lf 34638441930775) (lf 1144050653250683000) (lf 34638441930775) (lf 34638441930775)) (lf 53332555800609) (lf 3227961) (lf 954863182198259764))) (node (node (node (lf 2214731789) (lf 8265123229802647207990) (lf 2214731789) (lf 2214731789)) (node (lf 1777863) (lf 990893079735795768) (lf 1777863) (lf 1777863)) (lf 7315693645) (lf 3416479)) (node (node (lf 2214813719) (lf 981901273039798350) (lf 2214813719) (lf 2214813719)) (node (lf 14698569923) (lf 114359142055956) (lf 14698569923) (lf 14698569923)) (lf 1728691) (lf 100060793061420)) (node (node (lf 3154485291) (lf 9371954913417183887446) (lf 3154485291) (lf 3154485291)) (node (lf 53332555817037) (lf 108863462883376) (lf 53332555817037) (lf 53332555817037)) (lf 140204511707326) (lf 8412535048407959912494)) (node (node (lf 66524279136309) (lf 1022425976594284558) (lf 66524279136309) (lf 66524279136309)) (lf 811043) (lf 3227975) (lf 119852807864372)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008926169741606964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1040447) (lf 1022408384944848918) (lf 1040447) (lf 1040447)) (lf 1908841) (lf 3490139)) (node (node (lf 10182836929063844724740) (lf 963882476215320652) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 44535388921869) (lf 15235481688) (lf 44535388921869) (lf 44535388921869)) (lf 17114734831) (lf 963882476215304197)) (node (node (lf 1318945) (lf 123153624596558) (lf 1318945) (lf 1318945)) (node (lf 1761367) (lf 7969930271034297679894) (lf 1761367) (lf 1761367)) (lf 8523800679) (lf 139646433083436)) (node (node (lf 105015105904783) (lf 9371981937213971415130) (lf 105015105904783) (lf 105015105904783)) (lf 6510305367) (lf 3227925) (lf 9371900848231422787630))) (node (node (node (lf 1138699) (lf 1144040757645852724) (lf 1138699) (lf 1138699)) (node (lf 1450145) (lf 1022413883174158368) (lf 1450145) (lf 1450145)) (lf 1117024664621465828) (lf 3359083)) (node (node (lf 5972893717) (lf 8265105227498765598796) (lf 5972893717) (lf 5972893717)) (node (lf 44535523106831) (lf 120955675049996) (lf 44535523106831) (lf 44535523106831)) (lf 132506789224625) (lf 123153624596487)) (node (node (lf 1351842) (lf 8486484175180238897236) (lf 1351842) (lf 1351842)) (node (lf 66526963769431) (lf 127553684439066) (lf 66526963769431) (lf 66526963769431)) (lf 16577650871) (lf 1117012562409111596)) (node (node (lf 3557187619) (lf 1080987064193646688) (lf 3557187619) (lf 3557187619)) (lf 8523538511) (lf 3440943) (lf 1008901982364893230))) (node (node (node (lf 9887797105876965343236) (lf 1008906378532208694) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1026937276964839618) (lf 1022421580158320678) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1958115) (lf 3252619)) (node (node (lf 14832328853) (lf 8486529206778466173004) (lf 14832328853) (lf 14832328853)) (node (lf 132506252353741) (lf 96766553096206) (lf 132506252353741) (lf 132506252353741)) (lf 13651122103079349665842) (lf 100059182432300)) (node (node (lf 126456052433063) (lf 1117009264142909524) (lf 126456052433063) (lf 126456052433063)) (node (lf 1117015867454570708) (lf 96768029491236) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 2056411) (lf 1144050653250650156)) (node (node (lf 65425170161703) (lf 1022407284762116108) (lf 65425170161703) (lf 65425170161703)) (lf 123709890961617) (lf 3391803) (lf 1026920777309929524))) (node (node (node (lf 5436088337) (lf 9371927874227233570870) (lf 5436088337) (lf 5436088337)) (node (lf 1908933) (lf 1044959920871243838) (lf 1908933) (lf 1908933)) (lf 7315497005) (lf 3359103)) (node (node (lf 2214780943) (lf 1144030862041055310) (lf 2214780943) (lf 2214780943)) (node (lf 48933972369477) (lf 5903651740395191353366) (lf 48933972369477) (lf 48933972369477)) (lf 8121131109) (lf 1008906378532012076)) (node (node (lf 11745452195) (lf 1080981566635507798) (lf 11745452195) (lf 11745452195)) (node (lf 68725718605901) (lf 127555160834096) (lf 68725718605901) (lf 68725718605901)) (lf 3416479) (lf 9371765740242601426990)) (node (node (lf 11511025036863824265240) (lf 1044959917650018318) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1859747) (lf 3490125) (lf 136347495546932)))) (node (node (node (node (lf 1335443) (lf 1144034160575987764) (lf 1335443) (lf 1335443)) (node (lf 12819292335) (lf 990874388038123542) (lf 12819292335) (lf 12819292335)) (lf 66528037642341) (lf 3514795)) (node (node (lf 14228299922) (lf 1117004865827618892) (lf 14228299922) (lf 14228299922)) (node (lf 51132458639373) (lf 15571116136) (lf 51132458639373) (lf 51132458639373)) (lf 17114718383) (lf 1144026463994478599)) (node (node (lf 2885984291) (lf 1117024657037197390) (lf 2885984291) (lf 2885984291)) (node (lf 5973401671) (lf 120956346138646) (lf 5973401671) (lf 5973401671)) (lf 7986798647) (lf 116556554731564)) (node (node (lf 8781505959783715618958) (lf 1117012562677792858) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 6510272591) (lf 3244321) (lf 963865986091106350))) (node (node (node (lf 1812062219) (lf 1144050653250650164) (lf 1812062219) (lf 1812062219)) (node (lf 5033746499) (lf 990879885596262432) (lf 5033746499) (lf 5033746499)) (lf 892971) (lf 3285391)) (node (node (lf 1269787) (lf 963882478765523020) (lf 1269787) (lf 1269787)) (node (lf 1712209) (lf 5903633721598635327502) (lf 1712209) (lf 1712209)) (lf 1085498367919390896) (lf 139646433460231)) (node (node (lf 1867941) (lf 9371927890719907987540) (lf 1867941) (lf 1867941)) (node (lf 12691900407449987498008) (lf 8560036935707285307424) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 13872496543863466164312) (lf 1080987063388209196)) (node (node (lf 100067571941522) (lf 1144037459111149664) (lf 100067571941522) (lf 100067571941522)) (lf 1843297) (lf 3309873) (lf 1035923580129165358))) (node (node (node (lf 5301985295) (lf 8043735279319965663286) (lf 5301985295) (lf 5301985295)) (node (lf 12027736546106338197510) (lf 15235072038) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1859787) (lf 3424633)) (node (node (lf 1319061) (lf 8855473095452583051340) (lf 1319061) (lf 1319061)) (node (lf 5839167571) (lf 114358739402766) (lf 5839167571) (lf 5839167571)) (lf 2007251) (lf 119852807651372)) (node (node (lf 7046766631) (lf 8855419057754612645974) (lf 7046766631) (lf 7046766631)) (node (lf 121510733373595) (lf 8560081975002093977638) (lf 121510733373595) (lf 121510733373595)) (lf 208915598770268) (lf 1008901980485484590)) (node (node (lf 105015777091751) (lf 1022431474018287628) (lf 105015777091751) (lf 105015777091751)) (lf 1013430876934635680) (lf 3522875) (lf 112155421147188))) (node (node (node (lf 1812111379) (lf 1008906380411404342) (lf 1812111379) (lf 1812111379)) (node (lf 1663051) (lf 1022431477910601798) (lf 1663051) (lf 1663051)) (lf 1957999) (lf 3473791)) (node (node (lf 270351) (lf 1080981565829988430) (lf 270351) (lf 270351)) (node (lf 48933972254741) (lf 7010483406417541988374) (lf 48933972254741) (lf 48933972254741)) (lf 8389566549) (lf 1144014369366392876)) (node (node (lf 26941055082509) (lf 1144031961553010774) (lf 26941055082509) (lf 26941055082509)) (node (lf 68725718556749) (lf 7969930293024530235454) (lf 68725718556749) (lf 68725718556749)) (lf 3383707) (lf 8043699246124900122670)) (node (node (lf 4228210715) (lf 1022401787740766228) (lf 4228210715) (lf 4228210715)) (lf 107598678076773038304280612) (lf 3342673) (lf 1008922871206674484)))) (node (node (node (node (lf 172037) (lf 1117015860944044084) (lf 172037) (lf 172037)) (node (lf 139650796011694) (lf 1022413882771505178) (lf 139650796011694) (lf 139650796011694)) (lf 13282196222757368004648) (lf 3457381)) (node (node (lf 12215050386) (lf 8043735291414593568844) (lf 12215050386) (lf 12215050386)) (node (lf 8707854109071898132676) (lf 82472767504396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129722499121) (lf 1008922871206674439)) (node (node (lf 12013854883) (lf 1144050653250650190) (lf 12013854883) (lf 12013854883)) (node (lf 103367511405016791359471638) (lf 87971265249306) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16712130791) (lf 1080981565829988396)) (node (node (lf 62125695672361) (lf 8855464099248444571744) (lf 62125695672361) (lf 62125695672361)) (lf 794703) (lf 3227943) (lf 8855419035764380090414))) (node (node (node (lf 11476770955) (lf 7896125297933001785398) (lf 11476770955) (lf 11476770955)) (node (lf 55531042021443) (lf 15235022880) (lf 55531042021443) (lf 55531042021443)) (lf 811051) (lf 3457393)) (node (node (lf 14698111123) (lf 9150566957436944203852) (lf 14698111123) (lf 14698111123)) (node (lf 62127843434513) (lf 5903651735997144842254) (lf 62127843434513) (lf 62127843434513)) (lf 958563) (lf 981880382318559276)) (node (node (lf 88858040197222780681601030) (lf 9150593983432754987092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 136903762043093) (lf 101165807632416) (lf 136903762043093) (lf 136903762043093)) (lf 136904835801273) (lf 1035953265466703916)) (node (node (lf 11363716796102272647188) (lf 1144039658134405220) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 6510288977) (lf 3359031) (lf 9372062977818008420398))) (node (node (node (lf 11678113930) (lf 8412679167994082541622) (lf 11678113930) (lf 11678113930)) (node (lf 127008023044291) (lf 15235153968) (lf 127008023044291) (lf 127008023044291)) (lf 8389533805) (lf 3187075)) (node (node (lf 1220749) (lf 1117004866096398412) (lf 1220749) (lf 1220749)) (node (lf 14698586323) (lf 87970862596116) (lf 14698586323) (lf 14698586323)) (lf 2023635) (lf 136347495333932)) (node (node (lf 3825606697) (lf 8486511197877514797142) (lf 3825606697) (lf 3825606697)) (node (lf 9224362949183415074970) (lf 8560118009296671146032) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1720444884563640382) (lf 1144009971319865390)) (node (node (lf 9076653869361651925142) (lf 15234859020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1013430876934635680) (lf 3227973) (lf 1008918473160097844))) (node (node (node (lf 12013723795) (lf 9371972910223507357750) (lf 12013723795) (lf 12013723795)) (node (lf 6107521035) (lf 1022435876628267088) (lf 6107521035) (lf 6107521035)) (lf 7584210991) (lf 981880382318559237)) (node (node (lf 221207) (lf 1008926169741606990) (lf 221207) (lf 221207)) (node (lf 102762974726246480931749908) (lf 90170020102166) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7852433461) (lf 981896874993221676)) (node (node (lf 1433647) (lf 9150593986731289870426) (lf 1433647) (lf 1433647)) (node (lf 121510733455565) (lf 114362363281476) (lf 121510733455565) (lf 121510733455565)) (lf 3260681) (lf 1008901980485697582)) (node (node (lf 172626681348122) (lf 1022421578950361108) (lf 172626681348122) (lf 172626681348122)) (lf 65427989127207) (lf 3424599) (lf 1144030862041055284))))))
set_option maxRecDepth 524288 in
private def p18665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199e1cf88528cbf2ef42ac465986f60d6232bc2e306fa0d62328cac901e22af20f8c15f03e1193e5ee8b968c9b0ed4429464b80fa027a322c4ed0aa5190627883310a6d0b96191832105ca027a31fc2e306b118de12083f48c6b0ec44294633865a14da15ac48b0569094e28a82528c5b08245d446238a9e30b210ec54d043918761f18c008c3708145e043f587c20fd2047c01f011d100e1f18402825b0084096412b804204aa122c0230489090e0118242848f008c123404d803a0132027c01d009d04fe014813e8127007c049414180520502048c01f0121095e015825684b300ac12c42558056095212dc02b04b510161f184048c2f199c30d45818ce2160208cc671023117d633886228b7f19c42df45e18c6e17822f4c6370be9179e31b85e8801f193c00745df8c9e177a2cfc64f0b3d163e327858e8bb7193c2f345a98bb616a211cc617047117f630b85fc8bdf185c2f746138c8218ca2fcc6410c7d17de32c86568b7719642dd45eb8cb217e22ecc6590c390a062ec82808bc717642f145dd8bb217da28dc6130a3516de309862c8b43184c2db459d8c2616822ccc6130b3915ae32f856a8a37194428d44cf8c9a133a2c1c64b099d160632284ce888718d422142818bd60a0211cc5dd047104662cc8118805b160c016457b8b0200b22b6c57b0059003e2b6800e87ef0f841fb43f987c20fe25ecc54d1841158e2a685628c2b153430a4bd18a9a2f423fdc54d0ff509862a78260976715345d945658a9a15922b3c54d0acd15862a685608ad315342b44b8f8a9a2e3a1aec54f06b90d6e2a7835a86c3153c1b043598a9e0d621afc54f06bd04861f78120881b0fac206440b87d6102a204c3eb08110ff61f483fc97ab153c5ea43fb88e20fea591c54f17b115ae2b5800e88b32c8c59c80e91599021e56e80e9165d011e274808708b2011a5fec0af00462ff2023c457008e2f12618c4d509ba1502022c04500b530be28084290a81152e234812902f10e762a5839d073223ea2a5c90f075e25922a4c54909a2152a616c50305be13a2615c50306961502614c3e3090a145c09e8404984f02b40f845cd972e17343388663173d309627a846507c218642dc866307f206fc17c8558984713d42328552984314742b14c1f837605e460ec5bd0b4f19042d34b9782d62e5a5ddc425091a12ca337c553177619ba2bbc5770b992ff617b8bfc9837082c0fc4c1982d608140fc4c1782d22f8a60ac1bb0c3f187c32085bc9827187432c85a4982316c42e94bad975a133a2d5c6710b55303e1f98a96981b054452a4bf997f200b22b1c48f0ac5302e33885cd03f130260f985230a850fee1f4850108520fea603c6410c3d301627a846507c209041bb83f50c3a1964601c6690ab1300624084028afb193c2be802c97d30b245f4802c97ff187432c86688c8f199c32384ce8aff15fc0164bfd86720244330c6030b1b19842c64bfb805a01345fcc5850af52fde2cb8110874b0da41d248bb92560ddc45d43a586de0db44504393874a0e3c1c8839311f90e961d289110746259a1d2c3a5075223ca5fac8ff075e25525f9c95d072e241a5f8c399073a23c25f7cbef17e2232c1b5894097e30d941b388aa97df2604460837112691f4e0d681b10fa5170e32c85c2925b13f4324c6590c92133a302c64f0c091616330858489b709c42a044d386d224b2228c4d309b61144216854297db06c45d84451885a11422bfc57f012218dc2c84bb9805a2ee43034be997d215f25f5c60517d3193c2f9445188a208ac259459b8c9e166a186c16903f90c1618284d70619175e2eb85db0c212f9e2a685250926158a5ebc51917ad17fe32c85fe97cb176c2eb46298c8218a25f1c20917852f860d8820703f119be33785cd17bf157c26381f897bb2eac3314bdb894a066c0ca4bd988ae138c1af4bd781360752129c25308052f5614182df06fe0d7a5e9cbb90059171e2cb864f0b8d172e30985ca8c6718cc2214bd1891e15823fdc5270ac1199627b87fa8adf15bc33245778aee198c2a94bcf849a0a7a305c6710c15185624785668ae715cc30a4bcd80fa029a2a8c3ab0fdd0c9e235855086470c9c26f83228aa315442b88bcb8a1e12042af440787c6101a2adc4f70ab5087610e856297930fac1f7814a8c5f15dc3178442978f110c33186710c5d183e2b9860e978b0fb41f7801a8bdb19042f645cf894a16ce33286670c7515c65dd866e856b0f8c2e785d30ade15c42d686250c66062420382b5088515d62ba85b28b5f16bc313c6590c4d18c63188442978706c40fc4bc182d62efe0d88200977b182c5ddc6710cc516c632085b08b9301e404b41f183e200b42e48bb98c6e15fa130c2e306b508ee29682608263046c098400b8476098c132829e8003002c00082f904852ede141845a8af32d342508b46800b002c0028001005a09542bc85e58cbe17925dac54d0a3a2ece24b821b0ac52ec65d785590cc615dc2e6864503f210fc2674baf886610dc26781f9175b192432c85d0975719c42e64ba98362144c1008ba79736157a5cac3e109fa11a45ca4ba587d20fea5d1c0b904012e861f4824d07f92e7e27c8b9d88da154a5cdc6731733199c2e74b97835a07e25cac12907f118c63338630972702e40fe4b918ce219ba130c3eb092a051c206423b847609825c7c5290ad1) (ReplayFast.packedGroup 6 0x2ac0034c3b88be30ea656c45f1a850cd6057833484ab00ac12a45cb815a172a64cc32f193132a60598ca8974f144c5d34439887232b2674c47b19dd15a62938568812702b40494c7d81560242241c52318f904661f3811884730f9411c42538906094a663c45d198d2ea62418ce88c3b14045d444518a1e1872224c44908a12e9e1048ba717c530ee61d8cee9a8715c467745e7815e179a6a0cbe50cda155269fc51d17a134f6141838306b934ee389846d128132ae2eb81fe886310c421b8caa993701dc0578c9a812706e40494d3988d609ec1b782989a6f09e414c4d358b6612a222ac4d709be15120cbc19711fa0eac4ae419787620e9c4834193832e11540c94d3388fe061a698c3e308f218ba697c423197134ae15e8d2a9a5b13640ef4d2b80ae2b5a5d2c515065a2e92694c45f198932d60548cb49a4f2f4c3038336810b01bc5fb4083810a020a030c03100c12e8623a8ba080c301840274d2580562fda658c49905a52fe6019806b17f2348a19ac3351962180a691c06b0526013a690c033009d347e16f835e885310a423884b2996701e40504c4b8a5215925f7c2df06b522ee015857c913f0a5c02744078c8e18942034661805608d46254595815632ca003c01f022216542cb858d0afa001c048457f803e15fa1d2c3a517de22ec1b98375113d0e961d28bee8bcf0244330833284ab179c5e9800304a9347623982a69a370c6c50d4d1980862f1268bc06313d534464fc80af1469250e20a894291b3104446c4c0d9a2230345244d15816602ac5024d1380660132688c15d02ae290252ec06700de275a52ac301053a093a02cca8307962a2a01dc03b00b129365268a5d02a62952526c16102ae2932687c3c3078229fa4faca01063627d2686c07717f9342e30985d303fd2676685899d082e2692685c413082a267a684cbab0b71284e015802714250f166838a39078a28d2683cd0707960f245444d0795020f1c53f4d0588820d52681c3e907de04ca619c467048230ca518ca3105ee28d22d0ca8f150e0f2c51f43c5878a28ca0d1c5a10345340621684b089b7137426a827309b533fe1da88f299fb13f41f981ba97eb15741c98bf499f701ec01ec03d178933e606080bf003533de23d85070abd2ee65dc83328237046c097475989f213d43ac4cf585820af43b84cc789de331a1bdc28306f60d72679c3dd085a33c625c82310a91334e1208cd299df144c2af4ced85060d6225dc017026512e625d8445097133ae23982cf096133a61f1825299cf2ef41aa4ce5835614642c04cd999b2128a5d2c47d07c610545d24ce38bea198a670c66b0bf2128a66fc2e306412fde2be8bf687eb08f41fa4ba18a0a2e820a5c14b03b916d603481a3009a16142da4cdd8abe10ec0fc42f18b7617dc32481bd05e214ea66dc53919b317dc31e4cd78a56102266ac48f0ff5160e309858299a70fd414c8cd18bde1882667c16903f13336207819b0949332e2078bc08c2f185c31d4cc984ea0c12663c41707e9331627c855299870b8c630455b86e6156a660ccc119861c441b4871699870d941b9873099831c4c393836d0e750206040807f09d1178e0b78145055312540ca42a18552112c15045cb811e07bc2e585928ad3124c2b442438486178c2c4437f85060dfa65fc4d109be0c1a65ec44508a60a9265dc1c10136029458a4cb98a5a12540a3840a996f18a42c14083810613a265ac0750121166e2cd8587009932ce03b80909963163404845998b32164a657c03b00b52f7e65686130ba619dc5ef4cad898a132c655c55f17372e6c0fc4ca9879601bc5f44ca78076014a652cca512760da44974ca586e60db44bd4ca385c60c92650cbad172d327e286850b10c932765ff83f499370bd404841d983b2029264cc413065a24e264bc46d09ee154a429c8530aa932561c58306992703ec56242b9857222ca648c4ed0aa931e62338c78991f09ec14d41e1828e0782646c07d0141322e0d581d29913059c6384b9382d62e4a643c12909fa0fda10ec529092e0872642c5090c91320e105816b1745320605c81fe98ff04a40dd4c7d8a0607cc2a24c7b8692150263cc24107f1110e02b8279031215d42214c7789f2311263ac51d0ac931ce0b48be098e3015c245818698df16043314c6d83622f5a610c4ed184131ae0d881fa849309241814c698a4e15a2633c169035a07fa632c53b0bee1742631c26d06153186141838306bd30ee61d867298bf119427a85588cb30a0c32c4ba988462ea262ec5250926158262dc2df060515c62b8855298b306b462bc55317ba07ea2fdc5ed0bf53156249852504ce09d42044c5385ba0c0a628c0e71619313e5688add0a6a2b62626c11307b9312e12185e300592e96129853710c317d4329466782260f7a125c47504962e92326c5030696151231ac6350c9a221231ac6670c69214e2b786548ccf199c3fd845310a60eac32b88688c6b18d443046678cce21ca2d0c5a10af53126021805e975311d45d44c47969a2d2429a8b3e8c6f119c31b4c4588da1562621c38907bd31061c2824d05ba0cec2828302979f11d45e74c3f8086016a61ec51d0ac130ee2b7855898730d242a4437f86fe30de16f8358986b086c2b3c4970acd30ce1fa8c2d85f617f43104c2186ea30062358558978311d42828ba9849a2e92338c5271765)) (q (ReplayFast.packedGroup 6 0x21c2128c1a909e2105423c8633080614dc42e82510652337a536c53105d60d3c1f18a6d065a257a5d8cbb11ba9376e29882eb12ca0d3c6ed4bb19bf237d46fe850d17621c9a6fecdf9035221dc6fdcdf50ddd37e60d881a9035a1f32682cd0504012ec616c84f106da2ec26fbcdf50e4d365627884171b2937d60b48c9717ba07e2237c27908dd16be2d781889be704f42024df1816e315a6bdc207036202e46bd4def882a100a6f6c20b172d304e22e819d190e304c2a54deb835a06fa684c1ad02d204a40ff8d09037d37a61078cce9bcf118c23087009bcb07fc6f1cbab0c31352663484530c7d306e21084b28353306c0d48dbc983735240d48de30406085c28384f112f61d5c244855f0ce615bc60d4de39046085c3d88ddd08da1cf2676c38319d907760a181dc9bc313c41d9897b1005376e1968b7a9ba3030414483609a933524278850712f60ed43f44d4989e235240d488230aaa198c39e8bab1b3706b40b48ccf1b0304140ff4d49835214c41758d49069e259c41181ad1b0219a46e84d818a160cb416b84f10bee36043248633135629b4207820b19721ec26a4c1a906ee23346cd8d4905c6318405b8823035a07fc5f2866d1ba32e7c39e4d9b82d21cf26a4c1a91b5525ee10781ad0862352466241a9843206a23d4c2830c7d06a629481a90f36158c3d48be712f51ea65f387a8934b200c6ee87928f5314a42b1821d1bbe117c685866b0cd2198c31485f90a620bac1a784f1134a368416b832d0a1606b43248c8514da082c3d44d0b998a306e64b86d8934b23cc38d895f08fa05a428484151a62128c155840292ab17dc2788509082a321417685368f370b8c63484531b6d0ba60d68c6f198906a610c81a917ce373c4bd82e908be1e6c0d6880f0fd20e8c401479b89e21e6c16c836d0ab219a4642895512bd25ee4d7890f12ca2e944d4495587462422174c81d035a0ba23cdc72712aa25ec64b8d9b0cd10ba64be82d905d115a65d58c8085d313c439b89a5192e321433441a9843a37446e785290ad213c46858ddf08be1e6c1b685591bb6198c0f181dd05d206a460d4ddb88be13c42ac86690bee362c4bd83ab1211306e5d5816b18351e6e3cd8ddd101d37466e7821d02722f9c2788d0b1ba20db46ef845f0ab219ac33186291756376a6efc737103a1eac2368ddd8416193a685c9810e7620844d7890f0f5e26a40d68463017209f41f18d0a9ba31c9c6e8880f19c62e7a6edcddb080a2e4c3d44ddb97261eaa6ecc1690416375e0ce8c709bab26046e9c3ab121d37464be840512f5373e29482190ac52e4e1058b929b9b232c48782bb135d370e6e187de9b9713c42e88be50bee19b46b089651b930ddc6004d878366361a6e3c63f08a61fea6e2c4531b69370e40e82bb0fd137060b48d4c9b7f2f741864dbd936e36ee1da890e9b730ed44484db786b203541b04db585c60d826d9c2f10ba12bae5758b8b05ee2e0a6d8c4890abd33fe1d98cfe9b5f11ec22f85708ceb174433a4dad8872133c3248be50ceb19d466e4439887e10e26d5cdab076a0eb447f4dab93060eac4884d419a822e5a6d4c283070618fa6d3c5270ac936965a48ad901de2c526d1c32d0e35368640183b10fd13626196880285d31e6c1d5877e85cf0a0c1c18c6116460b9c1748d8908b5367e29383209b3b108465c4c8587c632120ccc1b109ee06626cdc4f71b2f0b5c6c0419985ae365a090c013023b06cc0908143023a114c0cc4d9986321922666c1451999356e1b68d5a9af3147c20441f78c16117c1b68d7904fa07dc6984d978a322ec26cac53705de331a5f6c50d17d9364e1788d918cd215526bcc2d91af10bc628681ab05e1101623c84150a12101266fc52719bd299e0d58a669b1f01dc0474d8d803e008c17f4d8b882a142429c4d8187c636026c4c17102de006a6b6c4fb08c235b431b449b848213ec1f0827b06d6118460385ed0c2618dc24d829899a333446474a6789e216ec2fb82f1037a14ec17a8a66991f0dac6474d87836a006a319c4f10c6507f61aa844103f935862788d609b0b11f46c246338a1618ca6c2c2bb0945185e30b84a2995732ac6b84d838ba20d5421e86489b0314543244d7f892614942054d7d80f6025a6bdc60d0c2219245f2843f04010bc627882f09ae30dac6b84d7984fa0d526bbc493081535d609c840a89530a3c2544d738032030a5dbc473176d11be237861290c304f44304d7185b209ec1aa4d6f83a616fc3294d6d8c2e12926b5c5810c3135a62228d6788a60a7a6b2c47f0949358e1be82609ac3142c196853a9abb105c6ae4d5f84be006a2fac411138114b62fa86388553051c15441e18a5a07826aec4151375356e16c83548333016c0cc48618a1211e420a840510c214e26acc2d90c8d2e962788ba487fb04bc1fe4d5783a206142e2c5b10b89333624a8195199a102a090c16f028604826aac46509ea0fda6a9c37d1a9f353c67c835b06ba0ba46a8c2890035353e173828706b135362a98bdd17c1342e0b584851a15352e0b3854a97b7125465c8147081e2f6a6a4c5711817198c21d8c0a9a8f08ec1348cb89a8b13f420b848a9a870b8c32c4cdb99b61292677c167033a2e7c2a585a98b5219b22b8c5710abd193e3278cc4999f06b46674943882e250a245c1e70a1a14e2221c48b0885101e1f18406800f) (ReplayFast.packedGroup 6 0x160c37182071be9319618a850d10721d440f3820718ca333a6d1c46d178935ee18a88e30b061f92572c2f315c933661b888e299570e7c49049f188f2105466c495588be315a395c47d057a128a31ec479094516be0b48caa85db0bb466a82ed13e2149c0d88d7b06c616bc1b98165022631742b0856507b611dc10182b71bea1cb422f863d0e5516be17689f10b5d18f620a89550c7a128a2d7c5270ce215943fd8c5d040611dc2d74d7b85da27c429384f103622ecc62e87fb0aca11dc10185af1bea35ec22f85590cd618a43958df30d7d35ee0d88df50e5916be4c9898d120a1e8c02b8df302d604f42d749f185b213c428689f119070db460c49f18a4e368c1b2816502262ecc02e8c8313e228f2641c2d909e214340d886490ba20eac641878499b333643204c29882a30a2429c8170b0714340f388530a750bb618a82ed1af6266c18a85829af7374c33b850d09e20b646bd4dd3862a368c1b6836b11c6372e0898c889b470b646c4c4f10a1a30622c1cd891ba50bb618a858305da266c4ca845f09e210fc6a642ed862a160c4cd84f10a1a06c46d18ddb05da374c33485f71b95376e27885810cc6374e64b87329b9714ec0f388169b470c542c1899b132a117c27885591b13198c5d58c730e65160e278850d05b2160c33b8d7b86ca30661038c1a8b070b6427883150a1a06c42c18363071236242c1838905b213c418a850d11c602e46bd8d7097db06c460c4583862a368c2c182d909e2081c5f6458385b213c418a850d036227143a8816908c6248423e827d1526160a6e2c6550a7636ce0f388389b470db46c14d899b1236562ac8c0108be23726c4c6690cc61924305843d0172356a6c1c3ab124135de0b581f8924f0cbc4934d7588f6128a1fac40f07e90f3607383cc9adf0e045f74d678052009c0ea47b3833a1eca6abc4ef0362079c0948ccf176e1742245c4f309150d4e26483531a1705a4231861299d70b043eb4ba788e60b3c13a826d1ace33aa533c09b0e4519d611e830a88732e645334315874210e418a8ba68bcf098c18444398a1a13b465d431589e6143410481b11b5a19d42fb85c30b7610e40f381bd0a76074c03a83150bcd10e627884391a162e9e3708169174e121c3f84d0b8a1a32ee0d882090862154c65d8ccc9a0b112c22984b299d314ac24a840a99bf0f6413883da996f0ed44824c2987c632dc6144c8987122c5616783da8b9b0ed44804285833a3222028c051050a0a920d4c50d03ce06ac58a4165835219dc0b28cdf04361d9443b82030dde17343e64cdf835219dc43c83b5109d322e0f38c8a99b737143fd4cd783ce0bc421b84331b662f82666c4310ae132ee331843b17562f8a656c16b1795327e59f80ef15a131be24a8cd6983706c405c8d7b1b0634125e5cbb103f12f166398bb197ba1562193c48d064d19de33b8dd30cee0b640b2820309e20db45f649f181ee27c233bc1b102ca19dc1018df713012c566b78d6094cf02dc30d48618272074233bc677162a2ec4430853105d60d3c0d4873b12ca0cb404d8a67119620840b2820303ce372c667486182ca086c1718ced135e379c29381b10a1a059410184f10e761ebc0b4819d08fe20840f3886119b6355c4d4840f027235da5d8c6770a620bac24787fb069e25941968cba962b19dc6de42f189e2079c6628d4d0cd210fc178487188be13c42ac86250cd619a460385f71b2919de33b850d02ca080c2788b1510e2086c6ef845f0aa6198c5d58be118e605ac3604b1594e625ec40e4a7388f632b2538c4930a4a35d2533cb15134b2f3469e467782ca088410184f114e22ec42ae821b14e6155433486770706299c2358199134919de29882eb069e2e2c33b8d88976305941018bb110e12ede2dd81ba976314346f04a71840629c466a887094e30ed45384a7386ee0d8c0b282030a620bac533828310e2086c31f834f14e206c46fa86c10e360cb402b805d15b121c6438873c94e321c43844a678e0221c60d88df4881b357c20646778a1a079c533462d88be1562312c3e118de317a21cc1e7041206c4283867508720bc2128c169174d07de09e85d10b8607420b2c1a909e20594128862d0c4a21dc433836d0c2a21cc22f85590cc62f9c43881f7109d1896103816484a306a4312862d040e21dc42e850b0c2a21cc33b81a904a118b631281a90c5a29b642e8879075e213a33bcc970ddd18b63128209136e259c104862d192e1cf2316c2090cd217dc6b081e7104518966d381a908df081c107887882df05bc6664253890e15c20b2cbb102ca094c6ed432788e2306a129c1a902ca21dc2868253136e29c439d8877121e121c2af846f0ced05966fc81650a620bac316416584a637e431281651bea1cdc39e8ce908be19cc2b78d0a82cb14342788a73064e12346fa8bb706ee0592193cdf505c60c9c1bb8bc48c4b37e40d48dfa84a737e40d484f117ce369c5368bcb1352259464f82d70c8e189430a89af082a094c4874bcb8a620bac6d3862d869e2dec6fa8da288df0b8c0b4862d016e3184487846f11952ede39e81651802198c5c8855f090e1c220b2c2e30a9e1cf4380870918c22edc24380b702ca18b2193c73d0e6a0c9c5e2c54f0e7a1cd438084811796318433980b7018202fc5cc862d0c362f140b286c109222eda128c66b0cd218a42fb825117ce))) (q (q (ReplayFast.packedGroup 6 0x2142306cd71177a0bf22ffcdbf192d12b6256845a8bf7117c2028ce30ab116fe1a485b78a0615122c9c21918e905d60ba829a8b0703d456d45738a42151a2adc011014114ee03e80430185133e12682cb054112ce10c8c4a88430b7c1bc8358883b07cc291854488172dac57182f716c91026178824119a10f9e63b8129176e19a21f2cd5517fe317a1e6c23d01120c2a03ac0750afd0dee13d8612863f13ec63c42fd89ee3722178c4fb0c6d0bbe2348c8685db11a464381291829097623984b283ef06c40fb8bec8403080c30a41eb884214ac246825d081106a616c8c828333081c0cc40858c1a18443248be5087e07fa01bc1c10362143401b820103ce06a404281eb0cee0dc41b987e284030b5c2788531040100de0d48085006e07ac33b837106e622da0f5c08506c6044c66f41a9835219dc1cd81a903d508066b086550c8e07d453541a985da0b5c278850d036206a417781a905da08040d882f106f633b405b8c5d186a137c2b282031bea0bf41f183b10fd50bf616b84f10a1a06c42678be50c361ae2178c08503520db417683b10fcd06a617681a907ca0bb61008085006e13c4176836d19ae14340d888010226317461a8659191220143aa82d51852201a176c201010a0d8c01b84f10a1a06c440581e702260f64194853b0caa0bb46ac864712b60b5467642ed87c631544b5420184020b5c278850d03620f3417682ef83ce358432a856f0c8e10cc66242ed84020c541d887f2840300dc18a880d19ae25da0f5c0850cee0dcc198803709e214340d8880b040e079c29d86550ca62e642df8ccf14ce074a0d4c207013606a2042c08505ae0bb416c8037100207ac16a820109e20bac286853103820bbc33b834f06622e2c1c187db1b9219a433185c30bee2eac32082f1100e06c462e8c350c2a20143aa8203027a186c07f81d485e3105462e880485df0df461a835906b60a2402f8bcd15b6042458b42ed83d6021426484f103ce364a0f5c1eb0cee00dc04282d7073e23ea0f5c08505ae0b6401b811312b607a61be8cde810b00dc27882eb0a1a14c417682f105de10cc2ac86690bd617fc2fb8d8d0a7607ac0f48085063e2a34549834f07a20f3c1db82fc810b13c428684330ab219a42fb853b03d207ac1f18201006e0bac2988a8d15260d3c1e883cf076e317451e8a850d4a0212177c4f105da14340d882ee85fb28f40428a8485e313c417681b10a1a00dc196833102ca0bbc21983e315260df417881e718322002178c4f10ab219a42fb85c3040214340d88539081e0bc4249852517ce102c101886085e300dc178880485df19246c842ed806e13c4175853105da0bbc10084f10a1a06c41f382fd0c8d0f9e176803709e2143432a853b03ce202c1f2c3b10fe10bf61f18a9306fa317460c898c85df19dc1a7839b0a1a06c440581e70a761954546864685db00dc278850d06520cc4196816502260f641be82071836256a100c315006e080416b83e509e225dc2ad82d705da25dc278832906620bbc1f381651172044c1be8dc908d60f7c33588fd056e17b469b42c38bf60a6a100c3e5093213c428681b1058618942b985830c7e10fc1f184330ab219a433185eb0bee2eac17e853b0a6e07a420e85b703d6164c0478077040118fe286863f058613c40d885730c9219a46008d7a8ae713c428681b1058618fc01b8315065a22e46e486690cc6192420dcbab0ae50b0e01b82eb0a62197419682c3069e2a3420d465d862a25da31fc3e507ce18fc1cd816507122e9c5c5463f862a00dc1f2863f07cf0ca41988165059e0e2433343e5862a00dc1f382d707ca19dc198863f89e225dc2adc58310190f9e298803705d60f941a7867709e214340d8855b0c9236441f3455b86622a321f3c1b10a1a0c541f28677066213c43238dc487cb00dc278831507ca156c6ca86690cc62eac1f384f10a1a06c42b98648863f00ac013831e8ae710fc5f0455b806e0c5416182d712ed0b0e161837d006e0c544bb8a93083713c418a850d0362191c32a8db31ac10806103820087cb044c161837d006e13c418a81c1134a0f341f283e785ae25c422f8bc50e490f96278850d0362155433486630c922eac21f8a37142e06c410380e704010f3601b831512ee081c04d81a910710b0e27882c3062a00dc1768d8912ba0cb442942ed85b20b5c4ae42c389e20c54286899b05b23062122c47d124100de1768c65006e0d8c6e3403798ca33546328c5d09e20f3431f86770662160c63282ed0a1a06c42b9845f10e2156c33485f70c8214ec20d841503d6149c5d982e31ba233b4103845f0ab6198c5d586690b8617ac0d88df51ace1b140b5847f0c3602dc6da805f05a609dc31784c907ca0f9c17e82fb1b1a01dc047858b0b2215ac2f08bd3006e091416189e88ae718fc33b83cd09e20cc42c185728c7f319417687fb08a6195a2b9c39f0fd90f366328cd505da31942938bb309e214343fd8c5d08a618fc1be86770662376c6ef82c108c227c428681b1105a1edc0f382050a761954329865d173216fc2b9861b079a074a6efc2ed05c633b46e94ddb873e24626e9c39f113131966e984f11bb619dc198837318c9376e1768dd306c613c418a8d4302260f641948c6506ee335c3f24dd39ba60bb40e0811306fa2d2c130864b01e62c5a6e9c677066213c418a81b118ca) (ReplayFast.packedGroup 6 0x284c4b689e681a70fa41f58c99127502c605983e907d602c41c289430d321a6c65440b18d121a2c01640038bb622ec001825708261a9c35083850d2502a6187807d016629d41358a7700560c6c50a8c8d144a056c5498a02811f29d4135807d01c62972039c0b3066618042f2807300de01b45468a7714b2096c535840080e70ccc3038a5104aa29da02cc26314e900f653a826300fa29d41358a8300de02cc1f483ed14f600ac01e89dd003a15b42c28059049e0a2c0278061005e016c4f7405980fa02cc53a810f04d6016401e89dd150601bc53d802b003a15b42c682eb06022ee4504830f015231f403980a0807b29ec015807d14ea043c1358a8300de016405983e907da295414e8a09049e007c175803c809329d4087826b00fa0fa41f680b1026601240478a8b1506277402c806f14aa0a74504824f003e0bac1318a7b005600f65dc856d0152163401e85951455023e53a810f0266012403e80b104d604d41758301011e299453189d313fa0f2c037801f04c629840158bb90ada0c6c2c68a110b2a00f4510408f821e29d409a830105d604cc02484dd09aa151c03e80b104d60e1c04782a514fe28144ec806f01a615fc03b8a26854b14d409d83cb01c6275a047ca7509aa043c131826b09ba151c03e802b14f229dc1e5808e82b701dc2bf413594ea043c099804909ba13542a3807d04d60fa41f6824f053a27644eb89d30a6a0f2c1c4813a82670fa41f7813502c605740998a42826b0fa41f78a6902b601ee0998a488093024c03e80b1009201f4033801d14ea098c6928a7a809329d4024809300fa019c00e80b104c634945304049812601f4033801d09ba13542a380b114ea043c1f483ed0092023c5028301049e098c1458a791176161c03d408f8a6a04ec53a83e907da04d41c4824e8093024c03e804909ba13542a380b114ea043c0448263011e14d409d82a5026b0e1c09d408f811e29e2049c07d14ea09ac687408f82c601f4033801d14ea0fa41f7802b117615b42c3858d011e0bac0498135148d023e00e856d0b1a0fa41f783ed049e0a2c0278009011e04cc4d6407b809e018401989ed00f6289a4e7cd03139d2a4e187831b19662852528c2c717d60cca087ca7504de29d4135810e93a301b403389d0933b039c4e64029805600a4528410f80fa341c087844f088e0f7c618813b0962267454b40b1816602c45324a8d80de345a53ec93b082624e2054ca8b1a3629ea03eca3f14ea09b453a826f0152044c223844f096230c454b807d14f927ce65789f2815309ac53a4075815201d2542c1db029925fe54b897f150d26a65f88bf480fb2a1c1df8a8e807b01f401e4949994a26a44a48365131929f609d899d87d20fac4ce4a6b83162f22533c6550a6d297e0c68c4893cb018c03689e494af07cc0a64a538826104422144a5894a16cc4b5493f89ba135449f854280f70fbc1f6804300f6006a51ec169179528c653b8401950610045294a1f943e2a5a0a6c3eb07de053250fca57080229f24fcca3113f126f66868a1e92e326f44b88832946f211c456803711c1285e1778de3199d0a961f483ed049e0e2415249e9847a0c224e1c0e1060526d626e84d50a8926ce1b98375115917d62fa89be8b9706b4667816901d607fa0dcc1b90b9526461f783ed132126b60dc8a46934f06b40dd499199f22c8a4bfc4a114bd24a649488ef074624da152c45709c60fa422383ed09aa09ac13682a5060e093a4b8c1290e9525b603e8d1892c7246c1d8897092bb082c3dd493f84ea151248bc167182524365998aa302ee2cea464c165027521c65a583c31711214e5a58b8b07962e2240fc33f0a811eb623584ed082a33846004087810e2d32212c4251af11ce61d983b511ed1ab629186228d5701e404f45c597ae17140c446319b6a114c6344443922e0e7c48b813b08860eac4c84185890a06122afc169041a125e24484bc88ef0dbc600444386fa110c4e183b5122d110e48b8dc7076225b2186c20718d904ee4d9813b12c60ec4486413b8abe26d462e89a707c6214c4bf830d0706232423584970d5a1aac17187fb0ce233546e8890d00be114c23b87ad12ba26b416980571b6a05ac31882bb01a6033c06584430b5a2acc54d8ac7027631c4055806917ed0c3640f80b7092e1ce41868be50cda21c240fc81f10a625fc50b828309f21ce44f48bef127d285e39c885312fe0d7c16f893f092e207c4f8c1ad1be927a60d6846d02d2232424b8377179526962368dc083ef145c0fb487587c211945e38c228aef15dc0ff466f87f217643348c228abf15742af846d0e71157e4da820f136a21d44da84bd02d21ce225ec66f097a130c5cd44bd8abe12f4337496b88be154a4aec279121921d6243890c90e32e7c40f4185840a2fb409e8c110309218622f864e90a70eac4864431886233346058552892f125c10789b4892f125c10587ac892f080c24b8207171e21d2405c39317e520165ee8d768fd70e3c1cb89048fc70e7c48d475596ca0fcc5a746b9873e241a228c41308a11a960be806902f1171e198816483df02c408885c703dd05d622081748cef0da41b6893e859f0b3c62142ff85b209041b582fe8ccf0904668831e8cbb06c45d68be28cb3044c1ed4653865625ca320c167033a34ca31fc411175118de05c860c8c4b144c65d4611876a)) (q (ReplayFast.packedGroup 6 0x21d600880528d732c640778adc82af0e5435c415582aa055c0b0815316b5055e0aa8b5502ae2d7a0aac15502c6057c5ab45f382ae058c59a45f1966e055459e457f88860b0415e8896819f2bc458d80ef158102a6054810101d603f455b40a9815203a40738ab8801b003408180ce801b2afc0848aee80132ff417b8009001a090a159c0ad0afd0a4e1598293155e0a44554429385260a545c142b396fe2aac14b8b88855b0acc1568ad48bbf05a425e455f84fa11f443a453588da157a273c1630a6a349a000c29100d60b1c2f985f10bbe1614000889e89b3136427383028d470f841f185990d461cd2313c3e1035a14546b58626836f004c0db492d96560f0c58f48fd835a06c43ea47c383621f0a385c2c10e151d16102820d108d1d0e59f8b7507962dca0dbc011036d1d061c887f28e7f05a45df472989f613fc414471d8f560aec3bf470b85761c2230fc2a50c3e2e52378cb251656128459744258ffe109438c46db840e211a35dc3c307822e1a2e2c5c50d7508261048879040a1ec2104c20d04121d92361c2210a8904460d68a17199e103c2e985d10a92301c2dd81e30221199e1cf839b11f9116e1d08cfe87270e4c4d486671305063e0c7804508b51aee37b82050d99171610682090d7501f6291807c8b3317144968744850f0a1c6a84151869a04b621682d119e1045608a8151025a166465a465b816e35ba2e2c5c509661bc22e2cc5d0e7e30d43618485027a196c3a1851d18ea1584101870b08a6015c0b581b1031217142d6871d1732186c5d180b71b6a1ca232dcc350d86317439f813d090a196c66a86150e3a080c0b581b11285196e61a86c318ba1cfc3a084151be618a432d848b0db5250e4a185c4928f14945d9494380ae1c2a49dc4e9060608f4001492d876a1c2a313c41105dd0c4e28586270bee321420183130a6d22164428847058221e22f7c2d904f6090418f88bb0c420efc2f7829891770904616831e8c7b1184160863c903f081418543e587ca04a4382480b98c60c1a0dcc077037112a623085f90952184a353c06b1a41090e691829304851a8e28f84230a02150a213c51f084e30aa350c4cd03f511de13d847706de339a34dc19d1ac91a6628183490a3a1512161c01d00460dac13d846105861a62210c453084106a628b81a88ce719cc2b7896a8043008401184fd07f11a6616c8d8c8d2706fc60e817c8ceb138c33a80028ca3194408380f515f50c2e0d6830a8ccf0edc4054175886e05d21f3c4f907cd06a627b81a88093149c02442ff89f60bfa204c4670811199623386668bf713b42fd41f7840a07da176c4fd05d9198627e8d088cbf13e46a0465d80461982086c65d16860434564465d81f203dc56946058ade2e640d68cc5086e07e22edcb1715b603bc5a545bf85ba0cfc2b6459788ba117c43e4247846a091a2a3c5230a8d165627684f71265163627684f90cc915b62818306892f17dc2e1850d03ce122c0e8840f14e112362908503103d10964a3846912a61a8c200ccc502b705a40d6812909fa11a433586690cc6169c2dd8bab02f21a944d381bf03fe057c056815a866717545f2860f0cda0d5421a8556863713dc1b6865f1ab50c2e27c8cac856b0ad45cb4301833a352a157c45f1bb906160b58184854b13f463f429d88be11ec0b4820f0979093e106824e84af0dd41608b8884ab1234212424f82d6125a119c20d172d043e0d6810e842711ec1098c3a80db069410b806c83b709041bb81d683b3083c4f841d798ee2ffc5ca4075804e01d20c6c51309f232ea0c5c50318f50536289865c826b079c0d581ba826704a41f2411199fa2e52087c3e11259034e22f8556819f03fc55b40b189a2137c18540a99636324c57b40938a4e328a047c46d147901f60f985be80e713ec6194067835a13fc1bb846b00cd01be1208b9480db07cc1194067976207ea031c20f035a333202cc18b034d012610c8564800f119c669400580ce018c00389c9000a272c61f899c800b019c0038063139225b40338007139a001c033800500c6272401e80eb13a900f60c6805c800f018c4f9400593a232bc4f2400394ea09b453a826f000600140ab804900fa001c001800502ba0124542814d03ae01f46818a4501e22832003c007149a283c0738a1d01de03c44f18a5f149d001e5428d031819001600180491a0601f4606814d03ae076c53780f11435000e5478093009229d40878059005201f405983e907da000c145824f05d60c04002803d00e62ee4187800713ea32344fb80eb03b227fa003c2eb000d00f6071810e800b29d4135807d151a329c52e400394ea043c135805900fa0fa41f583ed000601bc0368a8d14ba296414e8a6b049e28c41c388c48007043c53a8049007a0164001802900fa02cc002808f00e6277c2b685851a4202a450080cf144502a613580a9019e28b2054ca0313ee0abc61f89e0811f29d413583e907da29545018a01055e32bc4f0400580920164014807d0166007c2be8597022201f2001c02900fa02cc53a826b07d20fb400182eb049e0a7452e80730ada00b42c285dd058e29dc4eb8d21144a013c030800513d60c6c4b68a1480e7008400e89ce805300a45428a12800701f40598a7504d60fa4039808f01520b1c2f985dd0b1e181419c80030162034c1808a01003e16540168a23004a) (q (ReplayFast.packedGroup 6 0x192628c81b10c91194e1d1890a823f047c0a4444b8896114c25845b589ae137c2a140318062060c2da44e389aa138c4f480028663225c1988652912f249c4a744e589aa1394271893a8d771aec44b485395460f2c55545b582be16d235dc6bb10a5225e35d8b4890e309ac1824853877e2d1a080cb1f159204045a148318fd20ebc40147d388b6259c1d889108cdf119427a866e8f5b13e40d685768e8f0be4574430389be0c0a3a2c2070ded1c2e107895c8de306743c746dd936633644a9412f88da04ba34dc3e1035a35ac5ca461782d20dea1ddc3bb10a517c62f88b4b07822e2a1decb7b078e2d0a124c50304910eee1dc83bd07762d122f8c3b9077a2d2225bc44b08a612da1b8c37106e60dd4453437191b60dc44a543c3878626da2e7c9b1062a21ca295c7450ef50a5e00182970522275a1e6cb95079a06fa278c46d02d215da078c8cf09e203c40738b2689e32bcc0758b0a894309d413884b8888b082c32f43cf835a1f4c6e7883087870c5443b438d89e613c43fe433d933e090446342a1872a07661cf8900837313e43fb4195836206b43e5412f88ca1662067c9af03b21cda04fc1291756309204bc20b0f61004e0098195045e0f3c61f8045067a01641c6809680b30b8c6db4013832a0f3c206822b045e09c424c805904ea09b419e82a100b632bc04b801300222764070812f0076027c0e08dab088a24b41e18b3f15be033c0dc8b32888b2d1c0768b2a881b149c2f843f790e20eec1de8b468543034406a82a081a7117c2e780d287a308bc4b643cf832a088c117810c85cf117c69a80d28207040c56240fb81f60b9c07e810115790b9e561810715e903ee5698b0d01f62ca2159c13b02ca22820cac27504e2065406a80dd05650b4e1568a94854f30fc03a419584ea0cf4138819501b20344159419584e2272c1a2826d032a0a841de813b02ca0b4a0cac2a7019209840ca42d385262282159c2a701da1bc204bccaf00b60394008809683bf361c0ef42ad93220e92114c465128507d6231869a838f117c395406389f2018a0e2c4790f59069e2a782e681d314ac20640db95b62d2c0748b2c80eb036c03a41579b560e840ab419584ea09c413682a113990556276896a81ff071c0e28b00818f185c1fb40258e160092034c445089a0652032c2871a3d007e00f8c26807b11742318598807700ec58f80ff15f500ee07686dc804b23644694001893200941388c35000232cc01d827500ba128201dc275186a01740008cb3018a26a2000c06900ca00ec01e80c70001036e07b80f3157900ee138800100ca09d42508c350075031e068800c80cb000403282290aca31d426884df01b6044c631834e80cb30d413880010076031c13a89a880030194000899d0002042613889ac80030004034c4b30149000624c8001004b30d40d34001986a09d402e8069186a0194012805d069e0edc62e827504ce09c41e8826d0001009613a8025021209c406a889e8213009461a80e5189201a613884a0804b0bac62e8267186a0194138805d04ea009413689cf0212032c25986f1029e07d403b815500d1042605882250ac901d657d8109159100f601e856700b900064e589cf13a60b4c14982ad0002225c4498415170901a64e989cf00ea01a40358b6880eb01d41598b0685a72c4c0848ad680cb30f40328453088a09b44e4406598ea088c0328bb518920f3c646834d05a5127e44e83b111190b4e24c82d3093d0f3e13a827100ca0d2c61e845318ea1474113854309ae044c06583591399019663a822300ca0d2c3a38c3d08a6135c1b0853d18ea275410c80a501ca0f3c44f49d589320b4c4e64065987a114c3a384d706960d8429e8c7504522ed402e827104ce27544e986f1076e0f4401989cb00ca040c56b474798ea088428e82c784ea150a032c9d300ca0a5402785890bba0ab416346dd81e62bd20dbc1b700bd1b1636e86c50c9e1d1a4cec38907160d3a35cc6b9169925b6111865089430a9c35c896d0942267224fc49f13390196035807100ca2a6224fc49f12d926764ce8b4693c32cfc57d81cb167127661c189ad84da0a82023c4d509ca138c02349a98de226a44d684a1163203ec56e49d584ea27361c689cc93532b5c59580fb1625227e15386f101ce227c4d484a1163127464e88b1f15f603f45a149d3954a2ac42508aaa93a3274459480f115e927460758c50939f2b8c57684a115cd27361d289cb97122db42508b8c8af32db457182f916c902a605480e4801b00342bc8ac301de2bd22bcc0e901ce2af2153c57916750a7e2238457053d01e62238457054d009e03c80a2804b009c01249c984e20a8a467caf9168203f458e47b389e6191c533470b882e1054467455f82d2157a381c36906ea22fa015c7b30b31009601580248da312646e182bd19d5005600a8d728ceb135433a41cd838e07345ac449f893e1c740ce870b0e06377436840a9995e02a400649a993522c922bfc4990afe04ea4d6cacf164a03ec58149a99676039c58146518ca22b4c5a180ef161917ce0098017018517c65d9805c819f17cc2f840a98152033c07a80f11569269e103876e933b2b5c0778b12894b117c27684a492db2b3c59d80ef1605250e61184f519391c063858701057a1be244fcb2b113e2d1a38ec49919ea1c743bc489f81ce2c4a012c0251575) (ReplayFast.packedGroup 6 0xadc0e28817131e0abc3d2826504750b361be838911860e1c49b82d310de0d8c16642d38a4607cc1538545081e1404602898a859b13dc6d18732858f0eac44d42b38a1a322a14bc3ad052d0a9e0f98548852f0e1c1c4829712a6238c05c8839035a16bc3a84297870e0e241b18297054e237422f87e5055b02e427b81ad0ab20c6c33184410ad10a9e31b8296854711fc173429f856e313214bc3ab11dd06463c780370edd01ee1d9807a82070ed4081418f80ba06440c74291989201d207ac2a70075000e00180f4831f000c0c7425980061ab2041c0030105020600180808493000c3114243800613a211ac46d08d61c120d4c8f5109606a447240eb81d6110a0e1c23504b1056627684f712a1054e2768316824b256c1d8890482070ecc47840eb932a0c5443440e189da18b433485f708f210540e185fa8167142423c8dee81570f8c20a852c812b21543f881e7123901ee1da88f880f301e403d8103163501ee07680f7158101e610180ea80e31224201404789fa1a6a005c365001500be1c284ce80530b84124402589da0e32011c4fd0c4d002e27d85ee801311b42ef400589f622ea001c00b04e201c44c880ab00120014001823d053e00a41d2400b815601c44c884e109ca00240028003047a0e9406c80788013044c002c071000608f4002800904e20a7a004c00904e20012004c0ab0012103c227844700160a5c2588024801701c407080ab0046037c33a4009800a09c4002800900e219d4175800307de0fb413a8a83012a006c01780df13ba090c11a826714f50026055800501c209d451d800904e22a0a004c00900060a441e482b2800b03840388009000608f427083e907d6139400284ab02b201e4005807b06e60d940238cfb164600241f483eb132e2524209898880f7002c070800907d6138403884e507d20014255807b1322252420984d3128901ee0388009129e19dc4c88932804701c4156400b80e2038400483eb09c213941f48005095628e41e08a88800b0a8c270807109ca0384001802307d2111c1f58a9114762a2c002815305e602cc49c869f132224ac4a083a506de330403d8bb90cba0c3c0058a7a80f70fa41f7812500f50a8e0388009000608f41f483eb085e0564166829e82b3138403884e505a603860ac827101c1009600483eb07d200944688a5311ad056603883da81c301c41ec40ab952a01c606e80d5147e03b4516402981ae19d2004c4dd09aa00a40048542805301c429f802880e300244da404782b2000a004c22d001100a626e84d5058d0026004822b127d00260048271088e113c05584b50052000c11e829f00e20fa44bf8a951a06038433a80df052e011c46840e186e20a8c49e402981c200a2151c00307d20cf2014c0ab09ba13540148542815709d4004402981aa00a2023c003181e292a014c00904e2002429f8d0304ce00a407182a3008e30340018023147e2a1c5058a2d13be02ac5fc42a3801214fc22784470962000c1f483eb12fe292c54b83f31372295c50f4071869a002626a84dd0a8a01c400480cd00120ce4001823d08ae138422383c5054612b42728b230b920e9451c8a2901ce2862256c0e100110f1606f800882a72a441e38a8a80e3137426a82730a81002626d84e30672000c11e8071053e0f140a980d100120a5c450815985e60be4502415380e22c8c001823d053e138c19c8531074a2212038c0d5045601c429884dd09aa15042d08a5704d2340c014815302b101c60028a3300e228ba19cc4db0959056642985310006008c5e98bf70c0e28d40ac833882a7000c0a98a5b137a27ea023c4dd09c229ac542804690a7345468840098a62000c5448a81140e00244ed44ad87be03841ef83b701c614c40018a8f150e282c00489de82b3000c11e89f882a705640a98a40895704ec0b28a7c880f2a9c5a8817716c50c265bc83cb16f50406276840681eb12ac25640eb820203d40758ac28297004c000407f89a20c2200bc0a1014a005c03f814a830f12240c344d790a62ab20e6c4b704e6341207fc1cd01fe2c12192c4d109ae0c92442c003140e28a46868a888f6716cc40946cf8da61b7c01b86ce8a5714ac1048885058208143dd46f18276208c18a87cc8c8f1e3401b876c8bcf0b742f38d9e860f0b7c18343118622366215cc2b9111e0b0447b42b9857a0ae22d9c7f5006e1f2a203c4150c5a16cc0e342e7833a0b9a18ecbed17ba3242189c6f10e31092e280842b0495031e22e80c68423105418941d5827a084424083e30356144432384070b820c740ea46a189da13e4404461389da20dc27c89c68b3b216c491803712b115ee4cc803710dd132e499831510ad05ee231819d02ce05ea264c903006e2132201c16b041a2f7a042c4bf01090c2626f8308857f13b429b42ab85ae0aaa042c4c9098a132c0428354855706b427f8ca082db141c6d8413f87c6117c27684150a1225ac252866b0cd218a42fc85f7080a100c2518d8b0a6e054c15f82ab016a15ec3098bb90b3a05ac0b68037027d14b60d687b2892f06ac24b41fd8d4207f2189cdf30a5a07d20e1cd8b03860c4a1fec475049a14141fe489f882e0bba272c4dd09c912463bf8bed109d0c5e2888c230cd619a431485f7062d114624881a508510c5e209831708a1225e20a84a4862f0c5c29b42e989f20ba20dcc4f70371))))) (q (q (q (ReplayFast.packedGroup 6 0xbea08bc11702ea04aa192c74110450c1616c8169035a19840ff85d30baa301c3078b9505f20d52083c4f909da041a169c4d11a59098e15e883a82db22ac092845f02da1dcc6ee87d88467017456b416d82da0b4a031c50f00c508361078008824b08cc3b98263115222ac18288ad024a2294284848504190c164538cd5093d08ce11982d3986a22b2119c2331155098e45388ab1a7e22b4119c125114a1204287820d80c61f62092c8a7024a22b40b6c3b51119049666a816d115a373c37d816d115a14943ec8125115220f42b1820304460c9c6ab88a282db22741d7888c824b22ac12a826307f6228c3ec84650d1a33140ad86fa80db01b41828937126a1fd419288571b9e24c46948663175604946678710824b1fd40368935060a24dc19288571b9e24c4694820b024a1e22036c06d126e0c940b68857043a082c3c4416d8e2205a4036893702da24c43fa8325199e215c2e9821d0b621e246eb88e682db083449b806d80da05b2106cdcf02db0c9442b4125860a24dc3888bb50cc62eac33585f90372117c49988e70e5604946398856824b103c20a8cb9125d01b649a806d05a624c2036c125126a1fd403689330a0e13e44bd4151841e10c2036c15100d9049649a8789041a0d743fa823317ca19e40b683b312660494491435d82d61224106893108be12f219acbe50cda3312192c9350fea13e44d28710860b0e840dc430399c2191209fc47d027d0b9627c8106852f0df40b84295822601d2135c3770371097e23680ac848f32fc1828263064103161ea83d9018a21c211dc3b50756266a076cb4301da2ca2118c1ad05c907863368d28838713cc2778826831313fc6cb417186ba0d6c22984df0ac105be41a81078aa2204c0838c35096631743ad87d1105605ac1058485027a1fbc02b83b1031220242d6843919b5041e41b87ef041e121c00486de81fb0c8c192826318a503ce10781c481d30cfc00040ad900a154a050c52f17b6051c11d849502de05c412f80e91b0e02740f0409189a20c0a03bc0f3167601dc5818091164a03f41184091812230fc567409181e62cec03b8b03020e08c203bc0c9015a2da406b8ae300ee02bc1388b6a80ef035c5718b2500ee02b45b4827316de09c45b58ae304d609945b2840b16ce02442c585910bca178412383f10eaa028418783350826070a050c4bb014108c61128b62815b035c57180c9164a01dc1168b61015a036406e8aa516da0a5435385870b1e024464d857904da2daa079c23101e62c0a118c0f916c603b4592864b01da2c9407b8acf042e3122096c4af07bd04962168297025a0d0c21682a7024a0b44118412d868604b2118c54904620f7a155c51905550f6e56681cb15790f5e19d83c08793026c15943c5868600021e0c12507b10e3609d816582ca06e2053c46d173a16a40bc40818102029a0dcc7f7128234ec6628663175606e40d6871302d2333c0828576870b09341c58c5286cb11846c2433988f2225a18bc8b7067222e43ed836511660c5c45a8bb5055e1dd218bc3651166223c23e845f0fb60ce445c8317076e1a44347813f1bba22c44a3877486cb1f6c37e816908da13e419c88b906ca14a46a6883e86cb0ce45e888b8867b13b42838dae8673223c243820f00121bf218dc0e107ad0c5e4578317074222e218bc3170fb622dc4578dcf11660abc69487750cd62ed42fc88b5111e071c2078415197222c218bc83f116e1f6c27c89a50df9090e290850305ba090a055c50901550c2e23e862e85cf2e7c5ff889e85cb06c43a940f581ea12cc1be819681eb029407a42e189ea368a0d4c1a9069a038214fc95707622402109cb4301e62c320e2c20b134d06a60d4834306fa34fc0cbc103032d06a6092842d054d040e1d68102833321b401b8996824b03840ac819919aa0df41708124833303840ac8199070e163466a81a904260e1c1be8363038906a666a838703520df41c38cd505c906660708d3f02b305640cc837d1b06266a0ccc3ad02b20df465b4159853e0e1c173819902b20d8c42c8da30e310b9e173829f03320e1c1c48363061628dc2358037055a1f52185c3ab123d0b9e1be829f03320e1c2bd8936853f06641be8387053e132c173831507522122173c3a911d50a7e0cc837d075a0ed426441998332038214bc2d10971071642b8da30e2106661688cf2832306443df40e1838a0a5c07084b3053e0df409240e1838a12cc14b81c501c218d41c4837d117a11ac1c3893106c6066401b844283332ed4408881f0f3d038614b81c5053e0df41c3836303320d8c1c3837d01c20b962ce83b10991038649988571246038462e892e8333117c5da82e505ce066422f820b06160ec440041998ec606643c842e7909a1df440f87e685cb2ed442b8789103e1fd214bc1c5052e0b9402482e085cb0a7c170c3ab059b0e9c47d4297838a12cc0e28297053f149c1ee826505c90a5e0e28387035331741d383ab0351084e1d383ab11c907161be8297038a32dc4cd41c5852e0df410985cd0389084e0e2829706fa0e1c1b182130b2a0ed414f8203020a03e4085810d163e14ec57d429f8c5a198c5c88cf71205084e22f82d309ee18b433585f904260a9c207829f1ae9084e10982cc85a711ec10780090e210b361da884c838b0df414b8995070e24dc1c488c306c60b342bd899907ba) (ReplayFast.packedGroup 6 0x1b9c05983a90ded045e05986f700721bbc02280f587661baa059c0390dde044c09986f319aa03d405986ed052e30d43258116826700e437781130266068637680b387561b9a01cc39f0dcd00b62fb85f90c5211b40b4857708f2142420a83391a6232140598d8b0a6e18f40cf81a1046e00e41a980b5050200b20d9c831104501961c08259036a06cc0324239874e219a0f2c113078107760b385a7095205ea0e7cd8704b1057e094846909fa05a40d685d30ba2169c2dd854b0d4a0a940df815f003d073609485d90b760f320e5c0cd06b503860708aeb0e8e2e02048c5b70a920fd4048414599d231bc0a28d5e839308ec48283ad124106ee17186571aa6374408e41af84f22f1c17e4181822601aa099c045026505f6444874f134a271a085c10b01f22bea022c37d0cb205f402283d304ca0c8a022c657008a01d40bec37d0c9609820bac5550aae13042618437066607fa0b9c45f0605012e355804b0149058e2218715006e1bca0b0c4990635004e009834e81130224330415d840e0f220acc1ad113e05a46f2410182021da20a0c28706c104d60e68360825b04d442f812d10f63354308887e826b0ec4428413380020f02096c12d10fe21f461a87670b2e37743e7412d90fa11ec106859881df03bc565412b819a16fa093c1b303b904666578192822f31242ed4111902a21b40f3899681ff03fc480838f11ed03fe1cb839112ad03860708aea81e30ecc18b40e185ea2b92063cbc104e62f3a04fc1ad013e333a05ec1a907b1028e088875681170f8427c81ad05ae1604003405383e6014c06340858fa6116c33340538006128200bc6490ba1000e001822317b1000e11781a5002e000c10f805d01aa01e2020c4f3026900fe21e8084804f0f6c5684003822e08ac07080170116000c01f88750145000e001808b045e088c06880f08007005c045822b045e0344013811701fe000c01fc473017a09b46b48d0080071124029803f0082000c2da835f074a140c405408b81c2005c013822f01ca2f3411181a518921942013c223022e08bc00b822b01fe03840d2802704da10b405e8267069616d42258255019a037c68e835f029e0e9404582931086211c1cc8316822f08ac06340ff869a0564096854881c308ac1a280c7885a152200bc223085a005a062c9bf000a266a00bc1f30a460694604854905a60d141338255002d02f613982710a91022e07f808a817710ac2a440af84322e3a045cb5d01fe2c2c0e58b70810714841a2854480e7020c061406f87820f64070837d1b9e065a035c0e107b1013e2c2862a80970b7412340478932038201ac35b072500ce23d824480430cbc5bb401d953e2a740778aa2801f105c09480c6801703141304005800a003c1c4800b02262c52007c35102ad002e005800f10661b8c0b4845d07e21ca41f0883906da156433187f304fa0c2a007c00b05b20fc439483e1035a003c3a589710d6611a40b489c506da156409983e7011e001c335866902c616042d385bb0a660724352801f037d003e002845d07e2002c394800f009a1d42007c1ad051605a42b48169025211740d686190b4616e4612802105de1a940df86b70832023400e400b87e21092003c1ad18490016003803509fa0fc41f0842505b2001434b86950e0a11a409481ad02d200cc2a586a502fa058400e800b009e02342c381bf0cc2167c2de85b90176301c5d5858107f2333c11f800f0232073c0c08046806706b4094846909fa16942d385d90b7619ac1fc81bf05f231dc471401d82d206b4094846905b213f42be8587003a00cc0be85a50b4616ec0878bab0376333c29981c9003d011e1ff81408067002c027401d82d206b4094846909fa198434980bd009d002e019827f060900161f8842505b2001c01a84fd04820dac00583b700d604a40ed806f0cca0014310801d009617f405786b7035a011c30f831909cd01ae1f8842506d60904233827b006a13f433d867d00d61d42005c00b0e7a0e44387400b8252119c0ed800b136d01ae2ac860d0cd619a460385ed0bd60c7c14d8d39015e049c019806b17f5001e00382c6809b0db41564007874e05741b5803509fa09ec00382b70256126416c80730652013408b85c6809b0b64204836b00e613f413d800700d60b0417886190c1635c431085fd05fe02bc120808b00660aec15b82c307c20cdc30086030bca161402681750b0206bc0b9825b04721a742b5417385e2186422e817282eb0bc419b86090c32117424c84c705da05d428d817388f234c40b98d6c82eb0ca40f28d27022e1ac20aec12b08ba00d427e895306de18b433585f91b0a23ba095c035025605b44a9836f02661c62095c12b006a238c1b683e4825700d417884090c32182c6b8836b05b201cc13d84fd000e0efc035812b1a2616242ee815c825700d41b582f10bb219a463b8d82806b0fc43f287ff04f60dac39482d9064a0edc01a840905e201cc003806b0c32188419482b70c1617f46b882ff015e363c2c885e9025605761d582c88257126408bc113063500d63f283250ffe00d433582fd107100d63ff846706d6090413d8c070bda0c7c14c8c8f02ba01ac095803502ea166c08b412b8ffe090423385ed191e09ec1b5829900d60edc1f887290d061a141f0837b09360ac45f48839015e17ac60140af85b20dac12082ff015e)) (q (ReplayFast.packedGroup 6 0x1e2c0e080450372186c5f2866d184236a4092400b840a09e402f8635070201e419d800a80f30e04090822304ca047410b8079074220cc27c812f088904761c08121044609940fa8107023a1c2c5be812f86ea0e84419812f11b909964d883b5121504761c08121023907d61c082e300ca0cfc066856c824308646a440798f760e843d5405f8c6a012c02f811303720e844a6821903e9017e111804b05c633b4092846b00be086410b894d049e1e2a02fc04b0ff20b8c1118ced1ba20494235827d04ca02dc090805f00f10996111846b035a13e4025804904c909f602587f913a202dc0248223035a13e4025826584ca253213cc20504eb012c0368181054225f2136c04b00da088c6118553130a11ac01788bc84ab1f840178824849b10842b0423b805e267a109c39b0475081631a84b304d5077605b835a825f06b41118bd5005e02dc27882230d8e04bc6ee40cf87422532025c1dd019e088c0258373106606b427b82050e9605a4622866317563602102c1dd019e088c0258373035a13dc047874a83bb0e84025409384260d1404940cf819e149c5d9804b073e088c1b987ed088a1e02067c04b0736019e1cf88f68097019c10280cf03ba02dc14b804b053d0776067804b04b2080c11185ff03b908160258223074e0134403406784d6012e102804b00ce0eb441940678446013605c804d035a10dc21a81ff0bae356a025c205019e09344ca88330096350c385806711b9093612a820f049909561da87ec849b033c033824d1a860ed444a424d8e5a06b46fa822280cf06b411184f706ee019c04780b71ac61cb2102c0cf014e110c02480370c69033e10280cf05d6164c1c6420584aa093411184f70f5621cc10282230362023c39b425585d60e345da80cf9362033c40e424d86c6088c1b6897d06ee231c3d481a084770ec448540ff98ea0e3206fc129011500be5e0802f049a0e2c664402f84760dfc07f80df005d08ee2828bc104ea0e12111c22304aa264a111c23b1bb626bc0228049138a0ed448c41bb844606ea134c5070a2209820d2c26904460694117805d00f109a602c80d504d20d040d28c8d18920f42134c059045e0f62122c3bd048903be0778afe830f061c56441bb84b20162085c8ff009a1fa2084c9bf0ea204a441c40c58a020312076c3450a9101fe26f84d1138601fa02cc059044608bc0858c8d01d90166117822301da0164111822f021214ec0864109844608bc08540598376088c02c822f071a0424086405984d2016411783570be209c41fb426985c6088c11783610512016e02d807883770b8c1158521068a0c841348548821330fc6b740b182761c0c4cb836711bd00d6064811302120d3c13a80b1045a03742da8034821309b413880b1022606ec06e80d901920a4c084827901e22372058c27d04da089406b80dd0162159213ec225022631d41a7427980020e4c1c0800117de0e4a135c73912c5096e198838c82fb044c4e3816f035a184c3a7817d09e2085c05b80ec848f041c4d241cb8702072c2b642138966192c66d411d82ae35bc1c0811c817702ec09b410b8216084a10accd503030cec0c041f58c62032c6a441dd8e1a0ec438f418795b20f2c56b417b90421d5c41185350db1048e2ad805a814f0d0c0c0407b809e1d3412d86c880c3088c03b404f80c2091c231804f138e01c66ee816e809f01ec231804f07420eb4038813b132e09dc32b404f842a05bc0b3847f033a118c5cf84f919de19ac2b880a70b4e16c42fc84c50a1e048c0bd818703ea0774027424780c21efc14e87bc80c309ac13c824702760e7c3c1404f80c2013c20f427984b605bc1058ccf0ba616c46ec891c84d7088c10c8077033a1ef43b582e5134909864b9872104c225d4106826112ea121c47c426782d211b41bd836f0ba619ac6bb84c3188909961078c5684c30994130879484cb25cc10e826484c325cc13084431b9e099643187210d422692130c97304b70abc0b742598ace091a0ccc19900d909561d58918848f369c02e811300f2323432842459696160c5be423b847625ba11fc291007508ee1d8891881f7029407d411d81820b8c6a7811d06b1000e001842883bf0e6c18b41bb845e128207ec66b1a51012e02282170375006602580fc80230064008809d03bd08de1ce89b684031b74466826b136d06d646388bd06d2236a07fc0ff12fa194c4b041a192160ec44b0413381c206e207cc9ab136e259c4d188230a2a022a076c0ed01f2041458f4121813a0b8c1b08121028103d605981ad05ae13fc099850b006e06d40d0810501ea0cd40fc41b5886e10fc17441a18aee07fc2198bac82670e6c1c680b3035a0b5c27f813318ba068428c81b5198a0ba420d8662836b117c5d782010885068616b888107c61454174846b08be21146e58442826702cc0d682d709fe04cc4448511041e36b2099c0b309fe06340be40f588da00e2059c16f016600dc3e280f507621f2207ac16f016603d41c68037073e1f1208bc395071903d60b780b3008a1ecc01b83ab0f8902ce3fe816f0f8e00944d286ce807302cc01c86ef02661bcc37a80f50dd20ddc6e586e481eb03d437b80390dde04cc3798113022e02cc1b186f503421b94052836f0dda05c461a82908343044c1a382ce826704cc37b80f581ea045e01c86ef008a0682059c1170dda) (ReplayFast.packedGroup 6 0x3c412c821b0432080c11d811301ea006411f80a500ba03fc02782210d3103fe22f84ed1be20032078c0f10fca06b427c80f101ea230c05c84f10e0903a607f80e901e21c143f2816908be34a43d68663175604160828cce81d303c40b688c30332014c07487e5047e06843bd82350c9d068607887e509f2014c42381eb11aa1c146d18c7306c608042e882df03610666078816d11862384276819904021f940d687050cb613c20ccc0f111c21f9438284ed0aaa198c5d581ad18ce0414047416d81e20e5446640ff81fe0e541d5889081ff03fc0b6812102c622fc42084ed033105b63ee816d108213e40ccc9a50dfd05b63ee82af043a1dda07fc19902da01e40ef80fe8137081c04d8b0881ff032c0cc816d0fbe00b418b80ff027605540b982af0cd223143bc85c31a8e057442140ff8196000428e80fe8333032c22f82eb03320e3463a8bb504061de432787de83330e7c065839b062e149c5d9845f0fae37743b840f18386044c092819903ea03c20ccc1c3024a03d40cc83ad041e0cf445f41258226002c09281a107b9070e1d08db88363140c0e64199833203d41d688c083330e84465406d80da2412074c20f0db502ce39d87af1042245c4d0402d805a33b401682b7070634f426f80d1197a1582016c02d01961b4406581b108be03a408b8663175602cc1c082df0e02077463340e98166032c28e80e901ff31d411085b68167032c0d8845f03720e3407f84f706c61b442ac8663175637b45da871c805b032c16082bd11321b4427c80cb05820af444c845f0d161a240d68d291bba19ac33486630e3a06641018207016631d46a3857f0df200b4449419981960b0415e88991a52198c5d58ccf0e0103fe06582eb01fe070c17186d106b613fc05b819905820af444c845f18b1070e17580cb03860e340d8845f176a1c746ee86d081ff080c6a480ff0387032c1cd81c283331b440d681b9036213fc4aa409183c6024208bc1070aa5036e2ed8c8d01b503d608981e880d7000403540b384c6210a057c8ed065623ea036c049059a08541ca890e80933174012804900da013c1d588ed122a23ec16c83e3082a1454196852d0fe102ae476803710a901b60248905009e01b4012895b174a263424980af033101260128049096601b407a859c8093013c01283ab00920e9c4724049806e0e9c259884a804b013c02480b9022e09643fd811300d6080c2498329004a02ac22f8c59043202ca055c3ab11da24543f882d90155045e08b8049848e01240cc424d873e2602123c04f00da00dc12380491099091e0278247073e0e32123c30f076e19c43fd8493048e1e74340867f027d091e22f8ddd009216ca027c04f072a04ec12c821b00f5013e126872f009e091c10e886a849b24741d589968493193c3df423b822608ea11fc1ad0f8508ee005816303420f020dac6470f7905d610d805c826b02944e840cb819603ac00584df0269032e0db823b02ea086c065823e82eb03ac00584df06b206d413981748477047c10c8bcc81cf2c8459880e715f9088e4f0890d0071063e2a6818e842721e44d2873c82e711e420a8172840b0f0c09d41fd8a3a03a42db41f5868601aa0ebc9b710461cf40eb89a2834b0b7c0e5400b834a002a053c499014d01ae24c806a826b04d4005405380a6002a0f5c4510015076624c852a8387126415c41b78c2a002a001c003001506d625b800a836312646e641a18942002a0c0c1eb001505d6682800a82e3097400541639b9e002a097cd9d00150496168800a824334fc005411f99aa002a08ecc2f001504065dd800a81d72f4400540cf891e002a040c4730015019e238800a80bf1264217404b89e613b43ae40458eca1db43b081010ed500d611380350a8900be2828384804f13b40e1401982260f5a008c52f0021002e022800b00320eac48d401980160d44025822300ce0da41b7802f184600640dc823b03690066111802f1846002c033836f0096017c00c8027173e060438a402f801602e43318bab005e0964101821918d618d2017c00b0446019c1b7836906a2012c35481b9036a00bc4cf873702b62072033c00b0172088c0ba86630c162eac1d581fd072a080c12c890a80bf0e9c005405786760e1c2818c5304de1232022c3ad0015009e1118807173e1c7a00cc04b04aa1fe2005c019008a002c0138443044613b44d287368033011400c821300cd0116022800b0382009c07584430446096410d879f02d6080c2768bc317ca19b4136404580be0064022837902e2002c0e080a5186a312414a4045804e088c22184ed001607044d28162804f017c63a822100be2ed428e804b004e19343c5402780be011428e80190096009c02b8081076223a2040c019008a017c28e824d0341015e0258925049a2582013c05f001607040228bb50a3a153c00c804b0736249447b85030492015c040811f036e009a02fc01904d50116408800b008a26540c68222808b07644be804b00da1a640f18259040600644ab800b013614640d881d30b822e640224019803209d2022cc730e590066005805f038201140258019019e06e200cc00b00be07040228019067e110c0e085cf07421f8a00cc1c10702006202fc05f00f30e046e3405f8382011402581b90446149c5d9878b0126017c05b8d3d0ff20dc4222405f8446110c02585271766))) (q (q (ReplayFast.packedGroup 6 0x4237403b800200ec001847b007a13e42378a72807b094436c403b80720004001829d10f100be04c81ca800700040058067000607ac0808453041200bc01d8363007a010c411873d0f6226ac488846d02ce04f428b82b4808700c4418846d0a26002c08084f90086257c3c988f302ce04f415a4043801604041d7877f1212075416b82db037230dc47f403d800229b201dc001041229b400081b3000213e40d5845b011e1cf2018c709075e1c6a017c521068a0472016c001025a268c40c818d003900ae0008204803b00046de40079756001a007c4870fd10006000823b001e0074090813a803b003c000823b01960074016802b101e05742e08b9918e61c9a016c00102c60074007823b019608e2015c3a7003b000400e800f0476032c40783ab0fd10076015801d09e6003c000823b02c621744d2871a8057149c00080ea803b000411d800f01963752007c001019603fc00e80010056003c0c7808100320dd4016401d800200ac007818f0102019c0b181210476032c00e400f800204841cd800f023e0982007c02b040630d40008163019600b401784ed06ea0da400c8195001e103c01886050caa122c3b1825f007100c63e589a50dad00be017839f0fe100be00080cb02c630d401580c504420f3c10180af03f217442e180ab03ce327c159402d872a0004065839b02c630d401681950056080c090802f02222054398886d0f4607dc6ab898d03022622017c4ed011e1b5c32f86be805b256c3c8831d10b500ae00081b6804f1334640401d816200741ca872f132e0b844c3401d872a21aa007c001019e002c0b8400d99960062000c1bb000200340ba8258801b06ec000840d0296003c00e8027018a15340dd8001001a0e34282802b13a2029410e805c8057010c06a80cd0055007628e8c750a021b0a007c00d0376000400e800f0275007600e8599001a1cec36c814b02ca105c15782290d8208f403f8bb2803b00340a581bb00020154062801d071a04ec013802f0a52149c03f823d005a02dc09a402f801a06ec0008055003a009c2b2402d805a05544108159134100b63358663180e2eac6638c67103100ae65f830700e500760a58c75044215242078bb501de1404059803d09d607f40dc8203014611fc0ce86410b5a15d42b786430ab2129c1b6802d0039009e00682190436018401386d90e760abc36040278276067402587af134a1d92006c1bb00020034007cbb500b900360dd8001018a00340078c3f02462742007c1bb0002031410c821b1892029401d400d837600040ba814b0f360e7c006845f022e198c5d583950fce1c1c6398ded109a08743be400d809e1574010806d014e0124017847d057a1cc440a8027001d0006062810d0442003400080ed0436031403d80450296311c07b8c4e8003003410d82190442080c062855d0002152403b807b0062105c20a849d00be35fc09c811b00d60554010802b174206d40ce8039006e1c5a035c663175619a42e1821b0432080c0358039092e0c3436a406b833a05a411881f880bf1b140ce816900961edc6a6876880631ae45e68086801b0314006803100d6011607a8215009100c60068219029600c41c6804500ea1aac62e85e70a0a017a03ac0c500e9011606280db00e900c60a5800d00ee086c10c8221018a317403d814f04e60eec3a1818706c60354071845909ae060c018804b008a26940f380e8801b080c10d840f044207f407785010a7a003410c81e50126034406282730d75034601e80b30372042c1d58727003b028c4bc8917101d003600e80d10019007600e800d818a003406dc2190149007611080ef0a7a140409b81fd081e086c10c8203018a2f3406a80db01ea00b42ed80f1003a03ec36986bd10c21c5a07dc37307361c8a078c03d037203c4051847f033a129c31d8639173216ac14284908147028c3d340f18d4600e436c871b05561b0206dc22101de14f42808137019a031410c8bcd01aa07f410d85f304de052403581331b4a036c1e3822281df147404180010a89003e0078988818b03241128c350966369c02e80fa815f05a40b586ca814f0d441c8806c813702640008196803b007403b817701de243204cc00101ea0212048c5010ae501e630e801880530e0c5ea80290182073a037c3e119ca06ac30c85b901220a9201ac38b0031009628180c4804300940108caa804b00844db802101ea0722010c02500de02540378079005a00d40128219196208740008c75073e23ec3c2891d0416008201ac06f006a009404ac9650762243a01ac06f196200d40378079004a00b400080950132096c1c080a507722c4204cc0a5161d02560168001170e02640168095013621941038b788137026c1978886812b000412d8381005a0eec1138b73073e025201ac51d00de01e4016802500022ed463a8cb1170e08cc02a8035015e34ac3cb832b0f1900d61c08503006a0eea03cc06f004a01e44c087eb12b501e6037802500f20e8c1c7890e80f325941c888fa80df0094000811300dd009603c80f5042a029c01240ab90da0eac42a407982da03c410c809300f20e341cf80ab123905b66ea80ff873e0e5448240f18f3631d403683ab049903a6370875d042220b200cc01901d2374c46540e9803203d446083ab11310066074811301e203d411d801900920f14053806e8033) (ReplayFast.packedGroup 6 0x344025847d027e0284027401b82d2006c0d6889f1902010200dc0930076157c032401588ea004c10b811301c603d4620809d0036014400a805a813b004c6208013042e044c04e8d7d13a102760098389042e044c0548c3f042e044c328401b8a5e03d41c482170226172404e80510186006c0728143024e08ac08c405187120b2c02840e38026026c08980dd85960582064c01301ea03ba01ecd4509e600f2009c0e3002603740648383000609c42f840c98192004a06ec01301ba038c064c0c91a790376001801301ba041435d40dd87ee000a009c003003232c4009825707420082009c0dd0006042465880e30702004c35d41098706038a082c38b002500963d0808b041e33da000c00100490406000824881ff00040ec40fb80020c4a07cc0011ab903de000810881e700040c840f1800205f2042c001010903be00081c880670004019400580020012076c00101e503ae00081c481d300042fa40e780021d12071c00102ad037e00085c481b7000421240d7800223f206ac00112510346000867a819f000435b40cb800226fa062c0010d6902ce0008858816300043ea40af80021dba055c0011105029e000821e814b00043dc40a380021e6204fc001101902660008786812f00043df409580021d7a049c001102d022e00087a4810f000448340818002254a03fc001111501ee00087c080eb00044bb407380022702036c001124101ae000875080d300044cd4067800220e2032c0010fe5018e000882e80c30004371405f80021b3202ac0010e65014e0008724809f00043a4404b800219f2024c00112d101160008912808700043da40418002262a01dc001105100c600089ba805b00043ff402b80021c62014c0010f1d00761d0800280130024008c4f9173e198c5d581ad020a13c2007c39f00050026001839f0011002e19f8028801300041d0870e800f000438740038002055c00080030012002c021801108d2001c43b887910ba1a1c28880df0801001e0008003008600440948009001e06e400e896712ca001c60b401d8002003c0dc800300860044094816909fa0f8428c82d7011605344db400f802205a402181ad000613f400782df0702140c0e685d117c1003e000802b0017000400482370002002c00780531192000c2328117003a1ac40ad873c803b000c232800f00a6045c3318bab1722002c0d6800904d2083c66e400b8002003c029838d000604ec1c0800b0012208c410880302f6054c10b881b0bc6353a007c001001e00744118041104100760048095000206b4001813b082e13bc22e800907c2045c17386690e7a1c6c2fb850706220afa007c009013601640d281b9005a06e4001800f008606b40188c25175637b400e8001000606b46128bab00120fc439e803b01f21ec40ed8c670406125400c80b700d2069a016c00307e204c40078043006200b43374043800200240d94031800604a4008402d8006090400c8383001e13ec004802d18be2d4c33482f70b7637ac6d0402d85d60bcc17c8ae10b92033406b80e6803b11ec00184fb0012003c1078daf041a144438d401180020024018873c801f000411b800980020b8c00183f1001e0e340dc81650a4200740e0805303e6010c10b80450022049c1b18383003209040eb820f08f600b441080090db100b60d6802d03f602dc0a04043800205ec021802d199e37b4360402d97ca00b400186af02be1cea022c01d001e0e340f98521042e049c6a740438002083c04b402d8cda0bf46768018803b0004237800f02ca06e4001801d007600b434387cd0072057c6f4402d801e06e400e800309f600b201dc0010006208c04f873c805b00043128212801f153c1c0800f0a42090c19f850309b209bc2a0400f80020bac001800f0d6226dc411873d08ca1002007c003027613bc283820f1b7611942188571035a003a015c13b000611bc01588790de2355c39e402b8002000c015846508de04ec2778507062a094c4274003803a000c016805308be010c27c803b0aa6198c5d5824f008a37a43604045805a011400e800300a6010c01d847b1a5e012403187348093000c0168043003a014c22f84f90076154c3318bab1bd1011600e8003005a014c22f804309f200ec2a98663175637a42cc4043803a000c01680530076010623d820d0db100ee0008823000200ec4c1801d008201340dc404180020074001802d1346014c694866b0076260c22f852303e601043d882171a5e049c4d583fd0e7a0f8c23c861700310106001802d0082007201dc0010006208c00e802d00a600ec15787b0807700044118001000600b402989a31a5e26ac23c83e3003a1cf40b4845f035a34a43d68669016e01940dc818912ce330c01d4041855e014a01dc03b003100b6000838d005a208c0d6801d027613b439e8b9f02d213c433180b7175632046b78982805b000400e813b09da010423685530cc62eac0168de902f500b60208003005a010c23d8487090204bc4844043841a0072020c13b0a0e0074276897b0db100b640c81ad003a04ec28384ed02a1000e00e8003005900f60d581e70a1a16ec2e18041037a074c08a81d0805b00b409d800109da084a016c0010de2000409d850709da06b4237843080070074001802c805f0b7c017403b835e2442001c0010076208c39e8003007a333c5f281e0807b)) (q (ReplayFast.packedGroup 6 0x81c03f400b806e0024033806b000a01d400682d7004601cc0b483f101ee06b427e845d07c2033c00985310bb216ec32482ef037e0a9403f840f0832007c65c86a500f6168c5d58dec8003002401b806700d6003401b801300120d44000800500ea0b6c27e83e1035a002c2ec85bb0c920bbc152807f081e078c04d8546801705a40d685d1190100160048037001601a400680b9000a002401b80150026002c000800d067e0b7464a8067011201aa00ac009006e0082005c009006e0084004803700d6002401b800b00fe081c07a800300da0af40198cc3018202fc05b800d08ba1cfc2e985b10bf2376403d84a3001a0fc40048037081e0514074400b998602dc0048037001a11741f880cf018a004c29881c10016019c04081ad00d603dc0b4866103fe02342e985d10b4e16ec0bc86a503e20a92006c009006e0084009824b0195002601b801b001a005c0048003002a0e440224015806e005400d800d002e00240018391003233bc0034019803600dc00680170012000c1c88064802f13d427c803a801300dc00d8025001a036c009807d004e035c00a80090052059c00c80b10076027c1038017178500a62cc803900a6010400bc3e105b6005a00cc037004a003406d801300fa00540ce8019025a06142138030803300540ce8167006e009400680db002601f406b845f0252245c60f840f03c630e200ac0370036009400680db0012117c009805f012a1d6402180150006044c0d4807d004e0d2405780a305b601ba00ac0370012006c1c88098801b009400d803700260054006802b00fa000c1c88006801b004c00a8501001a108c604400d804a002401b800d012a00a4052802d01f9003600a800d002607cc280802500360d4401b808301a900360ce847f002a006c009807d00060da415180d30582003200ac013003600541b7824b0031005601b80250036002422f8013007a00d425f84f9002a02c404a8061040e11fc0c2826700f200fa01ac03708be0024012803d01ae004c2ac866b0cc62eac020808f005a00fc28f84230316006c01b845f0012009401e80130c3a000c07f839105460262016c1690036117c1f18479005a0dec01a404180be037c6bb402d88f20f8c00d845f02d2342c1bd8277018e0062012c01b06da13dc22f80370ab2198c5d580090095006e009801b068a026a00dc00908be00dc009801b03e6107424182a708aa140420780db004a011c6028229003208f41c18c61019a0382012c009006e022c02a8093122e010200dc01b01ea002401b8013004a08bc03b80eb014e0054116886101b202ec203805e804b000c0048037009203ac016802480930024053402d80060e0c5a18cb106110096053805d0489006e0048037011601540ce801b00b201da00dc013022602f2004c01b0012044c0098345017900260018025006e00241ca8092804b004c00d8345006e117c07a8003005a155c012866b03e6085c2fc800900ca11f40e380a1081e018c0488411007500b600d80f5000600dc009836306ea006469e812b0059009607a803708be155c3318bab0049006e00d8084804b0024012402d876e0dcc004802c807f117c01b80a500c6207c055403d805a02cc40f8028806f0e8400180f50026000c08981f50205006e08980130352006a013c0570025006e089809b07b10056030819d0129004e00d80150192083c009401b820e0322009c673002a004c1da8cf7075a03d44814015802a0324083801b01622694030401b802a006c00980f10192041c4b586690cc62eac6cd85f701ce00e401b803c804b02c4639806080370324083801508be035c076801b004a02b404a4025802a03b4064845f1bba331430280f3015e19a432a82eb134a00f200dc10102dd0056064845f002a006c0388096803703242768015002625ac3318b910036006407a802504f60dbc4b58663175619ac05c8b93007e009c02f843b1a15006e06484ed12d6198c5d58b91002a117c00980f50036103c20b804717820094025802d1bba00a2012c0150192117c0498ddd0049006e00980c9002a03d4276896b0cc62eac5c8801b0092129423f8095005201340454049802a032407d8049009701345c98094809301540ce80248037044c00d8c410136037200dc4ed12d6198c5d5866b180e117c00d805f1bba0182023c0431bba00ea00ac0c9002603c4276817f002a00644b5866b0cd217e42fb804701a2012c0308049009e142420a81730672362c15f82c5016a07b40d140499972103c1b28006808f0064276896b0cd6198c5d585f9008e012465c840f06ca05a401380f5010d009e05c802708ed011e00c84ed12d619ac31486631756014433485f7042e070408983b707c6142423c841502e60ce46c582bf0336067c1948193008e329c1628d0b051a0a3c55085cb03dd014609c8147080a013c024cd9b00c5005600980f1002a0274064810712d6198c5d586690bee19ac2fc8c0700a2016c06d86330092014a04ec40f197203e2024c09f113e012202dc013019203c410b810712d619ac60385f90cc62eac00a8051013619a402d801b0192041c4b58663175619ac3148bd51a8e02dc633809f0076019431f806280b717dc1c4806100a6166428583a7082e331c087853900aa08f416a81e305060d7c62d8c8d05a5014610b845f076e0c3c07a801b000e) (q (ReplayFast.packedGroup 2 0x40924003800a000c00e839f00ca0044003400580060e84036800501ea003a002c069075601b2000c0370012000403480050026002c01780808017002401b806b02d200341f880f7004200040348067000a01d422e82d7004601cc00585a50ba20c040bc8ccf18ce01ec0cd8203016e12540d3844d0552) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18665 : (runProg 6 (evenMask 217) (s18665,get4 s18665 0) p18665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h47 h64 h78 h94 h96 h100 h103 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u93 := (R u29 Z1447 29)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s18665 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5382 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u29 Z1473 29) u61 61),Z6142,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,Z2623,Z3725⟩,⟨⟨(R u65 Z428 65),Z5500,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1893,Z6658,Z1893,Z1893⟩,(R u53 Z2817 53),Z4223⟩,⟨⟨(R u15 Z719 15),(R Z5728 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z2180,Z7223,Z2180,Z2180⟩,(R u121 Z2974 121),(R Z5131 u86 86)⟩,⟨⟨Z1134,(R Z5821 u126 126),Z1134,Z1134⟩,⟨(R u78 Z2381 78),(R (R Z7811 u64 64) u128 128),(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3357,(R Z5264 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5401 u90 90) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z6250,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,Z2693,Z3782⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5665,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1972,Z6789,Z1972,Z1972⟩,Z2878,Z4565⟩,⟨⟨Z859,(R (R Z5752 u103 103) u126 126),Z859,Z859⟩,⟨(R Z2236 u111 111),Z7315,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 Z3028 121),(R Z5162 u86 86)⟩,⟨⟨Z1198,(R Z5841 u126 126),Z1198,Z1198⟩,(R u47 (R u15 Z2411 15) 47),Z3505,Z5289⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5446,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1729,Z6350,Z1729,Z1729⟩,(R u53 Z2735 53),Z3830⟩,⟨⟨(R u78 Z634 78),(R Z5685 u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z2044,Z6923,Z2044,Z2044⟩,(R u57 Z2917 57),(R Z5066 u86 86)⟩,⟨⟨Z942,(R Z5772 u126 126),Z942,Z942⟩,⟨(R u100 Z2273 100),Z7457,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R Z3099 u128 128),(R Z5179 u86 86)⟩,⟨⟨Z1341,(R Z5868 u126 126),Z1341,Z1341⟩,(R u47 Z2461 47),Z3574,(R Z5312 u126 126)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z5477,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6506,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u53 Z2756 53),Z3868⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z5706,(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u121 Z2117 121),Z7090,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2939 121),(R (R (R Z5086 u86 86) u90 90) u126 126)⟩,⟨⟨(R u4 Z989 4),Z5798,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2347 u111 111),(R (R Z7642 u64 64) u128 128),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R (R Z3258 u111 111) u128 128),(R Z5211 u103 103)⟩,⟨⟨Z1393,Z6030,Z1393,Z1393⟩,(R u57 (R u53 Z2512 53) 57),Z3637,(R Z5359 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5387 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u29 Z1566 29),Z6162,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2660,Z3730⟩,⟨⟨Z440,Z5507,Z440,Z440⟩,⟨(R u117 Z1917 117),Z6674,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2821 53),(R Z4469 u103 103)⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z5733 u103 103),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z2186,Z7259,Z2186,Z2186⟩,(R u57 Z3001 57),(R (R Z5141 u86 86) u103 103)⟩,⟨⟨Z1155,(R Z5826 u126 126),Z1155,Z1155⟩,⟨(R u78 Z2389 78),(R (R Z7839 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3380,Z5269⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5407 u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1640 96),Z6278,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2703,Z3789⟩,⟨⟨(R u4 Z548 4),Z5669,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1976,(R (R Z6862 u64 64) u128 128),Z1976,Z1976⟩,(R Z2883 u64 64),Z4659⟩,⟨⟨Z882,Z5760,Z882,Z882⟩,⟨Z2242,(R (R Z7369 u64 64) u128 128),Z2242,Z2242⟩,(R u121 Z3038 121),(R Z5166 u86 86)⟩,⟨⟨Z1235,(R Z5845 u126 126),Z1235,Z1235⟩,(R u47 Z2415 47),Z3534,Z5293⟩⟩,⟨⟨⟨Z228,(R Z5454 u103 103),Z228,Z228⟩,⟨Z1743,Z6394,Z1743,Z1743⟩,(R u117 Z2739 117),Z3837⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z5690,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R Z2055 u36 36),(R (R Z6945 u64 64) u128 128),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2926 57),(R Z5070 u86 86)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5781 u126 126),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2280,(R (R Z7482 u64 64) u128 128),Z2280,Z2280⟩,(R Z3103 u128 128),(R Z5186 u86 86)⟩,⟨⟨Z1348,Z5954,Z1348,Z1348⟩,Z2469,Z3585,(R Z5318 u90 90)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z5484,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z6526,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,(R u53 Z2760 53),Z3876⟩,⟨⟨(R u15 Z707 15),(R Z5713 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u121 Z2128 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2945 121),(R Z5092 u86 86)⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),Z5806,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z2351,(R (R Z7677 u64 64) u128 128),Z2351,Z2351⟩,(R Z3263 u111 111),Z5217⟩,⟨⟨Z1403,Z6077,Z1403,Z1403⟩,(R u121 (R u117 Z2538 117) 121),Z3647,(R (R Z5366 u90 90) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5393 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1571,Z6190,Z1571,Z1571⟩,Z2667,Z3741⟩,⟨⟨(R Z462 u14 14),(R Z5656 u103 103),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1935,Z6694,Z1935,Z1935⟩,(R u117 Z2836 117),Z4479⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5737 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u47 Z2190 47),Z7279,(R u47 Z2190 47),(R u47 Z2190 47)⟩,(R u57 Z3011 57),(R Z5149 u86 86)⟩,⟨⟨Z1175,Z5832,Z1175,Z1175⟩,(R u47 Z2403 47),Z3417,Z5277⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5413 u90 90) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1649 96),Z6318,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u53 Z2721 53),Z3803⟩,⟨⟨(R u4 Z563 4),Z5675,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u47 Z1985 47),(R (R Z6883 u64 64) u128 128),(R u47 Z1985 47),(R u47 Z1985 47)⟩,(R Z2906 u128 128),Z4671⟩,⟨⟨(R (R (R Z913 u66 66) u84 84) u86 86),Z5764,(R (R (R Z913 u66 66) u84 84) u86 86),(R (R (R Z913 u66 66) u84 84) u86 86)⟩,⟨Z2254,Z7406,Z2254,Z2254⟩,Z3052,(R (R Z5170 u86 86) u126 126)⟩,⟨⟨(R u57 (R u29 Z1248 29) 57),Z5849,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,(R u47 (R u15 Z2419 15) 47),Z3540,Z5297⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z5458 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1765,Z6422,Z1765,Z1765⟩,(R u117 Z2743 117),Z3856⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z5694,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u100 Z2073 100),(R (R Z6991 u64 64) u128 128),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u121 Z2930 121),(R (R Z5076 u86 86) u90 90)⟩,⟨⟨(R u4 Z973 4),Z5787,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2295,(R (R Z7538 u64 64) u128 128),Z2295,Z2295⟩,(R (R Z3179 u61 61) u64 64),(R (R Z5192 u86 86) u126 126)⟩,⟨⟨Z1363,Z5982,Z1363,Z1363⟩,Z2493,Z3593,(R Z5324 u90 90)⟩⟩,⟨⟨⟨(R u4 Z353 4),Z5489,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u100 (R u68 Z1862 68) 100),(R (R Z6597 u64 64) u128 128),(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,(R u117 Z2780 117),Z3881⟩,⟨⟨(R u15 Z711 15),(R Z5717 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z2140,Z7179,Z2140,Z2140⟩,(R u57 Z2949 57),(R Z5096 u86 86)⟩,⟨⟨(R u117 Z1065 117),Z5813,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2359,Z7701,Z2359,Z2359⟩,Z3335,(R Z5247 u103 103)⟩,⟨⟨(R Z1419 u32 32),(R (R Z6097 u64 64) u128 128),(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2560,Z3690,(R (R (R Z5371 u90 90) u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5397 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1586 96),Z6218,(R u96 Z1586 96),(R u96 Z1586 96)⟩,Z2679,Z3775⟩,⟨⟨Z493,(R (R Z5661 u103 103) u126 126),Z493,Z493⟩,⟨Z1945,Z6719,Z1945,Z1945⟩,Z2859,(R Z4513 u103 103)⟩,⟨⟨Z833,(R (R Z5748 u103 103) u126 126),Z833,Z833⟩,⟨(R u47 Z2195 47),(R (R Z7292 u64 64) u128 128),(R u47 Z2195 47),(R u47 Z2195 47)⟩,(R u57 Z3015 57),(R Z5156 u86 86)⟩,⟨⟨Z1181,Z5836,Z1181,Z1181⟩,(R u47 Z2407 47),Z3477,Z5284⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z5417 u90 90) u126 126),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1680,Z6334,Z1680,Z1680⟩,(R u53 Z2726 53),Z3826⟩,⟨⟨(R u29 (R u15 Z615 15) 29),Z5679,(R u29 (R u15 Z615 15) 29),(R u29 (R u15 Z615 15) 29)⟩,⟨Z2032,Z6908,Z2032,Z2032⟩,(R Z2910 u128 128),(R (R Z5057 u86 86) u90 90)⟩,⟨⟨Z917,Z5768,Z917,Z917⟩,⟨(R Z2268 u36 36),(R (R Z7422 u64 64) u128 128),(R Z2268 u36 36),(R Z2268 u36 36)⟩,(R Z3074 u64 64),(R Z5175 u86 86)⟩,⟨⟨Z1302,Z5853,Z1302,Z1302⟩,(R u47 Z2455 47),Z3563,Z5306⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u72 72) u79 79),Z5472,(R (R (R Z328 u67 67) u72 72) u79 79),(R (R (R Z328 u67 67) u72 72) u79 79)⟩,⟨(R Z1789 u36 36),Z6470,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u117 Z2748 117),Z3861⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z5699,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u57 Z2089 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2934 121),(R (R Z5081 u86 86) u90 90)⟩,⟨⟨(R u4 Z982 4),Z5793,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2342 u111 111),Z7584,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R (R Z3183 u30 30) u61 61),(R Z5202 u90 90)⟩,⟨⟨Z1373,Z6010,Z1373,Z1373⟩,(R (R Z2503 u111 111) u128 128),Z3613,(R Z5353 u90 90)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5493,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u53 Z1874 53),Z6634,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2807 53),Z3886⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z5722 u103 103),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z2154,Z7198,Z2154,Z2154⟩,(R u57 Z2953 57),(R (R Z5127 u86 86) u103 103)⟩,⟨⟨(R Z1098 u30 30),Z5817,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2375,(R (R Z7786 u64 64) u128 128),Z2375,Z2375⟩,Z3351,Z5251⟩,⟨⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z6110,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,Z2585,Z3710,(R Z5378 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5383 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1553,Z6146,Z1553,Z1553⟩,Z2634,Z3726⟩,⟨⟨(R u65 Z430 65),Z5502,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u117 Z1905 117),Z6666,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2818 53),(R Z4309 u90 90)⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z5729 u103 103),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z2183,(R (R Z7237 u64 64) u128 128),Z2183,Z2183⟩,(R u121 Z2975 121),(R (R Z5136 u86 86) u126 126)⟩,⟨⟨Z1135,Z5822,Z1135,Z1135⟩,⟨(R u78 Z2383 78),(R (R Z7814 u64 64) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3359,(R Z5265 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5402 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6266,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,Z2694,Z3784⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5666,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1973,(R (R Z6792 u64 64) u128 128),Z1973,Z1973⟩,(R Z2880 u64 64),Z4587⟩,⟨⟨Z875,Z5753,Z875,Z875⟩,⟨(R Z2237 u111 111),(R (R Z7331 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 Z3029 121),(R (R Z5163 u86 86) u126 126)⟩,⟨⟨(R Z1203 u32 32),Z5842,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u47 Z2412 47),Z3527,(R Z5290 u126 126)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5447,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1734 u36 36),Z6358,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R u53 Z2736 53) u61 61),Z3832⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5686,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z2045,(R (R Z6931 u64 64) u128 128),Z2045,Z2045⟩,(R u57 Z2918 57),(R Z5067 u86 86)⟩,⟨⟨Z954,Z5774,Z954,Z954⟩,⟨Z2274,(R (R Z7460 u64 64) u128 128),Z2274,Z2274⟩,(R Z3100 u128 128),(R Z5180 u86 86)⟩,⟨⟨Z1343,Z5870,Z1343,Z1343⟩,(R u47 Z2463 47),Z3575,(R Z5315 u90 90)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z5478,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u100 (R u68 Z1848 68) 100),Z6510,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,(R u53 Z2757 53),Z3873⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z5707 u126 126),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u121 Z2121 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2942 121),(R (R Z5087 u86 86) u90 90)⟩,⟨⟨(R u4 Z990 4),Z5799,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2348,(R (R Z7659 u64 64) u128 128),Z2348,Z2348⟩,(R Z3259 u128 128),Z5214⟩,⟨⟨Z1394,Z6050,Z1394,Z1394⟩,(R u57 (R u53 Z2518 53) 57),Z3641,(R (R Z5361 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5388 u90 90) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z6166 u64 64) u128 128),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,Z2661,Z3733⟩,⟨⟨Z450,(R Z5508 u126 126),Z450,Z450⟩,⟨Z1924,Z6682,Z1924,Z1924⟩,(R u53 Z2822 53),(R Z4471 u103 103)⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z5734 u103 103),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z2187,Z7261,Z2187,Z2187⟩,(R u57 Z3002 57),(R (R Z5142 u86 86) u103 103)⟩,⟨⟨Z1161,Z5827,Z1161,Z1161⟩,⟨(R u78 Z2392 78),(R (R Z7845 u64 64) u128 128),(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3412,Z5273⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5409 u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z6286,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,(R u100 Z2706 100),Z3794⟩,⟨⟨(R u4 Z557 4),(R Z5670 u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1978,(R (R Z6873 u64 64) u128 128),Z1978,Z1978⟩,Z2892,Z4661⟩,⟨⟨Z885,Z5761,Z885,Z885⟩,⟨Z2243,(R (R Z7387 u64 64) u128 128),Z2243,Z2243⟩,(R u121 Z3039 121),(R Z5167 u86 86)⟩,⟨⟨(R u57 Z1239 57),Z5846,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u47 (R u15 Z2416 15) 47),Z3536,Z5294⟩⟩,⟨⟨⟨Z244,(R Z5455 u103 103),Z244,Z244⟩,⟨(R u100 Z1750 100),(R (R Z6398 u64 64) u128 128),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u117 Z2740 117),Z3839⟩,⟨⟨(R u78 Z682 78),(R Z5691 u126 126),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u100 Z2067 100),(R (R Z6958 u64 64) u128 128),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z2927 57),(R (R Z5071 u86 86) u126 126)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5784 u126 126),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u100 Z2282 100),(R (R Z7485 u64 64) u128 128),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R Z3104 u128 128),(R Z5189 u86 86)⟩,⟨⟨Z1349,Z5962,Z1349,Z1349⟩,Z2472,Z3586,(R Z5319 u90 90)⟩⟩,⟨⟨⟨(R u4 Z347 4),Z5485,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u100 (R u68 Z1857 68) 100),(R (R Z6529 u64 64) u128 128),(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,(R u53 Z2761 53),Z3877⟩,⟨⟨(R u15 Z708 15),(R Z5714 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z2136,(R (R Z7169 u64 64) u128 128),Z2136,Z2136⟩,Z2946,(R Z5093 u86 86)⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),(R Z5809 u126 126),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z2353,(R (R Z7681 u64 64) u128 128),Z2353,Z2353⟩,Z3317,Z5219⟩,⟨⟨Z1404,Z6078,Z1404,Z1404⟩,(R u121 (R u117 Z2544 117) 121),Z3670,(R (R Z5368 u90 90) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5394 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z1572 15),Z6206,(R u15 Z1572 15),(R u15 Z1572 15)⟩,Z2668,Z3756⟩,⟨⟨(R Z466 u14 14),(R Z5658 u103 103),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1937,(R (R Z6697 u64 64) u128 128),Z1937,Z1937⟩,(R u117 Z2843 117),Z4489⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5742 u103 103),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z2191,(R (R Z7282 u64 64) u128 128),Z2191,Z2191⟩,(R u57 Z3012 57),(R Z5150 u86 86)⟩,⟨⟨Z1176,(R Z5833 u126 126),Z1176,Z1176⟩,(R u47 Z2404 47),Z3418,Z5278⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5414 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6326,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R u53 Z2722 53),Z3806⟩,⟨⟨(R u4 Z564 4),Z5676,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u47 Z1986 47),Z6895,(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R Z2907 u128 128),Z4719⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z5765,(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R Z2264 u36 36),(R (R Z7410 u64 64) u128 128),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3061,(R Z5171 u86 86)⟩,⟨⟨(R u121 Z1276 121),(R Z5850 u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u47 (R u15 Z2420 15) 47),Z3543,(R Z5301 u126 126)⟩⟩,⟨⟨⟨(R (R (R Z277 u66 66) u72 72) u86 86),(R Z5460 u103 103),(R (R (R Z277 u66 66) u72 72) u86 86),(R (R (R Z277 u66 66) u72 72) u86 86)⟩,⟨Z1782,Z6426,Z1782,Z1782⟩,(R u117 Z2744 117),Z3858⟩,⟨⟨(R u78 Z687 78),Z5695,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z7008 u64 64) u128 128),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u121 Z2931 121),(R (R Z5078 u86 86) u90 90)⟩,⟨⟨(R u4 Z976 4),(R Z5788 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2313,Z7557,Z2313,Z2313⟩,(R (R (R Z3180 u30 30) u61 61) u64 64),(R Z5193 u90 90)⟩,⟨⟨Z1364,Z5986,Z1364,Z1364⟩,Z2498,Z3594,(R (R Z5325 u90 90) u126 126)⟩⟩,⟨⟨⟨Z387,Z5490,Z387,Z387⟩,⟨(R u100 (R u68 Z1863 68) 100),(R (R Z6598 u64 64) u128 128),(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,(R u117 Z2782 117),Z3882⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z5718 u103 103),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z2147,Z7184,Z2147,Z2147⟩,(R u57 Z2950 57),(R Z5098 u86 86)⟩,⟨⟨Z1079,(R Z5814 u126 126),Z1079,Z1079⟩,⟨Z2360,(R (R Z7722 u64 64) u128 128),Z2360,Z2360⟩,Z3337,Z5248⟩,⟨⟨(R u96 Z1427 96),(R (R Z6098 u64 64) u128 128),(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2576,Z3691,(R (R Z5372 u90 90) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z5398 u90 90),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u96 Z1588 96),Z6226,(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2684,Z3776⟩,⟨⟨(R u15 Z512 15),(R Z5662 u103 103),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1949,Z6725,Z1949,Z1949⟩,Z2865,(R Z4515 u103 103)⟩,⟨⟨(R u65 Z840 65),(R Z5749 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2198,Z7298,Z2198,Z2198⟩,Z3024,(R Z5158 u86 86)⟩,⟨⟨Z1182,(R Z5837 u126 126),Z1182,Z1182⟩,(R u47 (R u15 Z2408 15) 47),Z3491,Z5285⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5443 u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u65 Z1698 65),Z6342,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2729 53),Z3827⟩,⟨⟨(R u29 Z618 29),Z5680,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z2033,Z6910,Z2033,Z2033⟩,(R Z2911 u128 128),(R Z5058 u86 86)⟩,⟨⟨Z924,Z5769,Z924,Z924⟩,⟨Z2269,(R (R Z7433 u64 64) u128 128),Z2269,Z2269⟩,(R Z3075 u64 64),(R (R Z5176 u86 86) u126 126)⟩,⟨⟨(R Z1310 u30 30),Z5856,(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R u47 Z2456 47),Z3566,Z5309⟩⟩,⟨⟨⟨(R (R (R (R Z329 u67 67) u72 72) u79 79) u103 103),Z5473,(R (R (R (R Z329 u67 67) u72 72) u79 79) u103 103),(R (R (R (R Z329 u67 67) u72 72) u79 79) u103 103)⟩,⟨(R Z1790 u36 36),Z6474,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u117 Z2752 117),Z3862⟩,⟨⟨(R u78 Z693 78),(R Z5703 u126 126),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u57 Z2095 57),(R (R Z7033 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2935 121),(R (R Z5082 u86 86) u90 90)⟩,⟨⟨(R u4 Z984 4),(R Z5794 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2344 u111 111),Z7586,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R (R Z3184 u30 30) u64 64),(R Z5205 u90 90)⟩,⟨⟨Z1375,Z6014,Z1375,Z1375⟩,(R (R Z2504 u111 111) u128 128),Z3620,(R Z5354 u90 90)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5495,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u53 Z1879 53),Z6646,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2808 53),(R Z4185 u86 86)⟩,⟨⟨(R u15 Z716 15),(R (R Z5723 u103 103) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z2157,(R (R Z7201 u64 64) u128 128),Z2157,Z2157⟩,(R u57 Z2954 57),(R Z5128 u86 86)⟩,⟨⟨(R Z1100 u30 30),Z5818,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2376,(R (R Z7790 u64 64) u128 128),Z2376,Z2376⟩,Z3352,Z5257⟩,⟨⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z6122,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,Z2607,Z3712,(R Z5379 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5385 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u29 Z1564 29),Z6150,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2635,Z3727⟩,⟨⟨(R u65 Z431 65),Z5505,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u117 Z1907 117),(R (R Z6669 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2819 53),(R Z4311 u90 90)⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R (R Z5730 u103 103) u126 126),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z2184,Z7244,Z2184,Z2184⟩,(R u121 Z2980 121),(R Z5137 u86 86)⟩,⟨⟨Z1151,Z5824,Z1151,Z1151⟩,⟨Z2385,(R (R Z7817 u64 64) u128 128),Z2385,Z2385⟩,Z3373,(R (R Z5266 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5404 u90 90),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6270,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,Z2697,Z3786⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5667,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1974,(R (R Z6828 u64 64) u128 128),Z1974,Z1974⟩,(R Z2881 u64 64),Z4603⟩,⟨⟨Z877,Z5757,Z877,Z877⟩,⟨(R Z2238 u111 111),(R (R Z7342 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 Z3036 121),(R Z5164 u86 86)⟩,⟨⟨(R u96 Z1217 96),Z5843,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u47 Z2413 47),Z3530,Z5291⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5451,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1735 u36 36),Z6366,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u117 Z2737 117),Z3833⟩,⟨⟨(R u78 Z679 78),Z5688,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z2046,Z6937,Z2046,Z2046⟩,(R u57 Z2920 57),(R Z5068 u86 86)⟩,⟨⟨Z956,(R Z5777 u126 126),Z956,Z956⟩,⟨(R u100 Z2276 100),Z7474,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R Z3101 u128 128),(R Z5182 u86 86)⟩,⟨⟨Z1346,(R Z5871 u126 126),Z1346,Z1346⟩,Z2465,Z3577,(R (R Z5316 u90 90) u103 103)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z5479 u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u100 (R u68 Z1851 68) 100),Z6514,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,(R u53 Z2758 53),Z3874⟩,⟨⟨(R u78 Z700 78),(R Z5708 u103 103),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u121 Z2125 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2943 121),(R Z5090 u86 86)⟩,⟨⟨Z1023,(R Z5800 u126 126),Z1023,Z1023⟩,⟨Z2349,(R (R Z7666 u64 64) u128 128),Z2349,Z2349⟩,(R (R Z3260 u111 111) u128 128),Z5215⟩,⟨⟨Z1396,Z6054,Z1396,Z1396⟩,(R u57 (R u53 Z2524 53) 57),Z3642,(R Z5362 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5389 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u29 Z1568 29),Z6178,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2665,Z3737⟩,⟨⟨Z456,(R Z5653 u103 103),Z456,Z456⟩,⟨Z1926,(R (R Z6685 u64 64) u128 128),Z1926,Z1926⟩,(R u117 Z2833 117),Z4475⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z5735 u103 103),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z2188,(R (R Z7264 u64 64) u128 128),Z2188,Z2188⟩,(R u57 Z3003 57),(R (R Z5144 u86 86) u103 103)⟩,⟨⟨Z1163,(R Z5830 u126 126),Z1163,Z1163⟩,⟨(R Z2395 u126 126),(R (R Z7851 u64 64) u128 128),(R Z2395 u126 126),(R Z2395 u126 126)⟩,Z3413,(R Z5275 u126 126)⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),(R (R Z5410 u90 90) u126 126),(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z6290 u64 64) u128 128),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,(R u100 Z2709 100),Z3799⟩,⟨⟨(R u4 Z560 4),Z5671,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u47 Z1982 47),(R (R Z6877 u64 64) u128 128),(R u47 Z1982 47),(R u47 Z1982 47)⟩,Z2898,Z4663⟩,⟨⟨Z887,Z5762,Z887,Z887⟩,⟨Z2245,(R (R Z7394 u64 64) u128 128),Z2245,Z2245⟩,(R u121 Z3040 121),(R Z5168 u86 86)⟩,⟨⟨(R u57 (R u29 Z1242 29) 57),Z5847,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,(R u47 (R u15 Z2417 15) 47),Z3538,Z5295⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5456 u103 103),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1755,Z6402,Z1755,Z1755⟩,(R u117 Z2741 117),Z3841⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z5692,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u100 Z2068 100),(R (R Z6970 u64 64) u128 128),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z2928 57),(R Z5072 u86 86)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5785,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u100 Z2285 100),(R (R Z7488 u64 64) u128 128),(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z5190 u86 86) u126 126)⟩,⟨⟨Z1358,Z5966,Z1358,Z1358⟩,(R Z2480 u64 64),Z3589,(R Z5320 u90 90)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R Z5486 u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6581,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,(R u53 Z2762 53),Z3879⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R (R Z5715 u103 103) u126 126),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z2137,(R (R Z7172 u64 64) u128 128),Z2137,Z2137⟩,(R u57 Z2947 57),(R Z5094 u86 86)⟩,⟨⟨(R u53 (R u29 Z1041 29) 53),Z5811,(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z2354,(R (R Z7684 u64 64) u128 128),Z2354,Z2354⟩,Z3321,(R Z5220 u126 126)⟩,⟨⟨Z1409,Z6082,Z1409,Z1409⟩,(R u121 (R u117 Z2550 117) 121),Z3675,(R (R Z5369 u90 90) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5395 u90 90) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z1573 15),Z6210,(R u15 Z1573 15),(R u15 Z1573 15)⟩,Z2671,Z3762⟩,⟨⟨(R u78 Z473 78),(R Z5659 u103 103),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1939,(R (R Z6698 u64 64) u128 128),Z1939,Z1939⟩,(R u117 Z2845 117),Z4509⟩,⟨⟨(R u1 Z814 1),(R (R Z5745 u103 103) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2193,(R (R Z7286 u64 64) u128 128),Z2193,Z2193⟩,(R u57 Z3013 57),(R Z5153 u86 86)⟩,⟨⟨Z1177,Z5834,Z1177,Z1177⟩,(R u47 (R u15 Z2405 15) 47),Z3470,Z5282⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z5415 u90 90) u126 126),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u1 Z1663 1),Z6330,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2724 53),Z3809⟩,⟨⟨(R u4 Z566 4),Z5677,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1990,Z6901,Z1990,Z1990⟩,Z2908,(R Z4729 u126 126)⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),(R Z5766 u126 126),(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨(R Z2266 u36 36),Z7412,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3072,(R Z5173 u86 86)⟩,⟨⟨(R u121 Z1277 121),Z5851,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u47 (R u15 Z2421 15) 47),Z3546,Z5302⟩⟩,⟨⟨⟨Z281,(R (R Z5462 u103 103) u126 126),Z281,Z281⟩,⟨(R Z1787 u36 36),Z6442,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u117 Z2745 117),Z3859⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z5697,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨Z2083,(R (R Z7021 u64 64) u128 128),Z2083,Z2083⟩,(R u121 Z2932 121),(R (R Z5079 u86 86) u90 90)⟩,⟨⟨(R u4 Z978 4),Z5789,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2320 u61 61),Z7567,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R (R (R Z3181 u30 30) u61 61) u64 64),(R Z5199 u90 90)⟩,⟨⟨Z1367,Z5994,Z1367,Z1367⟩,(R (R Z2501 u111 111) u128 128),Z3595,(R Z5326 u90 90)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5491,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u100 (R u68 Z1864 68) 100),(R (R Z6626 u64 64) u128 128),(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,(R u117 Z2785 117),Z3883⟩,⟨⟨(R u15 Z713 15),(R Z5720 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z2149,(R (R Z7187 u64 64) u128 128),Z2149,Z2149⟩,(R u57 Z2951 57),(R (R Z5100 u86 86) u126 126)⟩,⟨⟨Z1082,Z5815,Z1082,Z1082⟩,⟨Z2362,(R (R Z7726 u64 64) u128 128),Z2362,Z2362⟩,Z3339,Z5249⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6102,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2581,Z3692,(R Z5374 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5399 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1597,Z6242,Z1597,Z1597⟩,(R Z2689 u36 36),Z3778⟩,⟨⟨Z535,Z5663,Z535,Z535⟩,⟨Z1968,(R (R Z6730 u64 64) u128 128),Z1968,Z1968⟩,Z2872,(R Z4551 u103 103)⟩,⟨⟨(R u65 Z843 65),(R (R Z5750 u103 103) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u47 Z2207 47),Z7303,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u121 Z3026 121),(R Z5159 u86 86)⟩,⟨⟨Z1186,Z5838,Z1186,Z1186⟩,(R u47 Z2409 47),Z3495,Z5287⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5444,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1712,(R (R Z6345 u64 64) u128 128),Z1712,Z1712⟩,(R u53 Z2731 53),Z3828⟩,⟨⟨(R u29 Z619 29),Z5683,(R u29 Z619 29),(R u29 Z619 29)⟩,⟨Z2038,(R (R Z6916 u64 64) u128 128),Z2038,Z2038⟩,(R u57 Z2914 57),(R Z5063 u86 86)⟩,⟨⟨Z935,Z5770,Z935,Z935⟩,⟨(R u100 Z2270 100),Z7442,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3092,(R Z5177 u86 86)⟩,⟨⟨(R Z1311 u30 30),Z5859,(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R u47 Z2458 47),Z3568,(R Z5310 u126 126)⟩⟩,⟨⟨⟨(R (R (R (R Z332 u67 67) u72 72) u79 79) u103 103),Z5474,(R (R (R (R Z332 u67 67) u72 72) u79 79) u103 103),(R (R (R (R Z332 u67 67) u72 72) u79 79) u103 103)⟩,⟨(R u100 Z1799 100),Z6486,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u53 Z2754 53),Z3863⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z5704,(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u121 Z2112 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2936 121),(R (R Z5083 u86 86) u90 90)⟩,⟨⟨(R u4 Z986 4),Z5795,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2345 u111 111),Z7601,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3211,(R (R Z5206 u90 90) u126 126)⟩,⟨⟨Z1389,Z6022,Z1389,Z1389⟩,(R (R Z2505 u111 111) u128 128),Z3629,(R Z5355 u90 90)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5497 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u53 Z1885 53),(R (R Z6650 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2809 53),(R Z4187 u86 86)⟩,⟨⟨(R u15 Z717 15),(R Z5724 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z2159,Z7210,Z2159,Z2159⟩,(R u57 Z2955 57),(R Z5129 u86 86)⟩,⟨⟨(R Z1101 u30 30),Z5819,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u78 Z2378 78),(R (R Z7793 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3353,(R Z5260 u103 103)⟩,⟨⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z6126,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,Z2611,Z3713,(R (R Z5380 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5386 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6154,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,Z2639,Z3729⟩,⟨⟨Z436,(R Z5506 u126 126),Z436,Z436⟩,⟨(R u117 Z1914 117),(R (R Z6670 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2820 53),Z4343⟩,⟨⟨(R u15 Z722 15),(R Z5731 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z2185,(R (R Z7247 u64 64) u128 128),Z2185,Z2185⟩,(R u57 Z3000 57),(R (R Z5140 u86 86) u103 103)⟩,⟨⟨Z1153,Z5825,Z1153,Z1153⟩,⟨(R u78 Z2387 78),(R (R Z7836 u64 64) u128 128),(R u78 Z2387 78),(R u78 Z2387 78)⟩,Z3375,(R Z5267 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5406 u90 90) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1638 96),Z6274,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u100 Z2700 100),Z3787⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5668,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1975,(R (R Z6855 u64 64) u128 128),Z1975,Z1975⟩,Z2882,Z4649⟩,⟨⟨Z879,(R Z5759 u126 126),Z879,Z879⟩,⟨(R Z2240 u111 111),Z7366,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u121 Z3037 121),(R Z5165 u86 86)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u86 86),Z5844,(R (R (R Z1231 u72 72) u84 84) u86 86),(R (R (R Z1231 u72 72) u84 84) u86 86)⟩,(R u47 (R u15 Z2414 15) 47),Z3531,Z5292⟩⟩,⟨⟨⟨Z225,Z5453,Z225,Z225⟩,⟨(R Z1736 u36 36),Z6382,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u117 Z2738 117),Z3835⟩,⟨⟨(R u78 Z680 78),Z5689,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z2052 u36 36),Z6940,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z2922 57),(R Z5069 u86 86)⟩,⟨⟨Z961,Z5778,Z961,Z961⟩,⟨(R u100 Z2279 100),(R (R Z7478 u64 64) u128 128),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3102,(R (R Z5185 u86 86) u126 126)⟩,⟨⟨Z1347,(R Z5872 u126 126),Z1347,Z1347⟩,Z2467,Z3583,(R Z5317 u90 90)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z5481,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u100 (R u68 Z1853 68) 100),Z6517,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,(R u53 Z2759 53),Z3875⟩,⟨⟨(R u15 Z706 15),(R Z5709 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u121 Z2126 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2944 121),(R (R Z5091 u86 86) u103 103)⟩,⟨⟨(R u53 Z1027 53),Z5801,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2350,(R (R Z7672 u64 64) u128 128),Z2350,Z2350⟩,(R (R Z3261 u111 111) u128 128),Z5216⟩,⟨⟨Z1398,Z6074,Z1398,Z1398⟩,(R u57 (R u53 Z2525 53) 57),Z3645,(R (R Z5365 u90 90) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5390 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6182,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,Z2666,Z3739⟩,⟨⟨(R Z461 u14 14),(R Z5654 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1928,(R (R Z6686 u64 64) u128 128),Z1928,Z1928⟩,(R u117 Z2834 117),Z4477⟩,⟨⟨Z758,(R (R Z5736 u103 103) u126 126),Z758,Z758⟩,⟨Z2189,Z7278,Z2189,Z2189⟩,(R u57 Z3010 57),(R (R Z5147 u86 86) u103 103)⟩,⟨⟨Z1169,Z5831,Z1169,Z1169⟩,(R u47 Z2402 47),Z3415,Z5276⟩⟩,⟨⟨⟨Z175,(R Z5411 u90 90),Z175,Z175⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6302,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,(R Z2714 u84 84),Z3801⟩,⟨⟨(R u4 Z561 4),Z5673,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1984,(R (R Z6880 u64 64) u128 128),Z1984,Z1984⟩,Z2904,(R Z4667 u126 126)⟩,⟨⟨(R (R (R (R Z911 u66 66) u84 84) u86 86) u90 90),Z5763,(R (R (R (R Z911 u66 66) u84 84) u86 86) u90 90),(R (R (R (R Z911 u66 66) u84 84) u86 86) u90 90)⟩,⟨Z2248,(R (R Z7397 u64 64) u128 128),Z2248,Z2248⟩,(R u121 Z3041 121),(R Z5169 u86 86)⟩,⟨⟨(R u57 Z1244 57),(R Z5848 u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u47 Z2418 47),Z3539,(R Z5296 u126 126)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5457 u103 103),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1763 u66 66),Z6414,(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u117 Z2742 117),Z3854⟩,⟨⟨(R u78 Z685 78),Z5693,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z2070,(R (R Z6981 u64 64) u128 128),Z2070,Z2070⟩,(R (R u57 Z2929 57) u61 61),(R (R Z5073 u86 86) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5786 u126 126),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z2291 u76 76),(R (R Z7511 u64 64) u128 128),(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R u121 (R u117 Z3148 117) 121),(R Z5191 u86 86)⟩,⟨⟨Z1359,Z5974,Z1359,Z1359⟩,Z2491,Z3591,(R Z5321 u90 90)⟩⟩,⟨⟨⟨(R u4 Z352 4),Z5487,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6594,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,(R u53 Z2763 53),Z3880⟩,⟨⟨(R u15 Z710 15),(R Z5716 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z2138,Z7173,Z2138,Z2138⟩,(R u57 Z2948 57),(R Z5095 u86 86)⟩,⟨⟨(R u117 Z1062 117),(R Z5812 u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2356,(R (R Z7687 u64 64) u128 128),Z2356,Z2356⟩,Z3331,Z5221⟩,⟨⟨(R Z1415 u32 32),Z6094,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3677,(R (R Z5370 u90 90) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5396 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1584 96),Z6217,(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2677,Z3763⟩,⟨⟨(R (R (R Z490 u66 66) u76 76) u90 90),(R Z5660 u103 103),(R (R (R Z490 u66 66) u76 76) u90 90),(R (R (R Z490 u66 66) u76 76) u90 90)⟩,⟨Z1942,(R (R Z6710 u64 64) u128 128),Z1942,Z1942⟩,(R u117 Z2847 117),Z4511⟩,⟨⟨(R u1 Z817 1),(R Z5747 u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u47 Z2194 47),(R (R Z7289 u64 64) u128 128),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u57 Z3014 57),(R (R Z5155 u86 86) u126 126)⟩,⟨⟨Z1180,(R Z5835 u126 126),Z1180,Z1180⟩,(R u47 Z2406 47),Z3471,(R Z5283 u126 126)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5416 u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u1 Z1672 1),Z6333,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u53 Z2725 53),Z3823⟩,⟨⟨Z599,(R Z5678 u126 126),Z599,Z599⟩,⟨Z2030,Z6902,Z2030,Z2030⟩,(R Z2909 u128 128),(R Z4731 u126 126)⟩,⟨⟨(R (R (R (R Z916 u66 66) u84 84) u86 86) u90 90),Z5767,(R (R (R (R Z916 u66 66) u84 84) u86 86) u90 90),(R (R (R (R Z916 u66 66) u84 84) u86 86) u90 90)⟩,⟨(R Z2267 u36 36),Z7421,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R Z3073 u64 64),(R Z5174 u86 86)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z5852 u126 126),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2454,Z3550,(R Z5305 u126 126)⟩⟩,⟨⟨⟨(R u15 Z301 15),Z5465,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1788 u36 36),(R (R Z6446 u64 64) u128 128),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u117 Z2747 117),Z3860⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z5698,(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u57 Z2086 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2933 121),(R (R Z5080 u86 86) u90 90)⟩,⟨⟨(R u4 Z980 4),Z5792,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2330,Z7576,Z2330,Z2330⟩,(R (R (R Z3182 u30 30) u61 61) u64 64),(R Z5201 u90 90)⟩,⟨⟨Z1372,Z6006,Z1372,Z1372⟩,(R Z2502 u111 111),Z3596,(R (R Z5352 u90 90) u103 103)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5492 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1871,Z6630,Z1871,Z1871⟩,Z2806,Z3884⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z5721 u103 103),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z2151,Z7193,Z2151,Z2151⟩,(R u57 Z2952 57),(R Z5101 u86 86)⟩,⟨⟨Z1088,(R Z5816 u126 126),Z1088,Z1088⟩,⟨Z2365,Z7782,Z2365,Z2365⟩,Z3341,Z5250⟩,⟨⟨(R u29 Z1461 29),Z6106,(R u29 Z1461 29),(R u29 Z1461 29)⟩,Z2582,Z3696,(R Z5375 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5400 u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1605 u79 79) u93 93),Z6246,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,(R Z2690 u36 36),Z3780⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5664,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1971,(R (R Z6763 u64 64) u128 128),Z1971,Z1971⟩,Z2875,Z4563⟩,⟨⟨(R u65 Z851 65),(R Z5751 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2213,(R (R Z7306 u64 64) u128 128),Z2213,Z2213⟩,(R u121 Z3027 121),(R Z5161 u86 86)⟩,⟨⟨Z1195,Z5839,Z1195,Z1195⟩,(R u47 (R u15 Z2410 15) 47),Z3501,Z5288⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5445,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1720,(R (R Z6346 u64 64) u128 128),Z1720,Z1720⟩,(R u53 Z2732 53),Z3829⟩,⟨⟨(R u78 Z632 78),Z5684,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z2040,Z6917,Z2040,Z2040⟩,(R u57 Z2916 57),(R Z5065 u86 86)⟩,⟨⟨Z938,Z5771,Z938,Z938⟩,⟨Z2271,(R (R Z7443 u64 64) u128 128),Z2271,Z2271⟩,Z3098,(R Z5178 u86 86)⟩,⟨⟨(R Z1313 u30 30),(R Z5862 u126 126),(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R u47 Z2459 47),Z3572,Z5311⟩⟩,⟨⟨⟨(R (R (R Z333 u67 67) u79 79) u103 103),Z5475,(R (R (R Z333 u67 67) u79 79) u103 103),(R (R (R Z333 u67 67) u79 79) u103 103)⟩,⟨Z1805,(R (R Z6490 u64 64) u128 128),Z1805,Z1805⟩,(R u53 Z2755 53),Z3866⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z5705 u126 126),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u121 Z2115 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2937 121),(R (R Z5085 u86 86) u90 90)⟩,⟨⟨(R u4 Z987 4),Z5797,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2346,Z7641,Z2346,Z2346⟩,(R (R Z3233 u61 61) u64 64),(R Z5207 u90 90)⟩,⟨⟨Z1390,(R (R Z6026 u64 64) u128 128),Z1390,Z1390⟩,(R Z2506 u128 128),Z3635,(R Z5356 u90 90)⟩⟩,⟨⟨⟨(R u65 Z427 65),Z5498,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u53 Z1891 53),Z6654,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2810 53),Z4221⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z5725 u103 103),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z2161,(R (R Z7214 u64 64) u128 128),Z2161,Z2161⟩,(R u57 Z2956 57),(R Z5130 u86 86)⟩,⟨⟨Z1129,Z5820,Z1129,Z1129⟩,⟨Z2379,(R (R Z7807 u64 64) u128 128),Z2379,Z2379⟩,Z3355,(R Z5261 u103 103)⟩,⟨⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z6134,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,Z2622,Z3719,(R Z5381 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18665 ok18665)
