import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s15417 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1117010363385823310) (lf 1138821) (lf 1138821)) (node (lf 3825655833) (lf 8191201133424225517600) (lf 3825655833) (lf 3825655833)) (lf 17114734831) (lf 1117018060839911524)) (node (node (lf 79174434898054) (lf 1144039658134405220) (lf 79174434898054) (lf 79174434898054)) (lf 139650796044470) (lf 8523817073) (lf 1116987273910353964)) (node (node (lf 1319053) (lf 6936696425724523053070) (lf 1319053) (lf 1319053)) (lf 16174948553) (lf 3490135) (lf 1080962874132250676)) (node (node (lf 3154485291) (lf 8559982887014198624278) (lf 3154485291) (lf 3154485291)) (lf 107598678076773038304280612) (lf 1144008872278605868) (lf 102260621803578))) (node (node (node (lf 172037) (lf 1080981565829988436) (lf 172037) (lf 172037)) (node (lf 94905178124558541550665754) (lf 7305766428382346068006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1085497268139327664) (lf 1144050653854679160)) (node (node (lf 14026940557) (lf 1044936275599843384) (lf 14026940557) (lf 14026940557)) (lf 13356277955) (lf 3260685) (lf 1116994970222805038)) (node (node (lf 1812127759) (lf 7231916388498450808846) (lf 1812127759) (lf 1812127759)) (lf 12617996333166656897094) (lf 3424615) (lf 1035926878664048692)) (node (node (lf 91276186993368266130636814) (lf 8560081966206000955414) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 132506789404901) (lf 98964972994612) (lf 963872583160873018))) (node (node (node (lf 1253511) (lf 139646433460308) (lf 1253511) (lf 1253511)) (node (lf 8389107757) (lf 8191327243009885143088) (lf 8389107757) (lf 8389107757)) (lf 2089209) (lf 9150404810258172526636)) (node (node (lf 819738705199775878) (lf 5903624714399380570126) (lf 819738705199775878) (lf 819738705199775878)) (lf 5973286983) (lf 3506479) (lf 8322236462)) (node (node (lf 3422871587) (lf 7674728318260832927758) (lf 3422871587) (lf 3422871587)) (lf 12765696389844703002698) (lf 3506547) (lf 1116992771199696950)) (node (node (lf 131953274978448) (lf 6936696432321592819738) (lf 131953274978448) (lf 131953274978448)) (lf 892971) (lf 9060433996) (lf 117653516173388))) (node (node (node (lf 9597722763) (lf 1035953265466703962) (lf 9597722763) (lf 9597722763)) (node (lf 8523341871) (lf 8191291225207982391364) (lf 8523341871) (lf 8523341871)) (lf 13872496542763149099064) (lf 963864884029325356)) (node (node (lf 14563877013) (lf 8191029986742780477454) (lf 14563877013) (lf 14563877013)) (lf 6107553867) (lf 3547567) (lf 837768491838160948)) (node (node (lf 1035927981128999046) (lf 6789194534027151147028) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 17114587351) (lf 3408255) (lf 963870384137617462)) (node (node (lf 103366241058964) (lf 8560289133987883630618) (lf 103366241058964) (lf 103366241058964)) (lf 7315693613) (lf 8926494804) (lf 1080989262411497548)))) (node (node (node (node (lf 1138823) (lf 136347495645262) (lf 1138823) (lf 1138823)) (node (lf 101717107974297) (lf 8191246169420499304480) (lf 101717107974297) (lf 101717107974297)) (lf 62129454063665) (lf 1144039658738401380)) (node (node (lf 2214731791) (lf 1144040757646032998) (lf 2214731791) (lf 2214731791)) (lf 516145) (lf 1024121) (lf 98961147199534)) (node (node (lf 1548429) (lf 7674566188674247294990) (lf 1548429) (lf 1548429)) (lf 6107603027) (lf 3359067) (lf 1116991671688134708)) (node (node (lf 12550758563) (lf 7010483406417541988374) (lf 12550758563) (lf 12550758563)) (lf 129757943210180) (lf 9060433966) (lf 102260219166778))) (node (node (node (lf 1613957) (lf 136347495645268) (lf 1613957) (lf 1613957)) (node (lf 104466222637226) (lf 7010591507102250238000) (lf 104466222637226) (lf 104466222637226)) (lf 811091) (lf 139647037456508)) (node (node (lf 7674638256168252850316) (lf 7305550241306580729868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 125907571876035) (lf 3162391) (lf 6040420398)) (node (node (lf 6375563279) (lf 8560081961807954444302) (lf 6375563279) (lf 6375563279)) (lf 999917878962077846) (lf 3309929) (lf 1144013269855338548)) (node (node (lf 91277957943849737030778894) (lf 7305757412386998288406) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 136905372803301) (lf 100064618561590) (lf 102262903619642))) (node (node (node (lf 1253509) (lf 117656066408534) (lf 1253509) (lf 1253509)) (node (lf 12685107373) (lf 8191246182614638837816) (lf 12685107373) (lf 12685107373)) (lf 2089191) (lf 7896044227642150830124)) (node (node (lf 2214797335) (lf 7231790287708884205582) (lf 2214797335) (lf 2214797335)) (lf 13490512069) (lf 3473717) (lf 1144046255204073518)) (node (node (lf 1351717) (lf 8191327224318187470862) (lf 1351717) (lf 1351717)) (lf 104576584825607806998102042) (lf 3449251) (lf 100061598564406)) (node (node (lf 3691405331) (lf 7969714100451206758426) (lf 3691405331) (lf 3691405331)) (lf 614443) (lf 131948912148487) (lf 117653516222540))) (node (node (node (lf 11476787339) (lf 126452159529050) (lf 11476787339) (lf 11476787339)) (lf 4228341807) (lf 1024123) (lf 1144008871808499756)) (node (node (lf 6107389979) (lf 6493947546356924235790) (lf 6107389979) (lf 6107389979)) (lf 52232238784583) (lf 3457359) (lf 837768492777685044)) (node (node (lf 7046897705) (lf 8191183112428646236180) (lf 7046897705) (lf 7046897705)) (lf 1826977) (lf 8926494727) (lf 1144014369366687798)) (node (node (lf 11437260579666835849238) (lf 7010510433512864399392) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16175177957) (lf 1035945571099918422) (lf 1117024657037197388)))) (node (node (node (node (lf 1335435) (lf 1117024657037197390) (lf 1335435) (lf 1335435)) (node (lf 136901614280873) (lf 6789194542823244169252) (lf 136901614280873) (lf 136901614280873)) (lf 132507057856689) (lf 1144040758115811430)) (node (node (lf 3288604689) (lf 1144050653250683000) (lf 3288604689) (lf 3288604689)) (lf 499769) (lf 3514795) (lf 1035926877187244078)) (node (node (lf 4228128795) (lf 6789140487533087719438) (lf 4228128795) (lf 4228128795)) (lf 12544308436063486623812) (lf 3490139) (lf 9150548929844295155764)) (node (node (lf 97318390292645) (lf 8191075027137100775446) (lf 97318390292645) (lf 97318390292645)) (lf 13208364209916567371846) (lf 136348502523950) (lf 102262903521338))) (node (node (node (lf 581639) (lf 1080990361923141716) (lf 581639) (lf 581639)) (node (lf 104466155389082) (lf 7231979457584931782704) (lf 104466155389082) (lf 104466155389082)) (lf 8389599349) (lf 1080958476085477420)) (node (node (lf 1220629) (lf 7674566187574735667212) (lf 1220629) (lf 1220629)) (lf 56630151028807) (lf 3309863) (lf 117653516222510)) (node (node (lf 6375858199) (lf 8191183109130111352846) (lf 6375858199) (lf 6375858199)) (lf 12691760790363645214744) (lf 3506539) (lf 7896044233139708969014)) (node (node (lf 7583703087) (lf 8191210135125922136086) (lf 7583703087) (lf 7583703087)) (lf 136905372803273) (lf 1116992772072472630) (lf 1035930177198932026))) (node (node (node (lf 1384593) (lf 9150621006130030886998) (lf 1384593) (lf 1384593)) (node (lf 4228341815) (lf 8191237177614407335996) (lf 4228341815) (lf 4228341815)) (lf 1892535) (lf 94563235102764)) (node (node (lf 3825475609) (lf 5903633721598635327502) (lf 3825475609) (lf 3825475609)) (lf 14027399365) (lf 3473719) (lf 819754093462863924)) (node (node (lf 6641602578041397330052) (lf 8191048004439824875540) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6376087639) (lf 3391869) (lf 963870381587464246)) (node (node (lf 31339638464533) (lf 7010555466210603302938) (lf 31339638464533) (lf 31339638464533)) (lf 1941675) (lf 117656804573262) (lf 139646433132620))) (node (node (node (lf 9887797121270329483268) (lf 1144046255204073562) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8523341879) (lf 8389566525) (lf 9150548925446248644652)) (node (node (lf 10805797013) (lf 7305604285601620901902) (lf 10805797013) (lf 10805797013)) (lf 100949364644900102929465414) (lf 3244369) (lf 98961684267060)) (node (node (lf 15637749927) (lf 6493947550754970746902) (lf 15637749927) (lf 15637749927)) (lf 1712289) (lf 963864887317676076) (lf 9150666024534118629430)) (node (node (lf 101717107859607) (lf 7674638256163890004000) (lf 101717107859607) (lf 101717107859607)) (lf 7584210991) (lf 117656804884566) (lf 1144050653250650188)))) (node (node (node (node (lf 1597603) (lf 1144050653250650190) (lf 1597603) (lf 1597603)) (node (lf 1116994424628740248) (lf 7010555472807673069606) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 1085498367919587504) (lf 1144046255808168048)) (node (node (lf 10805715087) (lf 828747000475746330) (lf 10805715087) (lf 10805715087)) (lf 3825606689) (lf 3211529) (lf 1116992771199516718)) (node (node (lf 6375612439) (lf 6936723447322287325198) (lf 6375612439) (lf 6375612439)) (lf 52232775721031) (lf 3375461) (lf 1116991671688183860)) (node (node (lf 8707655931444491223180) (lf 8191102048734865047574) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 131407143297191) (lf 139647037456430) (lf 1116994970223018042))) (node (node (node (lf 1630343) (lf 131949717749844) (lf 1630343) (lf 1630343)) (node (lf 8389107771) (lf 7674737344151785357360) (lf 8389107771) (lf 8389107771)) (lf 8389566517) (lf 810742496966901804)) (node (node (lf 810731505810817156) (lf 8191183108030599725068) (lf 810731505810817156) (lf 810731505810817156)) (lf 8486466154191170060422) (lf 3359023) (lf 1117010363385823278)) (node (node (lf 10551960982613844475918) (lf 8560136005003482988558) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 14564384921) (lf 3359091) (lf 100060793241654)) (node (node (lf 97318323159184) (lf 8191327228716233981974) (lf 97318323159184) (lf 97318323159184)) (lf 9150666052579047833768) (lf 1116994971095728186) (lf 1116994970491748410))) (node (node (node (lf 7379454317793767374980) (lf 9372026971011221946454) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 4228309039) (lf 8191246185913173721150) (lf 4228309039) (lf 4228309039)) (lf 8121032793) (lf 1144008871808434220)) (node (node (lf 10805780631) (lf 7010438366023221690382) (lf 10805780631) (lf 10805780631)) (lf 15638077641) (lf 3440955) (lf 8486322028001467220020)) (node (node (lf 88858040197222780681601030) (lf 7010483405318030360596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69825364418639) (lf 3506557) (lf 1144014369366638646)) (node (node (lf 101716973625493) (lf 7010609509406131847194) (lf 101716973625493) (lf 101716973625493)) (lf 1941613) (lf 136348502523982) (lf 1144031961552699468))) (node (node (node (lf 5301739535) (lf 9371981942711529554020) (lf 5301739535) (lf 5301739535)) (lf 139650796044470) (lf 17114718399) (lf 1144008871808548908)) (node (node (lf 1269909) (lf 8559982882616152113166) (lf 1269909) (lf 1269909)) (lf 1712209) (lf 3490133) (lf 98964368621620)) (node (node (lf 12416589993) (lf 7305604289999667413014) (lf 12416589993) (lf 12416589993)) (lf 843875) (lf 1080958476085460999) (lf 9372062982216054931510)) (node (node (lf 1515577) (lf 7010591498306157215776) (lf 1515577) (lf 1515577)) (lf 8523735119) (lf 8926494810) (lf 8322187342))))) (node (node (node (node (node (lf 1204357) (lf 117656066375758) (lf 1204357) (lf 1204357)) (node (lf 8120639543) (lf 7969849211738563002400) (lf 8120639543) (lf 8120639543)) (lf 1974385) (lf 125353252061284)) (node (node (lf 9664848006) (lf 9150666050922397696102) (lf 9664848006) (lf 9664848006)) (lf 4228358201) (lf 1040505) (lf 9372062976718496792620)) (node (node (lf 1548449) (lf 7010483402019495477262) (lf 1548449) (lf 1548449)) (lf 16174948497) (lf 3539287) (lf 1116991671688085556)) (node (node (lf 3959791659) (lf 6493974572352735019030) (lf 3959791659) (lf 3959791659)) (lf 107598678076771388835266596) (lf 9060319278) (lf 1116994970222952506))) (node (node (node (lf 1155205) (lf 1117010363385823316) (lf 1155205) (lf 1155205)) (node (lf 94905178124558541550600218) (lf 7674701309857208188966) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 958563) (lf 139646433460229)) (node (node (lf 11879587985) (lf 5682236762817187397644) (lf 11879587985) (lf 11879587985)) (lf 13624713411) (lf 3195157) (lf 102262903357486)) (node (node (lf 4228079639) (lf 7305703364793423233038) (lf 4228079639) (lf 4228079639)) (lf 12617996333166656897046) (lf 3457383) (lf 9372026952319524274228)) (node (node (lf 91277957943850287122169894) (lf 7010591492808599076886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 136905372803303) (lf 1144013270325116980) (lf 9371909862027747311674))) (node (node (node (lf 1384583) (lf 1035945568885227606) (lf 1384583) (lf 1384583)) (node (lf 68723570810925) (lf 8560289146082511536176) (lf 68723570810925) (lf 68723570810925)) (lf 2040039) (lf 819749698503360556)) (node (node (lf 963853893275631750) (lf 6789068429939049660430) (lf 963853893275631750) (lf 963853893275631750)) (lf 5436416069) (lf 3522863) (lf 139646433181742)) (node (node (lf 11208532131) (lf 8191237152325639897102) (lf 11208532131) (lf 11208532131)) (lf 12765696389844703002650) (lf 3539315) (lf 100063880249398)) (node (node (lf 3691421747) (lf 7010483408616565243930) (lf 3691421747) (lf 3691421747)) (lf 909355) (lf 125351037075463) (lf 131948912164940))) (node (node (node (lf 11476770955) (lf 125352647884890) (lf 11476770955) (lf 11476770955)) (node (lf 1040447) (lf 7969930297422576746566) (lf 1040447) (lf 1040447)) (lf 16711884985) (lf 1035922479140995116)) (node (node (lf 12416458905) (lf 5903651735997144842254) (lf 12416458905) (lf 12416458905)) (lf 13624688778) (lf 3375437) (lf 837768491972378676)) (node (node (lf 1035927981061849222) (lf 6936768486617095995412) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 17047478486) (lf 3441023) (lf 1080963973643976758)) (node (node (lf 1499191) (lf 6789140497428692369440) (lf 1499191) (lf 1499191)) (lf 8389501005) (lf 9060712532) (lf 1144039658134208588)))) (node (node (node (node (lf 1204359) (lf 8322236494) (lf 1204359) (lf 1204359)) (node (lf 136901614297269) (lf 8560226086891635212320) (lf 136901614297269) (lf 136901614297269)) (lf 7583965233) (lf 1080990363332509798)) (node (node (lf 2214731789) (lf 1117024657305698416) (lf 2214731789) (lf 2214731789)) (lf 516129) (lf 1024113) (lf 98961281417262)) (node (node (lf 846764701211852940) (lf 7969714093854136991758) (lf 846764701211852940) (lf 846764701211852940)) (lf 6107619411) (lf 3391835) (lf 1144013269855010868)) (node (node (lf 1417261) (lf 7305631311597431685142) (lf 1417261) (lf 1417261)) (lf 129757943210148) (lf 126452897726510) (lf 963872580610670650))) (node (node (node (lf 122887) (lf 8322236500) (lf 122887) (lf 122887)) (node (lf 104466222637210) (lf 8191183127821809025072) (lf 104466222637210) (lf 104466222637210)) (lf 811059) (lf 94563100639276)) (node (node (lf 1812111379) (lf 8190993956846249820172) (lf 1812111379) (lf 1812111379)) (lf 109964384813188) (lf 3408159) (lf 8322121774)) (node (node (lf 6375858203) (lf 6936804512115580141582) (lf 6375858203) (lf 6375858203)) (lf 1777753) (lf 3391851) (lf 837769591349788726)) (node (node (lf 1450033) (lf 7969840199041750106134) (lf 1450033) (lf 1450033)) (lf 132506789388489) (lf 1035927978913873974) (lf 1144016568389943354))) (node (node (node (lf 1384581) (lf 1144031961552732246) (lf 1384581) (lf 1384581)) (node (lf 12685058221) (lf 8191327247407931654200) (lf 12685058221) (lf 12685058221)) (lf 2089175) (lf 8855274919476792344620)) (node (node (lf 2214797333) (lf 7674512145478718750734) (lf 2214797333) (lf 2214797333)) (lf 14027399367) (lf 3522869) (lf 136347764326446)) (node (node (lf 55528894308389) (lf 8560289127390813863950) (lf 55528894308389) (lf 55528894308389)) (lf 1826911) (lf 3187075) (lf 1080963973643878454)) (node (node (lf 1482805) (lf 8191075029336124031002) (lf 1482805) (lf 1482805)) (lf 109412288176133264657432618) (lf 8926494796) (lf 126450682986572))) (node (node (node (lf 13624270987) (lf 1144040757645852762) (lf 13624270987) (lf 13624270987)) (lf 8523341883) (lf 1040507) (lf 963864884297777196)) (node (node (lf 12550627475) (lf 6789095451536813932558) (lf 12550627475) (lf 12550627475)) (lf 44535523106831) (lf 3490127) (lf 837768495059386420)) (node (node (lf 11342766245) (lf 8191201126827155750932) (lf 11342766245) (lf 11342766245)) (lf 14966988961) (lf 94563100622855) (lf 8855473083357955145782)) (node (node (lf 11437260579116744491030) (lf 6789194540624220913696) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16175177901) (lf 1080981567239487574) (lf 131949717749836)))) (node (node (node (node (lf 1597579) (lf 131949717749838) (lf 1597579) (lf 1597579)) (node (lf 136901614280857) (lf 6936768495413189017636) (lf 136901614280857) (lf 136901614280857)) (lf 132507057660081) (lf 131950321827952)) (node (node (lf 5436088337) (lf 675618016075104270) (lf 5436088337) (lf 5436088337)) (lf 4094042145) (lf 3547567) (lf 1080962874132037678)) (node (node (lf 6375612443) (lf 7231862345302922264590) (lf 6375612443) (lf 6375612443)) (lf 12544308436063486623764) (lf 3539291) (lf 963869284625989684)) (node (node (lf 97318390243469) (lf 8191093041535610290198) (lf 97318390243469) (lf 97318390243469)) (lf 13208364209916567371814) (lf 8926494766) (lf 1144016568389845050))) (node (node (node (lf 1171591) (lf 126452159529044) (lf 1171591) (lf 1171591)) (node (lf 1548349) (lf 8191210149419573297200) (lf 1548349) (lf 1548349)) (lf 8121131093) (lf 94566321864748)) (node (node (lf 10182836929063844724740) (lf 7674638245168773726220) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 56630687899719) (lf 3440941) (lf 131948912214062)) (node (node (lf 6375858191) (lf 7010609502809062080526) (lf 6375858191) (lf 6375858191)) (lf 12691900403601495359512) (lf 3539307) (lf 837769592289312822)) (node (node (lf 7583703085) (lf 8191237156723686408214) (lf 7583703085) (lf 7583703085)) (lf 136905372803241) (lf 100064484622390) (lf 9371981919621785370682))) (node (node (node (lf 1646737) (lf 1035945570361720918) (lf 1646737) (lf 1646737)) (node (lf 4228341807) (lf 7969885255928744820796) (lf 4228341807) (lf 4228341807)) (lf 1761463) (lf 94563637755948)) (node (node (lf 5972959257) (lf 6493929531958414721038) (lf 5972959257) (lf 5972959257)) (lf 14564270277) (lf 3522871) (lf 819754093865517108)) (node (node (lf 8412490009117514285188) (lf 6051252713483388846100) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69825364451407) (lf 3416479) (lf 1080963973643927606)) (node (node (lf 33538661720085) (lf 7674638252865355120666) (lf 33538661720085) (lf 33538661720085)) (lf 1958091) (lf 9060433998) (lf 1080981565829988428))) (node (node (node (lf 11611021453) (lf 136347764326490) (lf 11611021453) (lf 11611021453)) (lf 8523341871) (lf 14020088513050675347516) (lf 963864886579478572)) (node (node (lf 12684894363) (lf 7674539167076483022862) (lf 12684894363) (lf 12684894363)) (lf 100949364644900102929465358) (lf 3375445) (lf 963869282075770932)) (node (node (lf 11879653541) (lf 6789095455934860443670) (lf 11879653541) (lf 11879653541)) (lf 14564335777) (lf 94567060422700) (lf 1080963974449463350)) (node (node (lf 12416639127) (lf 8191147090228696973344) (lf 12416639127) (lf 12416639127)) (lf 8523735143) (lf 1144031962157006934) (lf 139646433460300)))) (node (node (node (node (lf 7158066364012550996100) (lf 139646433460302) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1116994424628641944) (lf 7010591501604692099110) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 8892402629997261095088) (lf 136348368339064)) (node (node (lf 11879456911) (lf 828750299010629664) (lf 11879456911) (lf 11879456911)) (lf 466993) (lf 3260681) (lf 100063880069166)) (node (node (lf 4228128783) (lf 7010510423617259749390) (lf 4228128783) (lf 4228128783)) (lf 52232775720983) (lf 3424613) (lf 98964368736308)) (node (node (lf 8707709976289488486540) (lf 7010555464011580047382) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1908841) (lf 819754097153851444) (lf 963872580879171642))) (node (node (node (lf 79791760605869320014184452) (lf 1144046255204073556) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 68723570860077) (lf 8191246178216592326704) (lf 68723570860077) (lf 68723570860077)) (lf 7852564565) (lf 810742499248603180)) (node (node (lf 1237015) (lf 8560226075896518934540) (lf 1237015) (lf 1237015)) (lf 1035945575462789254) (lf 3408175) (lf 117656066375726)) (node (node (lf 10551960982613441822734) (lf 7305766415188206534670) (lf 10551960982613441822734) (lf 10551960982613441822734)) (lf 16711885001) (lf 3391859) (lf 100061195894838)) (node (node (lf 131953275011240) (lf 8560289131788860375062) (lf 131953275011240) (lf 131953275011240)) (lf 909421) (lf 102263507877946) (lf 9372062984415078187066))) (node (node (node (lf 1138699) (lf 1117010363654537302) (lf 1138699) (lf 1138699)) (node (lf 516151) (lf 8191291221909447508030) (lf 516151) (lf 516151)) (lf 8121032761) (lf 94563637772332)) (node (node (lf 12416393367) (lf 7305586271203111387150) (lf 12416393367) (lf 12416393367)) (lf 15638143177) (lf 3473723) (lf 9150404814656219037748)) (node (node (lf 127005875298467) (lf 7969714097152671875092) (lf 127005875298467) (lf 127005875298467)) (lf 6376054863) (lf 3539325) (lf 963870381855916086)) (node (node (lf 103366442524836) (lf 7969849208440028119066) (lf 103366442524836) (lf 103366442524836)) (lf 7584194637) (lf 8926494798) (lf 136347495645260))) (node (node (node (lf 5301985295) (lf 9372026978707803340900) (lf 5301985295) (lf 5301985295)) (lf 139650796044470) (lf 17114587327) (lf 9150620983040286703660)) (node (node (lf 1269901) (lf 6125039686479826386958) (lf 1269901) (lf 1269901)) (lf 62127843434573) (lf 3408215) (lf 1144013269854945332)) (node (node (lf 15637815465) (lf 7674539171474529533974) (lf 15637815465) (lf 15637815465)) (lf 1876069) (lf 1116987274514333740) (lf 1144014369366966326)) (node (node (lf 3825655861) (lf 7969822190140798730272) (lf 3825655861) (lf 3825655861)) (lf 8523735087) (lf 9060712538) (lf 139646433132622))))) (node (node (node (node (node (lf 1335429) (lf 1144031961552699470) (lf 1335429) (lf 1335429)) (node (lf 8120639541) (lf 8191210140623480274976) (lf 8120639541) (lf 8120639541)) (lf 7584161873) (lf 125353386279012)) (node (node (lf 9597698182) (lf 1080990362728530022) (lf 9597698182) (lf 9597698182)) (lf 516157) (lf 1040497) (lf 1144008871808827436)) (node (node (lf 1220749) (lf 7231844330904412749838) (lf 1220749) (lf 1220749)) (lf 131955422724240) (lf 3211609) (lf 98964368638004)) (node (node (lf 3959808043) (lf 6789122477532624715798) (lf 3959808043) (lf 3959808043)) (lf 130307766132933) (lf 9060335662) (lf 102262903504954))) (node (node (node (lf 1220741) (lf 117656066375764) (lf 1220741) (lf 1220741)) (node (lf 94905178124557991190806554) (lf 8191246172719034187814) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 958547) (lf 139646903238780)) (node (node (lf 14027071633) (lf 6936615359831718608908) (lf 14027071633) (lf 14027071633)) (lf 1613893) (lf 3227925) (lf 1144016568389681198)) (node (node (lf 6375563287) (lf 7674638246268285353998) (lf 6375563287) (lf 6375563287)) (lf 12617996332616565440534) (lf 3506535) (lf 1116991671956865076)) (node (node (lf 91277957943850287122169870) (lf 8191183113528157863958) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 132506789404873) (lf 100064618446902) (lf 1080966172667232314))) (node (node (node (lf 1646727) (lf 1080981565830021206) (lf 1646727) (lf 1646727)) (node (lf 103916399665325) (lf 8191201146618365050936) (lf 103916399665325) (lf 103916399665325)) (lf 2040023) (lf 9371765739143089799212)) (node (node (lf 963870386017198214) (lf 6936642382528994508814) (lf 963870386017198214) (lf 963870386017198214)) (lf 7047094345) (lf 3375413) (lf 1117024657037197358)) (node (node (lf 11476967587) (lf 7969885230639977381902) (lf 11476967587) (lf 11476967587)) (lf 12765696389844702937114) (lf 3252619) (lf 1144014369366573110)) (node (node (lf 3959857203) (lf 7305631313796454940698) (lf 3959857203) (lf 3959857203)) (lf 811083) (lf 126452897726540) (lf 8322138188))) (node (node (node (lf 13624254603) (lf 1144039658134208602) (lf 13624254603) (lf 13624254603)) (node (lf 34638576148527) (lf 8560289168072744091736) (lf 34638576148527) (lf 34638576148527)) (lf 136904835801273) (lf 1080958476085788716)) (node (node (lf 14564139161) (lf 6051225688587089690638) (lf 14564139161) (lf 14564139161)) (lf 44535388872717) (lf 3457357) (lf 837768492375031860)) (node (node (lf 3288670247) (lf 8191147083631627206676) (lf 3288670247) (lf 3288670247)) (lf 1827033) (lf 3473791) (lf 1116992771199811638)) (node (node (lf 11437260579666835947558) (lf 6936714450018637217824) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 8389500973) (lf 139646903238740) (lf 126452159529036)))) (node (node (node (node (lf 1597575) (lf 139646433181774) (lf 1597575) (lf 1597575)) (node (lf 136901614297257) (lf 8191327234213792120864) (lf 136901614297257) (lf 136901614297257)) (lf 132507191877809) (lf 126452763689062)) (node (node (lf 3288473613) (lf 9372063014101892137072) (lf 3288473613) (lf 3288473613)) (lf 4094107697) (lf 991345) (lf 963869282075574318)) (node (node (lf 2214813719) (lf 8191075022739054264334) (lf 2214813719) (lf 2214813719)) (lf 6107586579) (lf 3440987) (lf 8486466143189543338036)) (node (node (lf 26941055082509) (lf 7674566193072293806102) (lf 26941055082509) (lf 26941055082509)) (lf 1062977070777794724) (lf 131950321729582) (lf 1080966172667134010))) (node (node (node (lf 188423) (lf 139646433181780) (lf 188423) (lf 188423)) (node (lf 855787295844155546) (lf 7969840213335401267248) (lf 855787295844155546) (lf 855787295844155546)) (lf 679987) (lf 94563637510188)) (node (node (lf 10134659219) (lf 8191029985643268849676) (lf 10134659219) (lf 10134659219)) (lf 1026930679425286276) (lf 3490079) (lf 139646433067054)) (node (node (lf 4228046863) (lf 7010591488410552565774) (lf 4228046863) (lf 4228046863)) (lf 66526426882133) (lf 3441003) (lf 837769591484006454)) (node (node (lf 3288719405) (lf 8191201127926667378710) (lf 3288719405) (lf 3288719405)) (lf 132506789388457) (lf 1080963973643681797) (lf 8855473085556978401338))) (node (node (node (lf 1646725) (lf 8855464093750886432854) (lf 1646725) (lf 1646725)) (node (lf 103916332548268) (lf 8560289150480558047288) (lf 103916332548268) (lf 103916332548268)) (lf 2089143) (lf 9150422824656682041388)) (node (node (lf 3825410069) (lf 8191020979543525720078) (lf 3825410069) (lf 3825410069)) (lf 14564270279) (lf 3408183) (lf 1144050653250650158)) (node (node (lf 55528894341157) (lf 5903633724897170210836) (lf 55528894341157) (lf 55528894341157)) (lf 52232909938767) (lf 3219847) (lf 1116992771199713334)) (node (node (lf 33538930286629) (lf 8191093043734633545754) (lf 33538930286629) (lf 33538930286629)) (lf 1958125) (lf 139646903238732) (lf 136347495596108))) (node (node (node (lf 13624369291) (lf 1117024657037197402) (lf 13624369291) (lf 13624369291)) (lf 4228309039) (lf 1007707) (lf 8486466138791496826924)) (node (node (lf 12550627467) (lf 6936669404126758780942) (lf 12550627467) (lf 12550627467)) (lf 52232238784527) (lf 3539279) (lf 9371783757939645825076)) (node (node (lf 11879653543) (lf 8191210134026410508308) (lf 11879653543) (lf 11879653543)) (lf 1777873) (lf 94567060308012) (lf 9150620988537844842550)) (node (node (lf 105015777091735) (lf 6936768493214165762080) (lf 105015777091735) (lf 105015777091735)) (lf 15906676909) (lf 1117010363385823237) (lf 1144046255204073548)))) (node (node (node (node (lf 1335443) (lf 1144046255204073550) (lf 1335443) (lf 1335443)) (node (lf 833265998702641304) (lf 7231916400593078714404) (lf 833265998702641304) (lf 833265998702641304)) (lf 132506789224625) (lf 131950456045680)) (node (node (lf 5436219409) (lf 828740403405979662) (lf 5436219409) (lf 5436219409)) (lf 499761) (lf 3383707) (lf 1116991671687872558)) (node (node (lf 2214780943) (lf 7674584203072756809742) (lf 2214780943) (lf 2214780943)) (lf 12544308434414017740820) (lf 3318163) (lf 9371909858729212428340)) (node (node (lf 130304007577765) (lf 7010510428015306260502) (lf 130304007577765) (lf 130304007577765)) (lf 13208364209366475784230) (lf 9060712494) (lf 963872580610719802))) (node (node (node (lf 1237127) (lf 1144040757645852756) (lf 1237127) (lf 1237127)) (node (lf 4094124085) (lf 8191237171017337569328) (lf 4094124085) (lf 4094124085)) (lf 8389566565) (lf 6862999537914772619308)) (node (node (lf 10182981044251920580612) (lf 8191147079233580695564) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 56630687948871) (lf 3457325) (lf 139646433132590)) (node (node (lf 10551960982613844508694) (lf 7969840194643703595022) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 14564384969) (lf 3285391) (lf 837769594571014198)) (node (node (lf 132503030833321) (lf 8191246163922941165590) (lf 132503030833321) (lf 132503030833321)) (lf 8855486620552901755048) (lf 100064618840118) (lf 1080966173472718906))) (node (node (node (lf 1384601) (lf 9150666042126304673878) (lf 1384601) (lf 1384601)) (node (lf 516155) (lf 8191246184813662093372) (lf 516155) (lf 516155)) (lf 2039929) (lf 94564040409132)) (node (node (lf 5973155865) (lf 6789077437138304417806) (lf 5973155865) (lf 5973155865)) (lf 15638012101) (lf 3359035) (lf 7896026217641687826484)) (node (node (lf 8412526040113757855876) (lf 6789122476433113088020) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6376087631) (lf 3441021) (lf 1116992771199762486)) (node (node (lf 93091568025198314593337380) (lf 8560081968405024210970) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1958059) (lf 126452897726542) (lf 1117010363385823308))) (node (node (node (lf 774698310208405636) (lf 1144050653250650202) (lf 774698310208405636) (lf 774698310208405636)) (lf 140200551866551) (lf 2089087) (lf 9371909854331165917228)) (node (node (lf 1319067) (lf 7969687072256372719630) (lf 1319067) (lf 1319067)) (lf 100949364644900102929432590) (lf 3391829) (lf 1035926877187440692)) (node (node (lf 12416524453) (lf 6936669408524805292054) (lf 12416524453) (lf 12416524453)) (lf 122060287901856) (lf 1026915279751708679) (lf 9372026953419035902006)) (node (node (lf 105015642742935) (lf 8560081971703559094304) (lf 105015642742935) (lf 105015642742935)) (lf 7449927759) (lf 126452897726554) (lf 117653516222542)))) (node (node (node (node (lf 1089541) (lf 117653784674388) (lf 1089541) (lf 1089541)) (node (lf 1116994424494424216) (lf 7010609516003201613862) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1085498367919390896) (lf 136348502556792)) (node (node (lf 14026940559) (lf 891803993939427366) (lf 14026940559) (lf 14026940559)) (lf 466977) (lf 3293449) (lf 102260219002926)) (node (node (lf 6375612431) (lf 8191102044336818536462) (lf 6375612431) (lf 6375612431)) (lf 48934106488855) (lf 3457381) (lf 1144013269855060020)) (node (node (lf 8707709974640019669132) (lf 7674638250666331865110) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 66527500755045) (lf 1080962875541815348) (lf 8855401027962940342330))) (node (node (node (lf 1106053) (lf 136347764326484) (lf 1106053) (lf 1106053)) (node (lf 4094074925) (lf 8560181059691454447664) (lf 4094074925) (lf 4094074925)) (lf 7852564533) (lf 9371756731943835041836)) (node (node (lf 5838921751) (lf 5534689832924518449166) (lf 5838921751) (lf 5838921751)) (lf 1646665) (lf 3440943) (lf 125351037190190)) (node (node (lf 1319065) (lf 8191210130727875624974) (lf 1319065) (lf 1319065)) (lf 16711884953) (lf 3424627) (lf 963870381587398710)) (node (node (lf 1080961228892078224) (lf 6493974574551758274586) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 893027) (lf 1144016568860000314) (lf 1144016568390221882))) (node (node (node (lf 1006739467) (lf 9372062999808240975958) (lf 1006739467) (lf 1006739467)) (node (lf 8523341879) (lf 7674737355146901635140) (lf 8523341879) (lf 8523341879)) (lf 8120901689) (lf 963864884029276204)) (node (node (lf 14563877015) (lf 7674521152677973508110) (lf 14563877015) (lf 14563877015)) (lf 5302231115) (lf 3506491) (lf 819754096549871668)) (node (node (lf 819747502366670982) (lf 8191075026037589147668) (lf 819747502366670982) (lf 819747502366670982)) (lf 8523604055) (lf 3359103) (lf 8855401025763917086774)) (node (node (lf 103366442524820) (lf 8191210137324945391642) (lf 103366442524820) (lf 103366442524820)) (lf 8389501029) (lf 9060712526) (lf 8322236492))) (node (node (node (lf 79174434898054) (lf 1117018060235931748) (lf 79174434898054) (lf 79174434898054)) (lf 17047216314) (lf 140203706269886) (lf 1080958476891324460)) (node (node (lf 1548443) (lf 6493974567954688507918) (lf 1548443) (lf 1548443)) (lf 12396576851988690042896) (lf 3424599) (lf 963869282075787316)) (node (node (lf 15637881001) (lf 7969687076654419230742) (lf 15637881001) (lf 15637881001)) (lf 57731139018789) (lf 1116987274648551468) (lf 102259816497210)) (node (node (lf 66524279136309) (lf 8191183119025716002848) (lf 66524279136309) (lf 66524279136309)) (lf 7449731119) (lf 139647037456474) (lf 117653784674382))))) (node (node (node (node (node (lf 1597573) (lf 131948912263246) (lf 1597573) (lf 1597573)) (node (lf 101717107974313) (lf 8191237162221244547104) (lf 101717107974313) (lf 101717107974313)) (lf 7584161841) (lf 1144039658604183652)) (node (node (lf 1140973581) (lf 1117019159747559526) (lf 1140973581) (lf 1140973581)) (lf 516153) (lf 8389599345) (lf 819754091852234798)) (node (node (lf 1548437) (lf 7305631307199385174030) (lf 1548437) (lf 1548437)) (lf 5839167571) (lf 3277145) (lf 98962086985780)) (node (node (lf 12550774955) (lf 6936696430122569564182) (lf 12550774955) (lf 12550774955)) (lf 130307766132901) (lf 117656804573230) (lf 1144016568389828666))) (node (node (node (lf 1351813) (lf 131948912263252) (lf 1351813) (lf 1351813)) (node (lf 105016045559979) (lf 6936804530807277813808) (lf 105016045559979) (lf 105016045559979)) (lf 958515) (lf 139646433460231)) (node (node (lf 14027202705) (lf 7231763265011608305676) (lf 14027202705) (lf 14027202705)) (lf 55531042086981) (lf 3277077) (lf 5637767214)) (node (node (lf 4228079631) (lf 8191147080333092323342) (lf 4228079631) (lf 4228079631)) (lf 119311441649815) (lf 3539303) (lf 9372062981116543303732)) (node (node (lf 91277957943850287122137102) (lf 7010609507207108591638) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 132506789404841) (lf 963870384875814966) (lf 1116994970223067194))) (node (node (node (lf 1187973) (lf 1117010363385856086) (lf 1187973) (lf 1187973)) (node (lf 12685107381) (lf 8191210153817619808312) (lf 12685107381) (lf 12685107381)) (lf 2039991) (lf 837764094328520748)) (node (node (lf 963870385950048390) (lf 7010429358823966933006) (lf 963870385950048390) (lf 963870385950048390)) (lf 7047159881) (lf 3424565) (lf 131949717749806)) (node (node (lf 11476983971) (lf 8560226076996030562318) (lf 11476983971) (lf 11476983971)) (lf 12765696388194831515674) (lf 3375481) (lf 963870381587415094)) (node (node (lf 3959873587) (lf 7674566195271317061658) (lf 3959873587) (lf 3959873587)) (lf 811051) (lf 131950321729612) (lf 139646433083468))) (node (node (node (lf 10403045515) (lf 1080990361923141722) (lf 10403045515) (lf 10403045515)) (lf 4228341815) (lf 136904768684216) (lf 1116987273641623596)) (node (node (lf 1269787) (lf 6125012664882062114830) (lf 1269787) (lf 1269787)) (lf 12249124497688531386436) (lf 3440975) (lf 7896044232040197341236)) (node (node (lf 7046766631) (lf 7969822183543728963604) (lf 7046766631) (lf 7046766631)) (lf 1827025) (lf 3506559) (lf 100063880364086)) (node (node (lf 11437260579666835947542) (lf 8191093047033168429088) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315497005) (lf 139647037456468) (lf 1144040757645852748)))) (node (node (node (node (lf 1204363) (lf 126452159529038) (lf 1204363) (lf 1204363)) (node (lf 136901614297241) (lf 7010510435711887654948) (lf 136901614297241) (lf 136901614297241)) (lf 132507057856721) (lf 126452897906790)) (node (node (lf 5435957261) (lf 1144046255204171888) (lf 5435957261) (lf 5435957261)) (lf 4094107681) (lf 3416479) (lf 98962086723630)) (node (node (lf 2214813711) (lf 8560009904213916385294) (lf 2214813711) (lf 2214813711)) (lf 48933972254741) (lf 3473755) (lf 8855401024664405458996)) (node (node (lf 90673421238059478307651620) (lf 7969714098252183502870) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129757741613220) (lf 136348368306222) (lf 1116994970222968890))) (node (node (node (lf 319495) (lf 1144039658134208596) (lf 319495) (lf 319495)) (node (lf 103366643761306) (lf 8191201142220318539824) (lf 103366643761306) (lf 103366643761306)) (lf 13651140117477859147826) (lf 94564040163372)) (node (node (lf 10403111059) (lf 6493974566855176880140) (lf 10403111059) (lf 10403111059)) (lf 125357748953220) (lf 3522847) (lf 8322138158)) (node (node (lf 6375530511) (lf 7674674275065304383502) (lf 6375530511) (lf 6375530511)) (lf 48934106603545) (lf 3457387) (lf 837769591886659638)) (node (node (lf 3288719377) (lf 7969849206241004863510) (lf 3288719377) (lf 3288719377)) (lf 136904835899593) (lf 1080963973643681799) (lf 9150620990736868098106))) (node (node (node (lf 1253521) (lf 8855473100950141190230) (lf 1253521) (lf 1253521)) (node (lf 1564735) (lf 8191210156016643063868) (lf 1564735) (lf 1564735)) (lf 1892567) (lf 837764097012875308)) (node (node (lf 5972893717) (lf 5682272792713718054926) (lf 5972893717) (lf 5972893717)) (lf 15638012103) (lf 3424567) (lf 139646433460270)) (node (node (lf 125906229502117) (lf 8191029990041315360788) (lf 125906229502117) (lf 125906229502117)) (lf 69825364451415) (lf 3375485) (lf 100063880265782)) (node (node (lf 33538930286613) (lf 6936768489915630878746) (lf 33538930286613) (lf 33538930286613)) (lf 1941707) (lf 139647037456460) (lf 8322187340))) (node (node (node (lf 9887797105876965343236) (lf 131949717749850) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 69823216672815) (lf 1007675) (lf 8855401020266358947884)) (node (node (lf 102264984453258) (lf 7010456380421731205134) (lf 102264984453258) (lf 102264984453258)) (lf 52232104501263) (lf 3211601) (lf 98961281613876)) (node (node (lf 12416524455) (lf 5903651740395191353366) (lf 12416524455) (lf 12416524455)) (lf 1777825) (lf 94567060324396) (lf 1035927978175676470)) (node (node (lf 12819308727) (lf 7010555469509138186272) (lf 12819308727) (lf 12819308727)) (lf 1957999) (lf 117656670666838) (lf 136347764326476)))) (node (node (node (node (lf 1597587) (lf 136347764326478) (lf 1597587) (lf 1597587)) (node (lf 1116994424628740264) (lf 8191201135623248773156) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1085498367919587536) (lf 1144046255673950320)) (node (node (lf 9731956877) (lf 999881587292880918) (lf 9731956877) (lf 9731956877)) (lf 499745) (lf 3178761) (lf 100061598367790)) (node (node (lf 4228128791) (lf 8191093037137563779086) (lf 4228128791) (lf 4228128791)) (lf 1761367) (lf 3514795) (lf 1035926877187555380)) (node (node (lf 6936768500368374268044) (lf 7969741119849947774998) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 128108608413863) (lf 139646903238702) (lf 1080966172667183162))) (node (node (node (lf 1368199) (lf 1117024657037197396) (lf 1368199) (lf 1368199)) (node (lf 4094124077) (lf 8560172052492199690288) (lf 4094124077) (lf 4094124077)) (lf 8389566549) (lf 7896017206044386557996)) (node (node (lf 12147957909) (lf 8560081960708442816524) (lf 12147957909) (lf 12147957909)) (lf 1035937878814244998) (lf 3522861) (lf 1080981565829988398)) (node (node (lf 10551960982613844508686) (lf 8191201123528620867598) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 16711885015) (lf 3482023) (lf 9371783759039157452854)) (node (node (lf 132503030833297) (lf 8191291199919214952470) (lf 132503030833297) (lf 132503030833297)) (lf 9150634525732254580904) (lf 1144014369836744758) (lf 9372026955618059157562))) (node (node (node (lf 1646761) (lf 1080981566635507798) (lf 1646761) (lf 1646761)) (node (lf 8523341883) (lf 8191327249606954909756) (lf 8523341883) (lf 8523341883)) (lf 8121131065) (lf 1080958476085723180)) (node (node (lf 10268893333) (lf 6936651389728249266190) (lf 10268893333) (lf 10268893333)) (lf 14564335817) (lf 3391803) (lf 819754094268170292)) (node (node (lf 56628540203047) (lf 6936696429023057936404) (lf 56628540203047) (lf 56628540203047)) (lf 8523604059) (lf 3473789) (lf 100063880314934)) (node (node (lf 93091568025198314593337364) (lf 8191183115727181119514) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 130857723052202) (lf 131950321729614) (lf 117656066375756))) (node (node (node (lf 1171471) (lf 139646433460314) (lf 1171471) (lf 1171471)) (lf 12819316918) (lf 14093884496544365527102) (lf 1116987273641672748)) (node (node (lf 10403094669) (lf 8191048001141289992206) (lf 10403094669) (lf 10403094669)) (lf 100949364644899552838074382) (lf 3424597) (lf 1080962874132234292)) (node (node (lf 15637749925) (lf 7010456384819777716246) (lf 15637749925) (lf 15637749925)) (lf 827491) (lf 1035922481355735084) (lf 1116992771468492854)) (node (node (lf 855785096552431766) (lf 6936804522011184791584) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449927727) (lf 131950321729626) (lf 131948912214094)))) (node (node (node (node (lf 106501) (lf 1035945568885194836) (lf 106501) (lf 106501)) (node (lf 94905178124558541550665770) (lf 7231979452087373643814) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1085498367650955440) (lf 1144050653720461432)) (node (node (lf 11879456909) (lf 846777891659677752) (lf 11879456909) (lf 11879456909)) (lf 401441) (lf 3195149) (lf 1080966172666970158)) (node (node (lf 6375858209) (lf 7010555459613533536270) (lf 6375858209) (lf 6375858209)) (lf 52232641372183) (lf 3408231) (lf 9150620987438333214772)) (node (node (lf 8707709976289488437388) (lf 8191147084731138834454) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 108807751488355205353373736) (lf 1116991672560844852) (lf 9150548933142830039098))) (node (node (node (lf 1187975) (lf 1144050653250650196) (lf 1187975) (lf 1187975)) (node (lf 8389107765) (lf 8191291214212866113584) (lf 8389107765) (lf 8389107765)) (lf 7852433461) (lf 819749696221659180)) (node (node (lf 84023517546404981246148614) (lf 5682263785514463297550) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 5436416071) (lf 3457327) (lf 131948912263214)) (node (node (lf 1319057) (lf 7305793436785970806798) (lf 1319057) (lf 1319057)) (lf 1117012018962432152) (lf 3473779) (lf 1035927976699068470)) (node (node (lf 131953275011216) (lf 6789122479731647971354) (lf 131953275011216) (lf 131953275011216)) (lf 893003) (lf 9060335692) (lf 5637783628))) (node (node (node (lf 1812045835) (lf 1144031961553010774) (lf 1812045835) (lf 1812045835)) (node (lf 516143) (lf 8191246189211708604484) (lf 516143) (lf 516143)) (lf 66527500640313) (lf 1080958476085739564)) (node (node (lf 12416393365) (lf 7969669057857863204878) (lf 12416393365) (lf 12416393365)) (lf 6107537483) (lf 3522875) (lf 9371765743541136310324)) (node (node (lf 1035920284480454790) (lf 6493992585651732906004) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8523604047) (lf 3383707) (lf 9150548930943806783542)) (node (node (lf 101167217803412) (lf 8560226083593100328986) (lf 101167217803412) (lf 101167217803412)) (lf 7315693645) (lf 139647037456462) (lf 139646433181772))) (node (node (node (lf 79174434898054) (lf 9372063007504822370404) (lf 79174434898054) (lf 79174434898054)) (lf 17047216310) (lf 1040509) (lf 9372026947921477763116)) (node (node (lf 1319061) (lf 6789122473134578204686) (lf 1319061) (lf 1319061)) (lf 12396716465226405969936) (lf 3473751) (lf 1035926877187457076)) (node (node (lf 1400875) (lf 8191048005539336503318) (lf 1400875) (lf 1400875)) (lf 107598678076773038304280644) (lf 94566926483500) (lf 102260219150394)) (node (node (lf 3825655849) (lf 7010609512704666730528) (lf 3825655849) (lf 3825655849)) (lf 16175194343) (lf 1080989262411497479) (lf 1080981565829988430))))))
set_option maxRecDepth 524288 in
private def p15417 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17be36381ad0cf9148629089f7053627b2290c29d053e289a28cc017001e0b8a274c3fb06be01ec53f8a9703510f861f0814d031d135e4f4829d14351356236846b10ed083e14d829f13f90836107820c89930cec2f9420d841a016225fc9e712ba07444fe44b5927a296c1758a5887270de41fb815707251266264815d8a6e12d200ec2e114d5001600e8499000900f6012802703c1001623f84bf088e110c0148ad7088200f4025800502ba009c01485b70b2e181c30882790b7a09641bb83f702ae287c5078239030a0df45518ad3072512fe2208025004e13ac2d14499803a11fc01e804b000a111c0ae84430092072c10a8499088216dc13c85970c22096425f44b7830a29ba24cc01d00522b5c2b484410c0e0f7421c84690b2e160411f8181035a05340c784b709c2156c23943a386160d3c1a143958a6e13a20a5c14d02950e06237818504ca087a00ec01d00522b5c30183950736164c1bb83a30c1a2ba424c85a1029615fc21e85690b7611bc0c281c5046a087c26a855f0a322b841c044bf82ae07ec50d401d80522b5c3018377072a0e6c1d1860d0b262ba400e84998b260fdc03885b302ae0e4c28f85210aa6152426b84bd093100760148ad70c0616840a6857f003a008c0138569097e040c0cf44bf8b262ba42dd846f030a168411a81c5043e136c29b84bf072a0e8c30683f703562b640d245698046009c56e451b804a009c275c24703c112ce0c182371545052e21e837707c206b40c0823d0702063c28d8549096500760148ad70c06164c00e8ad90296244a24cc49915ca15fc25cc1ad09d512662c980470046009c02581ab0372068c0bf8185033a09142dd42b187aa1072105ca9909b5007624c801c829717bc2f0401d95b60072040ca7b085d007600e85e080e30094013820a803b164c574839507460e6c0148ad70c0610ec571801d0b26011c0118001007a009c014841d07aa0664040857f035a248200ec5930c1a0ddc0128027035600742d08071041616ca038c3f702ae2ab40d3401d808e012c0dc818b035618342c983f7007a0004014814b097224143068569008e0094011801d000200f40038029009a176c15b8081127e232445382b10196022c03844b988760ddc1ef837f0a32157c25c8adf03492b8e2c98ae9072a0e8c30683f7073600a456b8603082a2b8c5734ae984c2148a573c37715ca15fc1f081ad03020dfc0d285190abe12e2572c0250046009c0cc819f02fe061c11985bb08de2a8c10f85b3038a1684105c20b03bd2b8e1bb84d50abe14641bf8ae187be172a24cc5e100522b5c2f7860280e300ec24c80709227011c000803d004e00a403e891295bf008c013817f030a067412485ba95bb061c124819c920b02044824adb8b262b6603d85da8bdf0a9c2e54395872a148e2208624872b0e542ed44eb8302068a1cac39506b211142f7439587f211ac0148ad70c060ddc27583ff0c1a164c13084770aca14dc291844715b216cc0ab839489d70fe4235841705f2172c16e8ad905e213ac28b8567088e11dc12e85b295b3110c222860d056a17ba56bc3a90711147629b851c95ab146c2a4855495a30cdc1ba454b864e0dd2254c54b095117ce19e80588a9b2b0c287453b81c62b42282c5530a7610ba251c47f0be5127e282854d0945126624f8498899f1524267453d8a9214f42174ad39586136a277c4ef093f153424f44df95a60d3c26f4ad390920d644054ad181460162039c07303351826303860900b12b3e181805889bf0d4c40142238446137c1a44acd88da071c0748a750686137e26f84e10a252b2e286832509fb152427e4ac98a2e13aa563c4e109bd2b162688ac38a6e148a560ca790a9d2a8e237825115452a0e237825501d22afc11083c915052afe12a8a68954f0de45534abd813601fa0f5c0bd03d50e4615a8390957705e410e449b893600ea55cc30b064514be29783ca956f02f403d81388aa310dc384448f891e1542558cab109f914262af8508956b100423e4ab3815e031a0dfc17b037106ee0df80510375265605e826d02ae2652558c5490ac5299e1bc83948a570f2c0d1852b0aa612ea288c51114ce29fa248c4910a212abe2a9850a94ef29dc28544e59556158a261c53709c9124e24984c2851b0a340f24aad872612f4555c5490a412aa60c281a2843308641e54aa7856a0e52552c3cb0a1e14dc2974aa3838e087a550c185038e089254fc0dd01812a7618383209487102c2028a4293a3021404180670132026c4f7899b021a274254dc5090abe153a54cc537097d2a5e25f85370ac92a560428083001e013c0614a93815a02e2548c03702b9126e29a849a951f0b2c1824a8d87320f5a545c14302a52a260c383d69417101c2058a0a950f03c407981e082db00dc0b68160892b11a421283450442142421384950a9e11ca212c46909aa137424a84910a9e14441a18345084a0efc2394a8584d201ec09b4a83885a0d1a540c187033a03ec1174a7f88d609c423b4a7d94fa11cc2a7849509aa14e410f83c7085d29f61de83c1085e087c53dc53d0a92136253cc55f09a929de247856094db0ddc21e83e114d929d6074822494e702f409a4a718aa6135a537c1c5043d29b60a683828433154c29542178432015410b4a6b88da0c241a04a6988da03a4111455d8abe1572533c4910acd) (q (ReplayFast.packedGroup 6 0xb3c15d4aed80ae0702375c0ab01690186030809700fd07560e181fb03a918ee37582370c75193e11e82350c9d2afe55f8aec8c930c2c183882a8a2b0904324439f83da031201dc03b0a2a0e7a576c2390c992afe12082370f7118d60c281a485730b2415c44e98326054a1a2c241047208fc31a417f82ae13a206cc0d90189026604c8082826f05fc437817f026e11fc438427384e60d1255bc121120504de0bf836906c221bc4228807089a209c03c8307017a112443382b5064a13fc27d85030a022a6424784af09a604da1a0c25b06811eb60e18aac8d2710dc5664497886e125a253c3df0d25128625084a68e03013c0e04341817a2baa0bfc17f156e05fc1a0888f04c612442b386c7068b0fec23b434182fe0d8442b881306160b841a0850d09fa1c0405e8325056a1124442417f82fe0d142898491158e15643d6847f0f6e2afc213822181d2088255fc23913da2afa3d6c17f068a143427e83610e022b4c3ce878d061602f419282b508921eb20bfcaed02fe11fc244844711192bbe05780c295db11340bfc47f02fd2bae0fd81c303cd2ba612f8181135d2b4e12d80e915a52b9e0c3824904512b960c28abe844308e412a822095b30f541184ad384722b62564c1c30a792ade5698812950309a40c2852e93db0f042394345868a03a43cb801d0f191f860a681d48e03113403c46f786120d0a0bfc17f10761fb421b83e30a6e143c248851d0ab211cc119823f04821c8c33f832f01f207840a4814f10f61a4e15383828caf053c0f045f384fe2b820bfc07906d20d8455087c30682143c286851309222a6426784af0ab204de0bf825b026d05fe2ac8469038608fc21c8473077a14e209bc5f3026e0a5c14e865708e504de09b80e702fe1c3c3808ab70d2505fe123822f065e05fc0dd86f708e627b414d86568def090414a8ac88be70f8c37b82470be5195e213843703ce02f441045f387b20f8c1ee83e50cae1f840a78a80826f04dc09a80bd0be601ec3ff4ae3848e08a2570c24704552b7e17083fd05ed0d161a1834506120b843fb4add82ae07aa217c4d3085d2b6e03d82dd03520f2e24983ca95b3071c1104ad7878a0d02558c43907ca2ac2569c01d10712b361f18472959318c44d7865e958b0f8c2544531817a0ad419240c181ae0302288c0e90a620d0c1e18510957b053c1c54ab982ae068a559cac503c92ac61218472955b0de429e453b87fa14ea3e1c2e105be1f0a551c18304762a8a4d7c07b07fa0692252c10d022226ba037c4a500dd2a861858309104126e605e8ab8884b0b8403d83fd05e5088621282208eeb0374062476b8616061429844cb899610ba0b7c16f02c11d8e071821a865f0924197475d937204544a4474b81b20302190c307064118ce03480848b5f061c11440798ee601e422486328b5b10fc29e415995620c8a059c51d016502a607d80a880f31d8c3b585ad0b5e1d2c1aa81590eba01e43b941598e9605643b8844b0ee905663b584450eba0d540ac4321865a0c823a9c4910a71154e15385528963036c060432f830e08ba162c247045d059e0bc821482b31dcc2d685af00f301e43a9414185c20c2c28f8525155e2b24280834905ee04841924079856a0fd4170830b08da0de421b8a6b0a1e14341ca8ac309fa14f417b82f10722299c190807b00f20b140b38141065e00ec2588158953f0c2c1968a6b152f0c8454ac4fd0a192a4e254834480cf019c042454987be1522526c45d08b2293222dc45b1495154e2a985369517158453ecaaf0a6d1dd6241877489532a6c239449787ca11ca05fc0bf0952125a53dc06713cd29d6033807e94df02740414a1f85c2287c5354a65872a143a22dc45b14c9296e1858a5985be0d0250fc50f072a0bca50dc17302a9157e17083408aa70c4427b850c8a930a9c059454587ba11ca2a1c1850449150627384fd064114fe04d80828a77060429442b985420ae229bc2df14d5088e23782228a6b11a453e407d806601f2298c267159913a613684e88a5f11bc53a44b788de12da235c1790a750e8e23583a28a2f00d454a437f84ca2a82059c37706fd01be01080b2803f007c03740bf805a02fa0acc02f02b102d601080b489eb154c27a44e18abe14c2250c535094112962a284a489a7138426944cb89c2132a257c4e1095d140628b850089f3145c27c44ad8a2e12b2294c5370a5d131e2a484c689ef152427b45158a2a14a2258c515096110be2a1842e8a73150421745338a7e10ba298c539085d0f2e29983ca8a5b14c41e5449d8a5a0f2a01dc49d0075125e24b803a8a1715842a9850b0691087e237821e844b11bc112422188de0882239c46908e511de2358476868b11b41a2434988da0d221a0c46d06810d0e2368342868f11b41a3438386ee0e0a507c035153d279e0198abc924305ac5484913804a2a4a482c035156523260b58a8a82bf00dc0af4163806e058a15cc03905710ade01c82b6857700e415d4161806e05820a9c02702a502160198084818700d406140c7806a031a062c0350189020e019808280ff00cc03f4075804601d205cc0250171030601a80c082a3009c0a84155804e0552155c02905550ab601482ac855f00a415744d588d21352453c3e915ad18ce23f87748c0f082c0d445f3817a1ada03ec07d00d217be03583d6836717bc0d881b30c65) (ReplayFast.packedGroup 6 0xa961458297149e0a7452382a5021a07cc4d843a194f624f21c0c28b053a291c06d89b1052e293c08682a581fa27720ebc0bd134502ce2448455113e078c10b8a6b0e522e1443b846d0f7a092434282331706070c219820301fa040c3f982df01660f9c3a9888107d2075c1bc889b11120e8457c88a106ce0db408984591495075e16f846d038610cc10184e11592132c26284e309e6151c286814903ae14dc1a58381054a11821c0c32b061e0e025c1c30910ed227e244872914d61ef422a81e3042e2d8453587bd10ee1fcc18484d50866080c0f18685047a227c564850d1682039c1154b7586160d342af4a6b8912120c11288408a530b7c29444a78876129a2a4c43b0a910f160e38b7505590896244822514d6112c424820304ce10cc1e28379089221a256bc48d10ad29ae241822510ed0f160e3846f060e02f45c143bf82ae1b3a059c433016508961848433044902ce1bb83c5054e0f7c05943bd86122b5c23983bd077e14f42868a6a970f0c241124b85891a223a5c1c42f03cd08ee1f2823a97030c24183884a871b0e841c6438185ce0be41ba422584ce0892156c1c70701087e0c2821e85430a841564a8b951611da5b5cb7f06a62daa299c0bd109102ce299845901652dfe1fc835308ed0f5e1fc835908ed0f4e1fd8b7e879f0f3c1e98418832b06440ca83d696ff0fe43574b7d86560dd21e2c377054e0f125bdc07b15bd2de64dc8a7d86a229f427d4b77830e06e24dcc32d068f0d444dc4225838e11b40748b71068e0892560c3eb08312a8e560821e847708ec5518ac1958211ca581c26d06f22c0a5bac15709b2133c0f24a9f85c22a7a56bc5550a9e14f42848ad6964f2c9c27f417f830205fa581c15714990896581822496e705c40b04b7184ce071c0748b5296df0d5c545827292670474499455b81d229a426e8ac70922156c5b74b5585c22d525b7c473077e2cd25b6c3e90711066e1f5819a953f0ad454f42a587360a94188450389a6140a55cc2550a690f1e53883c70431266e0c081ad157114b654c852c923f27bc4cd8115123d2ba60d68ae88a570de41fb81570a552dae53b855e95db014c5764b49969226ba5b4ca2f168d2d9e17080e904aa0d5411142af85a20aba5b2c0e916812c760c38b1c96c702dc10481dc9637060c11b82551635154e184855296af0ff45ab4b6184fe2b9a5afc0db15752d7632c81ad0d592d660e3843716b12d6e21b8469060e2ab21e3c3c70856087a5acc3070a692d5e16e852896ab0ff42944a8394f2142411c8a828a770de429d42a5854a0e32594c05702bd14e61aa801c8a5b097c4d742fd89de0bf20a1c14302bd13e61bc82e1069a0ad4594852c810311bc0e3808109650f1618884f90a710c560588314868f13641a383c50a792d4e237850d0a2614f456383c70449050615a814107212d460138023032d2c6e18480e905be2c6c5344899802e03ba3a9c46d11321d4a5a7c055009e06e25a6c09f00e92d2e196885e96932abc25d4b4782f206e258fc98f025e242a4c2c901130e04bc50042a385460b8a199c3330232045449b48d591aa27f44c2812f11fd235658f89a5023a23524aec9bf13fa04944c2494d929a257409788c08b5f09142d74b4586aa14da517c051009e086a36ec6dd0e4a07ec3bb46dd84061b724e7ca2f0226273a5a1c37902ae2c521c1c43b054e0e0c5a0c30905be0d1a1c1caf707052cfe0bc821a967b0a8c155422b84fe08aa59dc2a105552cde59b872703f61de205cc0e101712ce606e80c2966f081410186de966b0c241a34b33865a1c52598c33f01ba03940fb4b2f84b6097c34d4b2d87ea0ad40a08a668dbb081436e4b2b8436077a594c50106492c9e5618a66964b0fac20e4b239532134256dc48908fe20fa1cfc067010a01a411740d7873e031406b81dc87970ff40d6818105c20f2c4d743e1847a06b40c083e095270b7c5494acf86022b3a526c3fd15b505061aa814093a300cc4e8451186ae14422a9c43b0aa5116e526845a826f0d2c09b42d385a60cfa375c0d70dd52c8616982aa87230fd41c84af987d22be21cfc0db073d0dfe237837e9243050c49048c9804e232258fc115023224c258ec27504512c6e26e8491068d02d606780b4884b0d542124b1994ee11da58bc17302a12c5628284cd03c9203619781b8900b0b2c15d44e980ae014c0c984e9002201d2283c09d14e9126e053817b082a06f2199c9ad023a235a03ec09b00f906960d2880506aa212a0d2c35b06a22032043c3f10349017624d85070665007e02e8087003d067e007807e832f065c1e8819e9627039410d4b1181ca119416d833e961f0a8416482aa961b023c172801e80bf017c00f4b0b82fa0162584c3a907d21062375c0ad018512de24487188017122443640038006002c02c449f8002002402c406581961baa031c06300ca0f5a198c0dd15dd08d611a8253096d02d605a849f06612c1e0578a0e8ea71d4c1a34b0581ca0872581c3c9068d2c0606e8327059a0cfa489c0d712252bfe0c48228958b104c20683d688432b1452d441f829a132a1e6c421079a107a1c8c37907212bf606d80c495f705cc0dc4af987420ffc20b44cb83aa070c2654af78a3a143a0aac17702a90b5616a82ae89c3070c2704abd87da2af257ac3e9076d2bce018802d13691c0602a870095e3))) (q (ReplayFast.packedGroup 6 0x6b4309857f07d60014014404780e21134312403d8b2600040d58811007a08cc12285bb04a6176c53485f88053186c04d85e08003057c00085c70002122c2e5400182be00042eb848b0bb50006000815f0b1a122c2c9400785de28e2000c047009a057c182800100fe062c0128027000e01ec48a88cb03a224bc1da844d0092012c10a400785f6057c1fe83b500f61124003860b06960d842f585f7056a2992003c047009a057c18283b5000201fc01180070052112415b838f05ca22ac17488a8876b01c4312815f0916185a1c6c11b025a260a0c5c15f0b3a122c2d0415f80e2057c2d1818b0882167a0c5c15f091216820afc071076a149c1da804b009208741c68489081e18040c5844d02bd103e01380290591062e244858f047e10e40c5857b07d615142a78a79046a15a42dc438d804e00a41c682c90c050e361da861b040a0e342c9804b0092087420785bb08de08d40c284db0b96176c1ef8b56881f164c0c5857f07d615a20c5c027031606b40a6881114210ed6038852300e211042f285cd00e2012c0248047009a00a4453860905fa16041f58004834706140d14399887a1f821cbc157154d0e3e250894112860ba449f42cf85f6138a038c47f0b261214309851f000a0fac2bf81ad1022172c167826108ea009c01485e1054e2854518814d0b42146c0388278871b0ddc1bc86030c1a0fa4013802907190e1e21b83e3095214da17ec2a705f90e161848b6a86fb071c55142fd95622b5453642cf8052180c4538612859712140d340bf805a02fa164c3e9071d0a861f18a92837b04a409089908333243409288d0831b278c0e989f682bf057c2cf81fb0b61057e10182050b35056e4e18ab71311051e0688966813b0ad454e409b8b6608942dd40979506156c2a789ec80d701c4293401f803e0bac17e406980d22bcc04b83e900d6026c4db802f1332057c034809707d223244c98147115a0b942b585c3031a0df44cf84111375026e017899902be01a404b83e91192264c0a388ad15e60b2c209840f0542267c4dd89b3031a0df42ba4097805623845798097136e02745474097828e22b4579809b1376222c2e480970331026e0ad815f028e22b4034802b11c200bc4cc8171070a0e1c4d9899305ca15ac0c6899f013606f20ccc147115a2bcc2e482e5167626ca0adc15f028e22b4017899915e623240ad89931376222c2ff85c906fa025c15089b282bf051c4568069005e266457983eb07da056c4dd815f0596025c4db888b0b91057e03483ed07d600ac4708af3054226cc0af89b7013a0c120afcaf3005e266403483eb07da056c4dd8147115a222c17285c882b705c416783970769051e015806111c1025e16582c9136e0b944d9406b93660b24150406980562384034809d136e025c456809b133e0144017899915e601ac54881611242051c1cc8397132606644dd841b031a222c2bc406b80562384034805100a600bc4cc8af300d600ac31988e080d7056c0af8a8d00d60212034c02b11c200bc4cc806915e5222e4458409133d01a603f8013002201a40358a8d16520ada445c4030056238404d8af3080a2a3c4db488384c60954352472588920aea250c4a114c20bac52f44a185de0bb452e406588fe120c392405f81160194250805e8f1f13843cf82b50f1d21b6244877890ab2c9c42047e98fd21fb21eec43b07b91b163628840906f08fc11c86ec8a9312243f843dd87ba1522310c62909121882408c04b008e06e220cc2d908311fa624587f28ee305cc0a944f9861613e2362c48b1075187e1e883d5083115362968b85112114b624580c08a4f149c312415b8032056c15b45278912187a28fc48308fe186a269c3b107660162060c489034d02b605680c0851b0ff40e3825102ae2a9c28f852714e2124c26982ad051a2aa2260c1eb164606a21e1c54d154d0d2606d8aee834f222c23f86c506922154446844d0ee202f44368351078614b40d343c3911a11343b881570892220a0d3c25f089a1dc40d381a10786143428984cf095e07a414c8138878720dc43685370fd1069e25e84c1099e12b40f4829d027106860d383c3034114b603d88108693112c446429384aa0d5425582e1030a03a45b38349052614b428741a387ee068a532c2e116ea299417b4b55821e24f25a9c35d08ed16b618485ac94d306144d7820b14d1068e13282ad02ae082c0d14b4982ee054a3b1c1e103ba05d43b1452b830206b42954aa787ea2a9a135c26b06be11da595c04b004e00940248b2a950b2a143b04b458ee608943da4a85844a1e82519c46f14650f2e12f83ca95031e245ba879494670d5407482e11466136c2878543950210b41a444ab81d20b8454284ab155e29c41a4842d0a85151e03d853906aa151a593c7bd044a1dea58cc35510ed2c2e506809912912bde0ab86c09593039c2f948a186aa2282519c18516a92286254801c913f2d4c1a4489b964e0c92271c4e316891ece1a88a5a8f63090434145498a922b5423947af88fe21fa3a9cb490a71151e287839515bd138e532842487470d3c58c83a289c31ec423f87b3091211043d744cb87520f32262c53715ee129a039c3eb00e5118616c8b0a88ab06ac20e43a1838610fc2824381872a0bda152c38105160a74523829f146605e4152821b086626c4086811507422772219c4450189) (q (ReplayFast.packedGroup 6 0x47c4bb4125824a04ac4c4408b83960634254819300222c5a044c08b0112228a285c111021a26c227fc10f021a235a252c4a50a61139626088cc89a7022c04488aa87bf24f44d88115140907160e283de89a3272c091899081430ecc108846680c7028403144ab85c2142c5bf412d921a04b44c844978ed229ac3d5446b88022c9216dc0e515750b5e16d82d70799118642a889083ab0a94502414d829a0752208c1b5036e0162107c20f14560a744f9437b86f600ea04bc43704aa025a207c2510ed1087e129821e838b071c0e286d687af01ec1eb44098252240a199c333120e262c09089c486670ccc478811512f10cce087810d11b506660de8199081e04642354265866626120d8c46d04c905be0b781b0828f032c0a341bd81ce06f2203c35516f510160518afa83170d540c543b984b214aa1c6c91f071a234c08b88fc857b097c44141c18112022c45241b19242076a00fc403088215a420183650892007c0d882bd08820ee4198806106da146c20884d308c2102426841b18806007c1b68365036214fc04f80fb057a125c0bd81c083630af400f836d00c203ec0d842bd8202007a046c4e5080d007e00f84410b19007e1b6801f0882149a00fc36f011a11042248403059a101406e833105a60ee419f84ab057a007c26944058892110420183b906ca0dbc20244c9889a09da23ecad908f9102e28f84fe880f14a429044058a3610142a88581080e1322202c4050816290c4d0812f12511346089810f1295125e0cc84d1080a125a105c20b0c69148e2b585228b1b100c2b4457b90b602f43bb41eb84da07aa135c43704d515ae2b58961039a257a268c57b0b1a043c268458d91e6043446e401f880a102c51b8a3d003e24a22bfc48b091a1fba294c297052227aa293c04f010512ae29384070955007e172801e89a7146c208810f0b011186208810f0a5106c623084d2810f06c404344d38af615fc2694461881611822c0c925080e251a2bfc57f021e043420588dc88c311842bfc57f021e0434469457f91fa04844c1457b931a242409089c68af30a2c14e8a288a37282c28d4007800e24922bac2390dc915ae29181d3039e284202bc0570ad5013e029804f067d0ee616d83b90ad7015419f456995da1c0419f4551947e2494097899c893f113451742cd859a0aea077c37706f221e2001c003093e03ba291ca13144e07444b1418d831a254c4aa81cd12ad0bc627087a10f220bc43d4409580221542046c08d0122148a046c523012a0234458455b85c6004c44c4497892e043408989ba892f260408c89e082b7125c0ad4551802a03ba2a6c123138111ae08e88ce82b7056c23588e3025a25ba2a2c10d022e04644ee4541934a044c4b9418d831a073c0e889e4828f033c0a3453192fa045c4ed449788d6125c08d8117119d14be246848b0c3914a649284051251149e45b84051165148e291808b012622ca291c8af011e27c228fc51f022a0464493451f91a604744cf451b93e210144fa44ff91fa260c09789f289f3122c242862889d704f409f805889cb0a5429044d391e6134608a897a80eb003c03a44c9823a04544dd44c1823a04544a744ab881622ea254c1931699128648089c10242261a24bc97713860454477446b88d6049c088812311a111ae0ad810f021a23620dec199037a043408988e0833311ac0de819888d7238c4b7812f139507ae0ab835b056a07aa1e4c30b152e2dd201ec0e3014a00f21c0c6f71536125a0f5c07b07fa07ac26084d107920e0202ec2c702d2117c02e40d3828a0542067c0cf01a603544aa4415814e105416c8304837b043c0de446191d226f408a8970887b0c1c298443393ae25440e889cc883729444b5830f14ad1046208840b080e277a208c9d3080a2752207c97f022a23da1f6c72b03861b821efc6e903861cca1ebc15707ee09b40c281c70c0e14ba149c30b05250f2e1848292878b01ec40c43bd92d6074450b417d82ee05f40ef43b5847e10821a1c35706850b2e2a68483059505ae0b981da829f0fcc23b414382d6050a031c06300e903de122832f030e195c1f6814f01ee06721d2c46d0a510e3e1d4841687170ea455e438384ba2daa0acc35d017a05641c1426f83f2119a0b8c26f02e10e0e1ae8a7e86c308fc11c86e085e30ad41fa834d05c20c2c2a082f08003000426942f780022b3a106c00104190bd600084c885df0004235401b8002006a02cc00100b105c60ab8aa709ca0f5a0b0c16102de05c423342b786ee10f40e1850484d711a41de426587ea13e210ac46d0b5906ae1368adc832f09a4534418b84d212aa0afc4371141050621b8b8681b70fe4135409b87ea050203fc265078901a61ef8382805b00b40344071886e156a035c46d07950136185832515be0e5427f404b8236045c47040499476282414c8a48808f01ec1f882f705ea0f2420589ae807b00042304029886210e42a8402781b610ca012c3e907520e2a011c43709522cd2002c3a5082d0006002844d000a00042208b2a800b01c42cb80230b0206b40024023800200140d5824b16a10016038800100d6001401180710b7a08e42cb8001165616dc0d184430c21008e28d8000800b0004012802709d616ec01e8023004e00141198237032e15fa002c0050b76011c2d9859300e218940d184490c1900162c980470362) (ReplayFast.packedGroup 6 0xd5c0ea417f85020af420f81d4829b0a7c17d817e81df11fc0a681a501de11141be414d8fa21fec1aa814c82ff2d84221847f04fe13540bf83f1054a107e22281a487e31ab43a2865916ba1f1c13681810ea50a961c382a5050a281217ec47f0fbe20b433c886504820bf4349871d0aae17cc123851d01f2172c253429f888609fc0b0847f053d0e061f283e30ca90a7e2d085a309ae27a414b829f143a28641248247169e059a077c437061203bc3a287e30cb209041c0841f01ce17cc37d437d8a6e144c2578387047e090414b86750c7a19145648544829b0f8c3ac882f0cd210d412084730542155407384c70be6053438542fb888a0d8a0bfc2fb0fa205fc35342fb85be0f8c23f86b50eb220d41dc866885e71aa435e862f05fa1a3a0bfc73b0f961efc0bf8652859f0f8c21b8239030a0df209bc137059e179443782f3088e115a179c7dd10de112c42486c107e21d9c415880b05ba0bec03d835b05e6139c27e8449087a21a2005c48b088e002a167c1370bca113416787eb107201e4254844b10ad12a61a885370a1a13f44dc8441034d0b3e22584410afe180c22085210c0e14dc287850d072a13f416789b909510b3e40b82cf0d95181e1a88355100512a625488028c071104246883c8c03091c0ee45e5826e122c2acc4410181147e426866f01ee1c3a284c5090a722a0c3be451186a20d542f243c387861382262c14109c10dfe1a883550fe90b0e21b830908da138416187310f5a1b9a161c09b16b61b8c0e1872c826f04dc161886f090a21da161c47f026e122c4384137826e0b0c23f834d061212143da8511098a01e2161c4c50fd204dc16188410f7a03a43bd8b650a262b1c1bf86ce858704dc36281f987c60b7c24587b701d208e4011413783f20b0c23f8485107204dc363837505f2138c40941f983f2131622382ca83f31fa40fc84c506aa206a262c1f906aa147a0fcc6c50612135429b850d098a1dec0fc8729016610fc3d68891077f110c44441f98d8a13143bd825b0a6e143426782470be603e40ee82cb03f21dec222885f017a07a422183bf1111131629b84910ab21a4c262848b047e1c8a262c5370922156434982330be603e40f08149098a122c43d824101ee19fa2ffc2cf10350fce1f98a8a863b039c117431b84722d6218cc31b06320c722bcc57906a2216a2fcc47f0abd16f61af85bc892b03a424a442f87ca0f8c32c41ab86f210bc0d545978b2e1e6a2fbc4890ec917ae24488468bcb1d1c3fa81410f15178605e8325056a13844438225106509be15a854683cb0e4c0ab839b04de0792218c431086e20fa2edc2b51595175e1e883d5082d173644382b510b5125e24b8874896328bc0cf84b08b9705240f045b38b66069a2e4c4df0b85171e438835110b110b6216889a8af315e443945c390be0d4443b45bd86ba1ff22ddc48310e516763eb87430f8a1aac3f285ad0df1115e246887284cf078c05e89051321079e28684cf06161164270876f038e2dc405e826708ae079a254c4a9084a1aea2c0c34b10061e443a7876b0d5d15e63dc885b0eee1dac36544e589ca25322a2c25b14e5087610e8b1f023a046446f421d8eba2832092c18d024a08742a289768ab71c2c599872689531f5c17d88028813047c10e412b8812049c095811f0266238a093c4090952272c093890c8813156c2bc8409138515e6089811d11dd156e2548a0489df22445a58840869b11fc2c042c388fe1672047c2c3011d0496089812483230a7c2bc414583220512026c34d009901b6036855a87930d341e4443d86b610f2047c2e5011e2c3427782fe8b730d14327863a8b6311fc2f1417782ee076a0c9c19315f50e3e200838e8a9b1de412887ba83ef050c0fb43b783de09ea088c3b7022215344c3411792ea04544764111822e04444ba43b793fe269c08689d8871f0f3457a841c85db10741e683ff076d0ba623f882a85630f4415842058a621b3a0a3c2050b621c22067c38f0e3103360a380cf019a27ea068c2ed05d2248a066c0cd01a2256a2dbc2ed128900ae017802b123116ce5a288388b63080c369431d94ae0c744d6420583f608143aa45ad838607ec28d438f8e0e1ba411286d6863f0fa41c7431986320c7c4d545a38d8621ac0ab876886a7168c1a9834f0ffd168e403835910890e961bc83f70749168636182590ed1164e2c986d704061c622cfc3790386055c0fd82591629167624287ea8b3709641fb899a831f06b40c0818e8b2708142c945978eb6207411288468b271c640fd876487871e543c4869d0e5e0f0c540458f869e2a2a2c6c85b150a20922c0c485107115ae2a887f289031b3c36384810d95021e0c28253010d15a612e87328abf122443a455189061fba298c4830d9514ae24188168a5311fc24488188a4f2b5c42d4521891a1dda1e1c15707850c6e52a8a53063626a228fc48b10291166185834d056a157c1e4850f158611641c8451b82ae09645598aa689a30b845528b74894b0b741dc441380fe0a6c0d143bd877a29120c6c4d1031a281210ec125138604c44b74123894a27245018123131d07660ec821c875b0af428d43ab875a0eac02c4145828a1dc2168c2d116791036209840d00f913460c684d08a3724f44ee81211361142e017802b123912a6254811116a912a64ee811b11ed0636285854512fe)))) (q (q (ReplayFast.packedGroup 6 0x25413b8247073e035c0b7809b01561d8440188530d7601ec0ab88fb052e2462055c34b065a00743a7880f0d5e02f40ab8996803b0cb400e83c90a1a0ad427e89b90edd026e40b85cd0a8e1b2a04ac767109214cc40588690c920fd415a8af7113501f605a858d012a0d2c03e40958ece21cc11287a880fb15e42c081e7003901b60118449002a04dc011844b00da0be41b3830108822ad415d807d048602542448822812b0dfc04d80bd012a091c05689ad052e264204acad3012901f6127807d0156091c1cf80ad018a0d4406340c5818a031e24487d51002138c35c40c58632122406286990e82138c3a640c5818a0662055c511091202ac3c181410e8101f603e8247073e02b406385eb09120d6c40440c784ca06642fb85eb018b0a5c13340ab870e08e414b878f141101f6055859680db005409b802308960dd41a581e500da090c09c807c813712243aa409589121e6203ec3c3047208840748427038e0a8439d406d83ca008c09b8375002a04e413b81370046112c00a837503ca026c200809507d611ac125807d015a056c07c806d032a078204ac34b018a0f641f480c70466025411c8514818f10dc1c384730a12153a04ac095015b02b457e81dc812b031c1e68095024604441968abe812b03e404a8b4903c1031e29f80c7012a056a062c41d00fa2d3c59f80c502b603f407c81dc8137026c09cc47b0169033e1f58a88818f2d3c3b88b3f03b502d612385af15c22b8c07c82b116d2077204dc597013602ae244876506361e9a04dc25504b61cca02ac3e90756105a014c24107b90056011801503ca1124225802900aa017e41287f91066116441e40558c0e01543b0874f0ede09bc34d4055861211b42ce85370a1a13f402f843f00a9017e3828713087a1c8202ac4cf0f5a0d0442940298ece20ac424871b101621a41a085030879005609b802303ca112402a8147002a085c014844b01360dd418082bb06fe27f45258a490582031c52280fd020e04244eb89691172017c05584210169031e1bf8147042e0a5c4fe409b8052112c1a5809b018e1cec1da8750818f026c0148469038608fc06387c90f961a9c18581aa818f0d2c063846905be0f8c21086b1103e09c41dc8660818f08ec05dc4890f99026e244870880ab0054225805508920dd455a80bb01360d441aa87468177093c10b8a6f0176031c067835106aa1f02067c3e30d261554067815f06a21bf2067c4cf038607ec10a8aeb025e2252063c38702c102ee06380bb02c1031e11f835106aa1bf202ac44b06960154224809b81360e1c39c873d0e822a7c39f409b847e068202ac3670696112c02a8449069605841c380290696026c12780bb86122964287850d0a262a642578138813708cc200822907a2061c20b839b0136058202ac4010896112402a826b070e071c1f6405586120d841a28a5907d6050428681fd082d00561218593042e00a4234844b019e09b42248375156a0c041278a6f11aa02ec48280c5018e0cbc02a8017002a0e040e282ab02a211cc164855505e6133c2fb814d02ae07a2136c44b019e00a41388381038a11cc2ab826d0c7e2a643a48ae90d2d09b613684890fb509c60c3824908f608a2136c1c50d26155425b84cf068217aa0e2c23f048218e2067c029038a165c067823f060e09b455c873284db08fc12d8341063613343c0848f0d25090e24488288477108415080e90f2907f61cd82c2813711a416f83e30a6e0e1c287850d03fa026c37e870d0d1a14ec31b409b96f21c0c04d871e83fb0c2423482430f5a19b45bc867a83cb110401141a18d0e1b54368826f0db105860b086ef0de61a2413786f482c3070c11f826a827313f4267823f02721bf4386868d052a055c03d81a0827302f409c843d0d16055c14881e882731a4437f807b052e04e20a6c717108621841838341056e1332011c4d50046053443b88410fe61dec16f81e502c222442308b610be61a1407383e71682143427e89b910be113c44483b90d9d05860f28023029a1fcc4208877026e110c444816116ca2d0456487bc82c3210443b83090ef61354287816115321ef45b086850b361b3a0f2c023029a210443b83090ef61354394843f038608ec44881fd0d9e09b45a1888904e214340f2427189fa26e4227885e8477008c0a6884110ee07944208877087e0c243bd84d50a1a1eb41df41e58a72206a0b0c513158e14340e384b3155a1a1421d838b11010536011814d0eae05843fc882b07061924222882482c3120c41e414d804605343b3874306ae098c29b84910ace053c241876f08861dda0a6c023029a0584138830916d614aa0b0c14d004616ea0a6c02304e205341848b6b08860d5c3e283f3101d053609b802302c21c6c221814d048e17cc07c81dd0422084c17b82fb06e90536131814c82c3008c360816104e6111426f4161838609742b285631586133c0f2844310d1053643487a904f21b040b0815713d20a5c2094023829a2b6c23f814d0502008c5b0829e804710bc152823b0e8a191416f82411636008c5648736847710bc1528431091210bc3f8868305be090411d802315921eea152c4890e4e08fc0af8818853f21b41848489086215343dd81c7047214d2140c14d0bf105fe12b8568829b05340bf82bd08fe1f7c41687690f560b3c361417f829a0a0417d82bd02fe) (q (ReplayFast.packedGroup 6 0xe9428787b2832b0de41f1846d07ea13440ca8b030b4d067e2368033006a17542f485ab0b1602f41fe807b112613420cbc19f032e15dc0c0858a833f16140c0856e832f06540c0857108b215f20cac58708b216420c5c5fb0bea15cc2e985c1070216a42c484690949056e2f385cf00060be42fe85df09c61662077c371000500de05f80bd0b49000e001803709f2185423f8618808301042ca4037800600da020c60f02ae16d201bc4410a5e069c24486148007063407780030b2a010401b815b02ae05c630784490886064a0adc5b50316056c2f8844b088a064a0adc041007200cc021c2b500f624ea01bc039006e00cc0b8404184be1652001c0ef000601040c88445094501060778003007200cc18b835b00820d8c25a404188fe097c2cc40038892010c0228441071e2ad40018ae7007e010c0dc4003808200fc019803500860114001836902b503be07781950892010c022838f001200341718401007e010c0dc80cf0991065622080ef81de111c13f40ef81de064623f862081df0634077819103271874241862883231124200861d0c1e06441cd839d082e0fa430241918892183c22585f1056a0e4429285010be218740208039006601142f1833f065a0c842db8a6281df11042228443088e03ba0c6c18d032211042ef419188fe17720c6c5d9091217720c5c4510c1d05c648d8a2105d6288a0a6c14d1475059601c8033006a0cca0b0c47f0a9105461af8b18821b25742a08119021a275a0a6c92705d628fa0a3c20303f601320a0c4890c9901fe244867080770c1c0ab83f706f2071c23782ad00fe068c26d84d903fe08040d78ac30a7a0e4c533843b056600ea09cc47f106d04d62648ab4809b04d438c844d0d2a1b6c2258711017a1c0c03d804d056a112438f413580ca1c9a08aca07128604544d940d590ee170c29b407581e601d2057c0af0e95017606a805c824f03ac19741258dbe1c2c059872681af262414e89a280fb111c03e8125088a110437d87150dbe0d443d9825b01ae02f41c385130dda08cc1208297095e18f409a8187063901f62208125088a01f405f87c708861f9c15a85470d5901f6092823f088a01f41c34125888210dc234844517021f7c38e83e3047e11cc2aa844310d61eb42238768824711fc3e7411186e20f3204fc09f032503be2f885950c52177430781710b6903260c081b0818f03a41aa82e10a85007e19b801e818b094c105821e818308f41f08499073102fe3eb847f09121f6422087d4816318cc2f7808481230d5417083fd00f62b940c2826901d2065c0c584db09ba088c0488a99072a12b418681a9080e109409d8165057e032405f4075832201d4143828913d501d60c889f9053627ba036c48108fe1b2424386cc80c70d541ab8818804701b4226805f05960d8c03a837514de0254036805f01820314031832f030e008c07c8415158a02c416880c70692116c56d847f083608fc39340c784ca087423f823f0ab5018e02f806d00ea0dd404a8a6f0182031403180c715de0d245a7808c818f099423f84890f61018e117819907a20f543758063021503165378095049203f40cc8127044e07b41078b4f158a146406140c184fa0af40ea40b183ba2d8c10382f680eb01b402f836506da02c402780830182015c03a80f90662099406280c7160a0a4446a40c795ce07bc30040c5812a06e405a4075865e01d2060c057009e092407e81b905ae0cfc06e8083033102c602f804f06ca0254041827d01620af419883de80eb06643758b3900ea042a05ac3cd1622083a058c27d018a04ac0cf8b3880db017c03680b1003e03041b2844900ae2c4c027836d0eea2ad404982770372020c12488d505220992058c05f00da0cac23f8549091221d442e80b50ef1024e16b838e80df0d4c2e3405f888e122c063805f026e0cec19b836d06ca0cac3ba807901261124392806f104e20843fb80ab106101be234843700de21143e986b70ffe213c55087c307c60d542cf83b90aa6147a037c307086e11a405e811113220c8c27d84f5091e0c4c058806f052e1a4a049c0cb012611fc42c40cb869a20ea049c47f01dd01be18380bd0222264444b89b7064626d44a7809309f60afc065850507420bfc0e4806f09e104461a8835b100d03be43887ed14fa0d1a06bc2510635031e02f8137066e031c224801f00f2035c07786b30f2e1fdc1eb883081df0504262869f0f3a09bc3c640d78f4a21144038867051a1afa063c05f091611fc41d887103f21fb205ac35114b62a541a3409b81fa066202fc443088e017c19e833b066e0db404d80b50822110413f8775018e03f457f80d7004a0c7c58b83d515c5035e23480ef05f9031e220853f04fe056a05ac05f06da0f3419b846506ca02d2062c18d0812049205ac441015b025410740ab856a0f2204dc05f06ca110419b8279057a075404ac1a50b7a01f61ab81a480bf111c00a4023830e092419780fb0335007611f8574802b008c224806d002a04dc011844b00fa0be41b38441156a007402f882a803b025400e8247073e035c04d821d065a200c3eb84e30d7500762c6860701560cb400e82f1044a1d3a055c3090fde1ddc40b8537152a178204ac84910160d6c04a407d80da005409b802308960dd41a5807d10561d5c41287f9106602f432485db16e901f61a5844100fa) (ReplayFast.packedGroup 6 0x28d40c28007010a0dc409e813f031902162298014800f007c0018445000d0186001801f088a016c03680131482001e1b7836d000d004e009830f13e603fc4b2405b907a120c4204013861e259408380f9052e273a003c06d147e100c009800701a1004e0308085116a004c02d8b21011e28d2003c40b1602001a068c7c510161fe440d8b6f0d5d01b60a8880b06ae206a003c14d01a2001a00fc003025204dc09d806d003e011a036c13700da223c08c82ca80db04ec0c9847f0fd620e40a18b6f00d9050e41c830915a2215c1a789f305162dac4094129800604a409dc13b090a122c43b413b90e211fc4374129800603fc1b781930251048e2428122825305bc0ce8355013204a2001c441000504a6520814d12ca0c3c5878a34800711340018047034e112c03c852d0fd6215c4378b791071000e220844b08021124094844d002a0dc409e813f020603fc07a83cd056211ac0018763045e085c0aa85b90a46289c0c58a2c82530db402b8092810f2bc415d83010799011e245848d102e011c1aa8456808f100c16580470896216a023c6cb04be100c1658317028604a43bb8087008e12f455583970892221a023c04708921732043c07b04be13b4257849302762ba404380e70d020cbc3dc4143880611341654129891a15ea087c77908fe1dda057c0af160e0052078c24701e21d8a054c0a911d6275c08e89be815302a447f8113126102a6087812913f9029e4eb893102422692050c931119a074448b4053847205c201fc03d034200fc16b803d056208bc1e680f903ba03940be803300ce02a201fc03f088a00f4029822f07aa175c18f814503b62c440d0405381f2014a01fc05302d600fc07c822f16ee013c22584530455014e0f081dd02d600f405085af04522d3c0dc83d5028a014c18f8af90436050c2298b310341028601e81a103ba05ac0f78463162500fe0d0803d86da00f405080a702d600fc0ee830102ed00fe05b803e814300f405081af0c3e08a40468303060206a413f41af807a02341b682d9060605de0d48014807b0c04020816b036208bc30f803d02ed028622681bd089a1004050876301e208bc0d783d1007a187c20c8177008106f61b68014836303c4543817503b906be053816b16ed028605081ad842602dc0ee40a186da028401f416b82f205aa0d5c0a715f506a610382090065030e06181a0834b0364233419f833e11fc24483c50d99067e0cf84830d9601ec40b419f8d9e01ec40d416582ca157c43b419d833a204c242881a833b122c23f881482cf1edc23f87b482330dbc02f40d5929a130445e811909c9007e19b836f00be007c195848510be21043f980d50a1a13f41a384470ef50446131825f0d9d038e0b0856a8187030c06cc44101b2111c0ce80e3027e00040b3811081b30674071813f0002084401f85d7088a111c06c8363012a03d416283b701320eb20cec1a106060c0401c801482b30fac0ce40c388ce0ec41d98040813b0114560401786de017c220836d065611140d2801710ee21043f9885f061229642a9850d110213f457c881b013a222200bc36f00be111400b8849033e200a00bc36f00be0db41b2833b067a0cac2228649002e030c02a87dd1016218c1fc843b054e0c44279855d04c62d4a061c36f00be11141e9819f04c61f142c787f8802f1924453831f09960aac1f7853f002e05640618447037a1d9c13183a2834b0dbc02f81a3888211142e441a183220dd20cfc26316d60c241858824832f065c1ab835d0cd5065e33c83510ce90656244804c83270db41b88136832303bc22680ef08a60d8a0c6c0590799062e22e804c814b014c02880a501460bb20c2c2d5055e0f320b8c3e305be1252062c237018905be1a686c482cb11fc2dd415b8e6a09a434d413583d602f41ad82b5085903a613482e106aa03a45198429084610ac44f412389161ef208ac445154103be1b483650029032606484890d45032635084410d4a11fc35140bb81921a9c05d877f08961f243df829300a902ee064844b0f9202ec3e586a707ee113439d815704b203bc32984b9097a2aac1cb87be81df02ec3e586a70192113439d815708961f2407786f1048a16bc197816f120a01541a880bd08f62662077c0c908961f2435380bb0f96070c0fd851b0f7d032609187d0800b0ffc180800481771f3c22180ba818b0b7403d83fd030a11bc0d683e715d2031425d842b043100f6158803d0c3d015602a82e9105901564158489088220a2001c00300a9005600180148047000c011405f8006017a01ec0030079016600183aa808b000c2084041800613aa000c003000100fe00182f68073000c106403780060bd201ac00305dd006e001801a8067000c02c400d8232240a004c2e31589000e001800908fe11d401c803680070634006800300660dac0b282b5001211fc0b84033801a00cc01a80ef033100e622285f0801b010407a80f9006a00cc004803901920ca410e803f06ba1394004835d001a00cc01a80450b620aac187811481930db4001403f801211d425185f0806f06440c9400982b6002401f8003008a0c12004c44b0802002400680c9089a0b8c0678441006d032609a804186ce000a01bc449031600dc30785dd0be201045964037889206542e280bf0ada16fc01b858307ca03220cac3e3032e067c0ca85850ba2))) (q (q (ReplayFast.packedGroup 6 0x142a005c00b012601ba005c04300b201ac028800b04ed01660288097086e028c021879d00260d44210805880df028c42c805100de21c421b801308421fb204bc013012d028e22584450595024e23f80518126114c028409380a2111416580430b65014605180e710ae204c028888f06b221bc185809309550146028844d0ee5028e02887730146113444740a39026028c36387b507f2215c1ac826308ee15845388aaf018e21ba051c3f910ae0d6413184770aca2a643638ae9065e19f2028c1e30146014444740a390ae0d7436382730ac613f405e8839060e0c9405188571026110c15a88848147120c0d3405188920142024c0a3009224dc08d8a4e814727fc48081331401012608f89328063099446a81cf01a900b608784890ef5009e537809916fa028c29f802d00ee00c4520802714960a645854031814600b4018802783e2009c2584031805a02c429f803101320122058c3270a2d028e04c802f006228940168a6f0a96145a04ec52901a1024e44782610d8d0246000836f0349023e04787bd09061ee203dc17503b101e600b801480e72244124868307ca004c43a881902be20fa038c46501b1018625084ff022d00ce019806108fe0152030c03308fe19a40098061032e0e1c32c4061888a01ca019c03300c2010c24586650c96197c1e5863080c3112c019801300c2196c32e843706a210843284061806601ac127835500c201c43238053017501c6019801302be0f0403884410281018601983550026018431683870c5501860198355080201ac127801300f60ff40308a1f05f201e2030c06b04ea01842258661020e198c22184890ccd01e60af83c107b211543a94073891211fc341406984ee01aa019c489088219da00dc0cf01e217ca009c47f0066006c00982410912010c341403388fe004c00d823300e62c74197810101ce00cc07b848905962b6c0b0801f019e01a40a48a8680e7004c039801b00660cbc07880cf059501ce0218012807b00f403c4033803608fc0ca401d836e01ca00dc0130086004c11f82410466122c23f8471003a006c03e870a8037040400d832f01ee1fb4073887b02de04545a08069054e14340a484f7062a078200ec63d0cfe006e01f813f027a111c2f980b501da03ac54381b107a2062400d8033003a2d840a9401d875e0aa41c44013810e08e4047801d010e08e404e847f0886111406c80550f261e8c00984e0811f122423f87ba803b0a14043801d046609f414b829113f203fc0ee4087899201aa00ec139047e065423a807d0039021604286b9010e1e7c42d82390bda024404788468123021c3cf885b04721ae4209844910a1023e0488800810f010c042c85d08fe216a035c44d08821124225808500d6023a042c191156901fe05e80d680eb097c12a80c880cf096c0ad405180ce215a021c4410892113403f806b00861134225847b00ea00543ba84490882033c01182170dba043446a8a7b0a0e29d4028809280eb01d407a8371065e04fc03c8103045d01e615881bf0bad01ae023806a8087113402180ef08f901d6220804700fe1134224806b834e1224033c0790d8e204c08388848087112c22680430882011c24f821700ce12240d380f1019d019e10b85af168e241459785af048e03c401f81b30109010e03f844d089211042258067120a03cc573806b010e010c0b1816d00ea2bfa043c087100a0b3405181a080d7122403580bd04b6035c4d180f1028d01ae34c876d0eca1d34030837907ca01aa021cb2f008602c43bb404382321a6c3b780430e9d046610181d681e7011c0d380790912080c59781d68147028c57381bb037205ec2eb822901e608c2067c247007d02c644389950d9501fe08c844d08921104225812908f211ec03f808f07d6033c058812f026a04dc3af88511002048c0ab891d06aa211a09bc44b089a1124244876110a6200c0ab807b123a0d5442441358d76122435c412f96e605b41e74129823211042258ae700ff01fc33941238d7201ec40040678c66019c1184119889611042268449023211a41f284890ebe214435c83b9108e0b7c05f4119889a1124225876110a62cbc35d83790302055c424846d017e0f9c5268802822301643c3847f0f09041e0ab83f7026901663c2844109121e0a02ac87702021eac11c81070ed2125c02c844500aa2d6442541018202041e43b84470bf1040609d81010e3a2d8405a8247007a0ac401f816b027e06e2080c16510ee072c03e805480b7217c02d881a811f011c0d384890a4d0036097800c80db0594047806c816b09fc571409d8246059a042c9d107190186030864508fe190a030c64309121104320405b8d9e1dec1cb888880b305fc20787aa80530ffc01983a70139007e3d7887c80270cac05540038322000a003cadb00b5000e00f8003000e041c042801306de0db401185c90169004e071801300460dc409e813f0202040c03083cd0562066c1ab839b00b200a2009c0e305be172402d8061148214dc0d0811109de143c17c84c300260b9c1dd8a8a820f001c00f800302ca021600b81a501b20ecc1d88041015900a656d84890d0600a443f4007888a000c00385f9010a023e2448062810b007c222800301c6001c2fc8adb00c227cc14b838680c30dc409e813f02020f3451f88b500b20b940c28a34800f007c001806d00c2) (ReplayFast.packedGroup 6 0xc4002807b006a028c020803903960032018c043000a00fc03d8041014600e4018801f0396012c006c191001a026c01b80d104c900fe021801f00d100c6021801f00610016021801f000a14fc018ca6f00d100160028030806f00dc088400580860144020801f000a064404d836f01ea03fc08a803f08a602541de8433039e011a002c043027e04f40208405006e001408881f680a3007c018804b80860dc403440318322026c0cc80f900610106021801f0082005e00b81148083010c02081cb00a2085c00f81910202012c08180f5023208b403a806d148d012e02181cb042e01440c8801f008201a402580e70152003c4f3404b8086010400f8069032202bc05c404186e206f201fc06d014d007e021801f007e01c42228059016a01040a0804b082a01e40d0404b8322083a01fc01f003a02740258261007d012e00f8130807b010c01e401f8086007c01ec0b50079007e025848908fe0e6c00f810700c6014c056814b021d014e244847f020e00dc04780530015012e021848908fe004c21c80c9013a016c0198037011e012c2a78a790125016e1f2847f0912004c083815f000d012e00e8acd001500f602180590082017a01dc33700d5009605b81de803b010c01d80bd003a00f401280c9009601bc0d580d48097010c01d803d0196009405589210886007422282b901da02fc00583e701c60de407b83ef01de016c06b818102ae2aac16e82b5113a127201ec105015604bc07880f70166006e021801a803b0074222803c803b02ac00e8443008603b401d80ab01ee038c01e80eb01de02c42d680d6807b02ac00ec01d025d00ee0918105087600f401b80bb0612010c05580ef01ee03a409681c708de04bc03381270242110c22280e301da2d0c148803a807b010c05580c1009604bc12380cf01220f44052803c8097048c05f8377015603dc22280ed020a10ec183808101d2010c03c804b00f9030609180b1015603dc0e180bf03f6030407740ab8156114c07640ab888e0c5c09a80bb01ae02ac22880e282870d5c4394093846a043a01fc03f0125020e01f8082805b00fc01640b9807e02e20a0c03f0b9101ce01f807280db00fc036408f807e023a02dc03f00b5015601f8054803700fc00d413b807e067a00fc03f003d04e601f8164800f00fc003409d807e0272092c03f0249018e01f8062826f00fc2184135807e13ba098c03f040904be01f8460816700fc059412d807e29aa094c03f15b5025601f8094824f00fc3134123807e2202090c03f0c45046601f827e822f00fc13d4111807e09f2087c03f0d99043601f87ba820f00fc43a4105807e210207bc03f0ef503c601f889081df00fc36740ed807e217a074c03f0f79038e01f888881af00fc40d40bf807e1a1205dc03f10ed02c601f8728815b00fc341409b8206026a043c00d066204aa035c04301ca0dbc588836d020201a40bc8079009e0cfc16d821b05a60d9406b80ad010e2d1c125810b00d6041a043c06903de07cc04340ad820a042427481e080c309342dc80610215012e09f804a80fb01e401b8043007e045406c81a109360d8c05640798086005a01bc043003a01f401b807880fb111c00e405981620cec08a4043890a122c02c848b00862104021800b0d9e17fc02a4059807e21dc3de800b0d9e0f6c074881a801702fc005803f0fe5002e01f80bf01c6002c03e80ba8017122c01f80e301da04440678059027e002a076c03f017e02ec04b87de8123024416240bf88fe02fc3a184470aa102fe07680bf088a1542076c25d08ea0d7407684770ac613f407180bb08861f9421e87c481db0fec35540d181a2004c0768083047a0192076c0130e5208f434240e7802a03bc507810c81a3010c2dc409382ca0e1400340618dd6018201bc13d027e0074025803700020dcc0498068817309fc043ca7b0019020e34284830d0100b60168483021d00fe0218086801b003401f404b827a000408a4047919a04844a7400d81e2003446c811d131101160e78a46807f012c1ef401d803a09240238119007d007608c8191065e011c0c38249003a011407d8106803b03b40238187049200740418043034203e407d819f00da001c07b8949119a034418782a3128501161248047022e010c0b28187003a049c0418123000e02e418480e702520ce419a80448253008c19880310e51048e124808c822f05d458240e7865e039c1ab834314ee045a08cc0f5065d045e139847f0a61031e22788868097012c09640299262073c4664005818e001401440f1801a047c09988d0812303c4067405180a21b7423f8b3680170244005407980f2002a038c071001500f601e800a8013002400540cf819e002a00ec01d0015006e00d800a805300a400540d981b2002a061c0c3001500fe01f800a822b0694005410782b2002a00bc017001504062eb800a814b02940054005800a002a07bc19b001503ce206800a81d70e2c0054045808a002a012c0250015037e30f800a8003000400540d796da002a06acb0900150346562800a8197229c00540c98752002a063c3eb001502f61f4800a816b0ecc00540b18762002a051c3030015024e0da800a80f70c04005406f882e002a034c3cd0015014602180688017002c2ac80508017002c065405384aa014a006c131001901ae06f807a80b3091c0d64027804e)) (q (ReplayFast.packedGroup 5 0x24006800102510036004847f00aa1224009800b070e00341a8808480130024006c005000100260058007001204e2000c0790086045400680a30001003602180c28013007424181410a6e12442b38263029e002400e826316fd002640b8443101d001600480e501c20cf4002801d001a180400381390906023c40b82570709001623f800d000a2d8c125803307ca002407280250292004c19e8137091211cc2ab815d031e043a006c009067a000a004c043001a04f40d0800301b2045401e84150322068c107400380060022006c00516c608cc123824b088e002c047809d001a11fc2448033018a043a006c2dd04aa11bc00e808307f2036c1f38183078e1582002c13d000a0052004c04d00ca122400e400580060cf400280650249001609e833901ba038419e80e50c02023c0168251025a021408b807e8007010c00f800900d2010c004801f01be0db408a83670096000c002804114de00340f6800f01fa0a6c054400f8086007c02080050012012c1b3836d022a037c537800d03da0232006c12b01fa08a40084009800a00240068043003e06441b8836f020603d40808115013208bc0078037002301d4036813b1279003e021810301ea0dc400f8101045e06441b7811501fe072c20285b900da0ef2004c005001a010400f81cb002e003c4898009003207d4008801f006e06440e5802b015200a41268021121e242c486845f00e611fc0a14021808600ac0148109032202a4066801f0396008c4a58949119a0284269802708be0b1c0b4802106f6286a011c02302260c5c45f88f911ea02244738021005e0172014c1910152042c014809f0116044c47281cd11d900ae0c880fd01f600a40118317005600c447f81cf118100c607d80fd006200d2015c8c5125600ac4804029805224da01ac0fd1256230c0e9891103560682018c02b051e2312015c01f0042073c0e08935127200ac02e40198396244c0c8800d0032004409580fd009200a408f88c7039e24b2008c0430021006602181910082114c011890d002303cc0d04009800a00340e58913032201dc004812b01fa01240088019026625640e789f88033281414189fc8023047408d804512d9002600f8005006e01dc0e589130322003c00b800d002204740d08009006100460d080370396002403684be8013010c0b98b1701a6006400880088047008c0a0400f801e114c020403182760282007c00501ba007c00b81cb15de2ce4007819100ae013c4f38087006e20345a68060802f010c00b400d8086007c0e58b5f088a01ac08a400583960014018800d006a068401d82da806b010c09e803500b22aea006ca6f0086) (ReplayFast.packedGroup 1 0xc22980008007001400084450006001c09c847f0912006c04b810c800b002c00e826300021114003813909060d5c29b84910ace053c0634001800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15417 : (runProg 6 (evenMask 217) (s15417,get4 s15417 0) p15417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h103 h110 h112 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u106 := (R u112 (R u110 (R u78 Z2387 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s15417 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5722 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1400 32),Z7450,(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u117 Z2834 117),Z4682⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z5862 u126 126),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,(R (R Z1605 u79 79) u87 87),(R u64 Z3269 64),(R Z5190 u126 126)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z6936,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,(R u112 Z2073 112),Z3722,(R Z5369 u103 103)⟩,⟨⟨(R u53 Z1027 53),Z7186,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2582,Z4186,(R (R Z5524 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5757 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1470,Z7598,Z1470,Z1470⟩,(R Z2911 u128 128),Z4728⟩,⟨⟨(R u68 Z373 68),Z6525,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u65 Z1689 65),Z3376,(R Z5232 u87 87)⟩,⟨⟨(R u15 Z716 15),Z6974,(R u15 Z716 15),(R u15 Z716 15)⟩,(R Z2210 u59 59),Z3787,(R Z5410 u126 126)⟩,⟨⟨Z1150,Z7236,Z1150,Z1150⟩,Z2693,(R Z4306 u126 126),(R Z5557 u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5788 u106 106) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1515 32),Z7679,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u123 (R u121 Z3026 121) 123),Z5099⟩,⟨⟨(R Z540 u79 79),Z6886,(R Z540 u79 79),(R Z540 u79 79)⟩,(R u4 Z1827 4),Z3542,(R (R (R Z5290 u87 87) u109 109) u126 126)⟩,⟨⟨(R u1 Z825 1),Z7010,(R u1 Z825 1),(R u1 Z825 1)⟩,(R Z2316 u46 46),Z3840,(R Z5451 u102 102)⟩,⟨⟨(R (R Z1233 u87 87) u96 96),Z7297,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,(R u53 Z2725 53),(R (R Z4484 u102 102) u109 109),(R (R Z5654 u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5823 u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1562 32),Z7805,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R Z3076 u59 59),(R Z5148 u106 106)⟩,⟨⟨(R u68 Z587 68),Z6914,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u53 Z1885 53),Z3620,(R Z5328 u102 102)⟩,⟨⟨(R Z968 u87 87),Z7107,(R Z968 u87 87),(R Z968 u87 87)⟩,(R u112 Z2433 112),Z3882,(R Z5479 u126 126)⟩,⟨⟨(R (R Z1339 u89 89) u122 122),Z7395,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R u53 Z2760 53),(R (R Z4582 u106 106) u126 126),(R Z5694 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5729 u103 103) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1423,Z7471,Z1423,Z1423⟩,Z2878,Z4692⟩,⟨⟨(R u4 Z339 4),(R Z5868 u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z3277 32) 64),(R (R Z5196 u87 87) u102 102)⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z6940,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,(R u57 Z2089 57),Z3733,(R Z5379 u106 106)⟩,⟨⟨(R u117 Z1067 117),Z7193,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R Z2607 u113 113) u122 122),(R (R Z4224 u87 87) u109 109),(R (R Z5532 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5765 u106 106) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1495 u89 89) u125 125),Z7634,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u57 Z2926 57),(R Z4732 u126 126)⟩,⟨⟨Z384,Z6724,Z384,Z384⟩,Z1741,Z3422,(R (R (R Z5250 u87 87) u102 102) u109 109)⟩,⟨⟨(R u15 Z720 15),Z6980,(R u15 Z720 15),(R u15 Z720 15)⟩,(R Z2237 u105 105),Z3799,(R Z5417 u126 126)⟩,⟨⟨Z1155,Z7250,Z1155,Z1155⟩,Z2703,(R Z4340 u109 109),(R (R Z5564 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5794 u109 109) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u78 Z1534 78),Z7715,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u123 (R u121 Z3036 121) 123),Z5106⟩,⟨⟨(R u4 Z551 4),Z6893,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u68 Z1848 68),Z3568,(R Z5309 u87 87)⟩,⟨⟨Z864,Z7028,Z864,Z864⟩,Z2321,Z3861,(R (R Z5456 u103 103) u109 109)⟩,⟨⟨(R u57 Z1251 57),Z7302,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u53 Z2735 53),(R Z4499 u102 102),(R (R Z5663 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5830 u109 109) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u15 Z1567 15),(R u57 (R u53 Z3110 53) 57),(R Z5156 u106 106)⟩,⟨⟨(R u15 Z615 15),Z6920,(R u15 Z615 15),(R u15 Z615 15)⟩,Z1982,Z3684,(R Z5332 u109 109)⟩,⟨⟨(R u4 Z990 4),Z7125,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u112 (R u110 Z2484 110) 112),(R Z3967 u126 126),(R Z5487 u109 109)⟩,⟨⟨(R Z1366 u59 59),Z7414,(R Z1366 u59 59),(R Z1366 u59 59)⟩,(R u117 Z2780 117),Z4604,(R Z5702 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5747 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1435,Z7501,Z1435,Z1435⟩,Z2898,Z4706⟩,⟨⟨(R u4 Z351 4),(R Z5872 u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u64 (R u32 Z1619 32) 64),Z3337,(R Z5203 u87 87)⟩,⟨⟨(R u15 Z708 15),Z6948,(R u15 Z708 15),(R u15 Z708 15)⟩,(R Z2157 u46 46),Z3739,Z5387⟩,⟨⟨Z1103,Z7199,Z1103,Z1103⟩,(R Z2634 u59 59),(R Z4244 u87 87),(R (R Z5540 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5779 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7652,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R u57 Z2947 57),(R Z5069 u87 87)⟩,⟨⟨Z440,Z6787,Z440,Z440⟩,Z1771,Z3505,(R (R Z5268 u87 87) u106 106)⟩,⟨⟨(R u15 Z724 15),Z6989,(R u15 Z724 15),(R u15 Z724 15)⟩,(R Z2264 u48 48),Z3808,Z5422⟩,⟨⟨(R u32 Z1191 32),Z7262,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2709,Z4358,(R Z5579 u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5808,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1554 32),Z7745,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u123 (R u121 Z3040 121) 123),(R (R Z5127 u102 102) u103 103)⟩,⟨⟨(R u4 Z563 4),Z6902,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u68 Z1857 68),Z3577,(R Z5316 u103 103)⟩,⟨⟨Z911,Z7065,Z911,Z911⟩,(R u15 Z2414 15),Z3874,(R Z5464 u106 106)⟩,⟨⟨Z1302,Z7334,Z1302,Z1302⟩,(R u117 Z2741 117),(R Z4520 u103 103),(R (R Z5671 u102 102) u106 106)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z5834 u109 109),(R Z254 u14 14),(R Z254 u14 14)⟩,(R u15 Z1572 15),(R u64 Z3171 64),Z5162⟩,⟨⟨(R u78 Z679 78),Z6925,(R u78 Z679 78),(R u78 Z679 78)⟩,Z1998,Z3691,(R (R Z5353 u102 102) u106 106)⟩,⟨⟨(R u68 Z1006 68),Z7176,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u112 (R u110 Z2495 110) 112),Z4156,Z5503⟩,⟨⟨Z1375,Z7428,Z1375,Z1375⟩,(R u53 Z2810 53),(R Z4616 u126 126),(R Z5706 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5751 u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1443 u96 96),Z7569,(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R Z2907 u128 128),Z4720⟩,⟨⟨(R u68 Z365 68),Z6249,(R u68 Z365 68),(R u68 Z365 68)⟩,(R u32 Z1623 32),Z3352,(R Z5219 u87 87)⟩,⟨⟨(R u15 Z712 15),Z6961,(R u15 Z712 15),(R u15 Z712 15)⟩,Z2194,Z3775,(R Z5394 u109 109)⟩,⟨⟨Z1125,Z7224,Z1125,Z1125⟩,Z2658,(R Z4252 u87 87),(R Z5548 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5784 u106 106) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1504 32),Z7667,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u57 Z2953 57),(R Z5080 u109 109)⟩,⟨⟨(R Z490 u106 106),Z6836,(R Z490 u106 106),(R Z490 u106 106)⟩,Z1815,Z3536,(R Z5282 u87 87)⟩,⟨⟨(R u15 Z730 15),Z6999,(R u15 Z730 15),(R u15 Z730 15)⟩,(R u112 Z2275 112),Z3833,(R (R Z5443 u102 102) u103 103)⟩,⟨⟨(R (R Z1229 u87 87) u96 96),Z7284,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2717,Z4410,(R Z5584 u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5813,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1558 32),Z7779,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u64 Z3069 64),(R Z5137 u102 102)⟩,⟨⟨(R u68 Z577 68),Z6908,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u68 Z1863 68),Z3593,Z5322⟩,⟨⟨Z938,Z7073,Z938,Z938⟩,Z2418,Z3878,(R Z5472 u106 106)⟩,⟨⟨Z1328,Z7353,Z1328,Z1328⟩,Z2753,(R Z4544 u103 103),(R Z5679 u102 102)⟩⟩,⟨⟨⟨(R u15 Z290 15),Z5856,(R u15 Z290 15),(R u15 Z290 15)⟩,(R (R Z1601 u87 87) u96 96),(R u123 Z3255 123),(R Z5171 u109 109)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z6930,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,Z2030,Z3713,(R (R Z5361 u102 102) u126 126)⟩,⟨⟨(R u68 Z1013 68),Z7181,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u57 (R u53 Z2518 53) 57),Z4175,Z5507⟩,⟨⟨Z1394,Z7435,Z1394,Z1394⟩,(R u53 Z2820 53),(R (R Z4642 u109 109) u126 126),(R (R (R Z5715 u103 103) u106 106) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5723 u103 103) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1401 32),Z7456,(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2859,(R Z4686 u126 126)⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z5863,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,(R u32 Z1607 32),(R u64 (R u32 Z3271 32) 64),Z5191⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z6937,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,(R u112 Z2076 112),Z3724,(R Z5370 u103 103)⟩,⟨⟨(R u53 Z1032 53),Z7190,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2585,(R (R Z4208 u87 87) u102 102),(R Z5529 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5758 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1471,Z7599,Z1471,Z1471⟩,(R u57 Z2916 57),(R Z4729 u126 126)⟩,⟨⟨(R u68 Z377 68),Z6715,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u65 Z1692 65),Z3413,(R (R Z5233 u87 87) u126 126)⟩,⟨⟨(R u15 Z717 15),Z6975,(R u15 Z717 15),(R u15 Z717 15)⟩,(R Z2212 u59 59),Z3789,Z5414⟩,⟨⟨Z1151,Z7239,Z1151,Z1151⟩,Z2697,Z4310,Z5558⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5791 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1518,Z7685,Z1518,Z1518⟩,(R u123 (R u121 Z3027 121) 123),(R Z5100 u126 126)⟩,⟨⟨(R Z541 u79 79),Z6890,(R Z541 u79 79),(R Z541 u79 79)⟩,(R u4 Z1831 4),Z3543,(R (R Z5291 u87 87) u109 109)⟩,⟨⟨(R u65 Z840 65),Z7013,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2318 u46 46),Z3841,(R (R Z5452 u102 102) u126 126)⟩,⟨⟨(R u57 Z1239 57),Z7298,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u53 Z2729 53),(R Z4491 u102 102),(R (R Z5659 u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5826 u109 109) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z7818,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,(R u123 Z3088 123),(R Z5152 u106 106)⟩,⟨⟨(R u68 Z589 68),Z6917,(R u68 Z589 68),(R u68 Z589 68)⟩,(R (R (R Z1919 u102 102) u103 103) u109 109),Z3671,(R Z5329 u103 103)⟩,⟨⟨(R Z969 u87 87),Z7108,(R Z969 u87 87),(R Z969 u87 87)⟩,(R (R (R Z2453 u79 79) u103 103) u109 109),Z3883,(R Z5484 u109 109)⟩,⟨⟨Z1341,Z7400,Z1341,Z1341⟩,(R u53 Z2761 53),(R (R Z4584 u106 106) u126 126),(R Z5697 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5730 u103 103) u109 109) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1424,Z7477,Z1424,Z1424⟩,(R u64 Z2879 64),Z4694⟩,⟨⟨(R u4 Z345 4),(R Z5869 u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z3279 32) 64),(R (R Z5197 u87 87) u103 103)⟩,⟨⟨(R u78 Z699 78),Z6941,(R u78 Z699 78),(R u78 Z699 78)⟩,(R u57 Z2095 57),Z3735,(R Z5381 u106 106)⟩,⟨⟨Z1076,Z7195,Z1076,Z1076⟩,(R (R Z2608 u113 113) u122 122),(R Z4236 u87 87),(R Z5533 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5766 u106 106) u109 109) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1496 u89 89) u125 125),Z7640,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u57 Z2927 57),(R (R Z5061 u87 87) u102 102)⟩,⟨⟨(R u1 Z392 1),Z6728,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1760 u102 102) u106 106),Z3462,(R (R (R Z5256 u87 87) u102 102) u126 126)⟩,⟨⟨(R u15 Z721 15),Z6982,(R u15 Z721 15),(R u15 Z721 15)⟩,Z2242,Z3803,(R Z5419 u102 102)⟩,⟨⟨Z1182,Z7252,Z1182,Z1182⟩,Z2704,Z4352,(R Z5565 u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5795 u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u78 Z1543 78),Z7724,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u123 (R u121 Z3037 121) 123),Z5111⟩,⟨⟨(R u4 Z557 4),Z6895,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u68 Z1851 68),Z3570,(R (R Z5310 u87 87) u126 126)⟩,⟨⟨Z879,Z7034,Z879,Z879⟩,Z2401,Z3866,(R Z5460 u103 103)⟩,⟨⟨Z1288,Z7304,Z1288,Z1288⟩,(R u53 Z2736 53),(R (R Z4506 u102 102) u126 126),(R (R Z5667 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5831 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u15 Z1569 15),(R u57 (R u53 Z3116 53) 57),(R Z5157 u109 109)⟩,⟨⟨(R u78 Z631 78),Z6921,(R u78 Z631 78),(R u78 Z631 78)⟩,Z1984,Z3686,(R Z5338 u126 126)⟩,⟨⟨(R u68 Z999 68),Z7134,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u112 Z2489 112),(R Z4143 u102 102),Z5499⟩,⟨⟨(R Z1367 u59 59),Z7423,(R Z1367 u59 59),(R Z1367 u59 59)⟩,(R u117 Z2783 117),Z4606,(R (R Z5703 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5748 u103 103) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1436,Z7502,Z1436,Z1436⟩,Z2901,(R Z4714 u126 126)⟩,⟨⟨(R u4 Z352 4),Z6033,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u32 Z1620 32),Z3339,(R Z5204 u87 87)⟩,⟨⟨(R u15 Z709 15),Z6951,(R u15 Z709 15),(R u15 Z709 15)⟩,(R Z2159 u46 46),Z3741,(R Z5388 u126 126)⟩,⟨⟨Z1114,Z7212,Z1114,Z1114⟩,(R Z2635 u59 59),(R (R Z4246 u87 87) u126 126),(R Z5541 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5781 u106 106) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1500,Z7657,Z1500,Z1500⟩,(R u57 Z2949 57),(R (R Z5071 u87 87) u126 126)⟩,⟨⟨(R Z461 u14 14),Z6823,(R Z461 u14 14),(R Z461 u14 14)⟩,Z1773,Z3530,(R (R Z5273 u87 87) u106 106)⟩,⟨⟨(R u15 Z725 15),Z6992,(R u15 Z725 15),(R u15 Z725 15)⟩,(R Z2267 u48 48),Z3809,(R Z5423 u109 109)⟩,⟨⟨(R u32 Z1197 32),Z7269,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2710,(R Z4362 u126 126),Z5580⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5809 u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1555 32),Z7749,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u123 (R u121 Z3041 121) 123),(R (R Z5128 u102 102) u106 106)⟩,⟨⟨(R u4 Z564 4),Z6905,(R u4 Z564 4),(R u4 Z564 4)⟩,(R u68 Z1859 68),Z3579,(R Z5317 u106 106)⟩,⟨⟨Z913,Z7068,Z913,Z913⟩,Z2415,Z3875,(R Z5469 u106 106)⟩,⟨⟨Z1305,Z7337,Z1305,Z1305⟩,(R u117 Z2744 117),(R (R Z4524 u103 103) u109 109),(R Z5676 u102 102)⟩⟩,⟨⟨⟨(R u78 Z268 78),(R (R Z5835 u109 109) u126 126),(R u78 Z268 78),(R u78 Z268 78)⟩,(R u15 Z1573 15),(R Z3183 u46 46),(R Z5163 u126 126)⟩,⟨⟨(R u78 Z681 78),Z6926,(R u78 Z681 78),(R u78 Z681 78)⟩,Z2001,Z3707,(R Z5354 u102 102)⟩,⟨⟨(R u68 Z1008 68),Z7177,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u112 Z2498 112),(R Z4160 u109 109),(R Z5504 u126 126)⟩,⟨⟨(R u123 Z1377 123),Z7431,(R u123 Z1377 123),(R u123 Z1377 123)⟩,(R u53 Z2817 53),Z4620,(R (R Z5707 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5752 u103 103) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1445 u96 96),Z7579,(R Z1445 u96 96),(R Z1445 u96 96)⟩,Z2908,(R Z4722 u126 126)⟩,⟨⟨(R u68 Z366 68),Z6305,(R u68 Z366 68),(R u68 Z366 68)⟩,(R u64 (R u32 Z1624 32) 64),Z3355,(R (R Z5220 u87 87) u126 126)⟩,⟨⟨(R u15 Z713 15),Z6962,(R u15 Z713 15),(R u15 Z713 15)⟩,Z2196,Z3778,(R (R Z5395 u109 109) u126 126)⟩,⟨⟨Z1126,Z7229,Z1126,Z1126⟩,Z2666,Z4254,(R Z5551 u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5785 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1509,Z7670,Z1509,Z1509⟩,(R u57 Z2954 57),(R Z5086 u126 126)⟩,⟨⟨Z493,Z6872,Z493,Z493⟩,(R Z1816 u103 103),Z3538,(R (R Z5283 u87 87) u126 126)⟩,⟨⟨(R u15 Z731 15),Z7002,(R u15 Z731 15),(R u15 Z731 15)⟩,(R u112 Z2285 112),Z3835,(R (R Z5444 u102 102) u106 106)⟩,⟨⟨(R (R Z1230 u87 87) u96 96),Z7290,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,(R u53 Z2721 53),(R Z4414 u126 126),Z5585⟩⟩,⟨⟨⟨Z175,(R Z5814 u126 126),Z175,Z175⟩,⟨(R u32 (R u15 Z1559 15) 32),Z7784,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,(R u64 Z3070 64),(R (R Z5138 u103 103) u106 106)⟩,⟨⟨(R u68 Z580 68),Z6910,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u68 Z1864 68),Z3594,Z5324⟩,⟨⟨Z958,Z7077,Z958,Z958⟩,(R u15 Z2419 15),Z3879,(R Z5473 u109 109)⟩,⟨⟨(R (R Z1336 u89 89) u122 122),Z7365,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R u53 Z2756 53),(R (R Z4546 u103 103) u126 126),(R (R Z5684 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u15 Z301 15),Z5859,(R u15 Z301 15),(R u15 Z301 15)⟩,(R (R Z1602 u79 79) u96 96),(R u123 Z3256 123),Z5184⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z6933,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,Z2033,Z3718,(R Z5362 u102 102)⟩,⟨⟨(R u68 Z1015 68),Z7182,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2560,Z4178,(R Z5508 u126 126)⟩,⟨⟨(R u32 Z1395 32),Z7439,(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u53 Z2821 53),(R (R Z4644 u109 109) u126 126),(R (R Z5716 u103 103) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5724 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1407 32),Z7458,(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u64 Z2876 64),(R Z4688 u126 126)⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z5864 u126 126),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z3273 32) 64),(R Z5192 u126 126)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z6938,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,(R (R Z2079 u102 102) u103 103),Z3726,(R (R Z5371 u103 103) u126 126)⟩,⟨⟨(R u53 Z1038 53),Z7191,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2598,(R (R Z4212 u87 87) u103 103),(R (R Z5530 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5759 u106 106) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1473,Z7615,Z1473,Z1473⟩,(R u57 Z2917 57),(R Z4730 u126 126)⟩,⟨⟨(R u68 Z378 68),Z6721,(R u68 Z378 68),(R u68 Z378 68)⟩,Z1712,Z3415,(R Z5234 u87 87)⟩,⟨⟨(R u15 Z718 15),Z6976,(R u15 Z718 15),(R u15 Z718 15)⟩,(R Z2215 u59 59),Z3791,(R Z5415 u126 126)⟩,⟨⟨Z1153,Z7245,Z1153,Z1153⟩,Z2698,(R Z4324 u102 102),(R Z5562 u109 109)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5792 u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1531,Z7694,Z1531,Z1531⟩,(R u123 (R u121 Z3028 121) 123),Z5101⟩,⟨⟨(R Z544 u79 79),Z6891,(R Z544 u79 79),(R Z544 u79 79)⟩,(R u4 Z1837 4),Z3563,(R Z5307 u87 87)⟩,⟨⟨(R u65 Z843 65),Z7017,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2319 u46 46),Z3854,(R Z5453 u102 102)⟩,⟨⟨(R u57 Z1242 57),Z7300,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u53 Z2731 53),(R Z4496 u102 102),(R (R (R Z5661 u102 102) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5827 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1564,Z7846,Z1564,Z1564⟩,Z3098,(R Z5153 u106 106)⟩,⟨⟨(R u68 Z592 68),Z6918,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1937,Z3675,(R Z5330 u106 106)⟩,⟨⟨(R u4 Z976 4),Z7115,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u112 (R u110 Z2481 110) 112),Z3884,(R Z5485 u109 109)⟩,⟨⟨(R Z1363 u59 59),Z7401,(R Z1363 u59 59),(R Z1363 u59 59)⟩,(R u53 Z2762 53),(R Z4586 u106 106),(R (R Z5700 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5731 u103 103) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1429,Z7480,Z1429,Z1429⟩,Z2895,(R Z4702 u126 126)⟩,⟨⟨(R u4 Z346 4),Z5870,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u32 Z1617 32),(R u64 (R u32 Z3282 32) 64),(R Z5199 u87 87)⟩,⟨⟨(R u15 Z706 15),Z6943,(R u15 Z706 15),(R u15 Z706 15)⟩,(R u57 Z2102 57),Z3737,Z5385⟩,⟨⟨Z1088,Z7196,Z1088,Z1088⟩,(R Z2609 u113 113),(R Z4238 u87 87),(R Z5538 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5767 u106 106) u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1497 u125 125),Z7647,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u57 Z2928 57),(R (R Z5063 u87 87) u106 106)⟩,⟨⟨(R u65 Z415 65),Z6761,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1762 u106 106),Z3465,(R (R Z5257 u87 87) u102 102)⟩,⟨⟨(R u15 Z722 15),Z6983,(R u15 Z722 15),(R u15 Z722 15)⟩,Z2245,Z3805,(R Z5420 u103 103)⟩,⟨⟨(R u32 Z1184 32),Z7254,(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2705,Z4353,Z5577⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5803,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1548 u96 96) u126 126),Z7730,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,(R u123 (R u121 Z3038 121) 123),Z5112⟩,⟨⟨(R u4 Z560 4),Z6898,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1853 68),Z3574,(R Z5311 u87 87)⟩,⟨⟨Z882,Z7038,Z882,Z882⟩,Z2412,Z3868,(R Z5461 u103 103)⟩,⟨⟨Z1299,Z7317,Z1299,Z1299⟩,(R u117 Z2737 117),(R Z4510 u102 102),(R (R Z5669 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5832 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,(R u15 Z1570 15),(R u57 (R u53 Z3122 53) 57),Z5160⟩,⟨⟨(R u78 Z633 78),Z6922,(R u78 Z633 78),(R u78 Z633 78)⟩,Z1986,Z3688,Z5339⟩,⟨⟨(R u68 Z1002 68),Z7142,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u112 (R u110 Z2491 110) 112),(R Z4144 u102 102),Z5500⟩,⟨⟨Z1373,Z7424,Z1373,Z1373⟩,(R u117 Z2786 117),Z4609,(R Z5704 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5749 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1441 u96 96),Z7504,(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2904,(R Z4716 u126 126)⟩,⟨⟨(R u4 Z353 4),Z6057,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u64 (R u32 Z1621 32) 64),Z3341,(R Z5205 u87 87)⟩,⟨⟨(R u15 Z710 15),Z6953,(R u15 Z710 15),(R u15 Z710 15)⟩,(R Z2161 u46 46),Z3756,Z5389⟩,⟨⟨Z1115,Z7218,Z1115,Z1115⟩,(R Z2639 u59 59),(R (R Z4248 u87 87) u126 126),(R Z5542 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5782 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1501 32),Z7664,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u57 Z2951 57),Z5074⟩,⟨⟨(R Z462 u14 14),Z6826,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1782,Z3531,(R (R Z5276 u87 87) u106 106)⟩,⟨⟨(R u15 Z728 15),Z6996,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u112 Z2273 112),Z3823,(R Z5429 u126 126)⟩,⟨⟨Z1221,Z7275,Z1221,Z1221⟩,Z2715,(R Z4364 u126 126),(R Z5582 u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5811,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z7751,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,Z3052,(R (R Z5130 u102 102) u109 109)⟩,⟨⟨(R u4 Z566 4),Z6906,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u68 Z1860 68),Z3589,Z5318⟩,⟨⟨Z916,Z7071,Z916,Z916⟩,(R u15 Z2416 15),Z3876,(R Z5470 u106 106)⟩,⟨⟨Z1310,Z7341,Z1310,Z1310⟩,(R u117 Z2745 117),(R Z4536 u103 103),(R Z5677 u102 102)⟩⟩,⟨⟨⟨(R Z277 u102 102),(R Z5836 u109 109),(R Z277 u102 102),(R Z277 u102 102)⟩,Z1592,Z3211,Z5164⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z6927,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,Z2002,Z3708,(R Z5358 u102 102)⟩,⟨⟨(R u68 Z1010 68),Z7178,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R u112 Z2505 112) u128 128),Z4167,Z5505⟩,⟨⟨Z1384,Z7432,Z1384,Z1384⟩,(R u53 Z2818 53),(R Z4632 u109 109),(R (R Z5708 u103 103) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5753 u106 106) u109 109),Z35,Z35⟩,⟨(R Z1446 u96 96),Z7588,(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R Z2909 u128 128),(R Z4724 u126 126)⟩,⟨⟨(R u68 Z367 68),Z6423,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u64 (R u32 Z1625 32) 64),Z3357,(R (R Z5225 u87 87) u106 106)⟩,⟨⟨(R u15 Z714 15),Z6968,(R u15 Z714 15),(R u15 Z714 15)⟩,Z2198,Z3780,(R Z5396 u109 109)⟩,⟨⟨Z1127,Z7232,Z1127,Z1127⟩,Z2668,Z4298,Z5555⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5786 u106 106) u126 126),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u32 Z1511 32),Z7671,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u57 Z2955 57),Z5087⟩,⟨⟨(R u15 Z512 15),Z6884,(R u15 Z512 15),(R u15 Z512 15)⟩,Z1818,Z3539,(R (R Z5286 u87 87) u109 109)⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z7006,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,(R u112 Z2287 112),Z3837,(R Z5445 u102 102)⟩,⟨⟨(R Z1231 u87 87),Z7295,(R Z1231 u87 87),(R Z1231 u87 87)⟩,(R u53 Z2722 53),Z4418,(R Z5586 u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5815,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1560 32),Z7797,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u64 Z3071 64),(R Z5139 u103 103)⟩,⟨⟨(R u68 Z581 68),Z6911,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u53 Z1874 53),Z3595,(R Z5325 u126 126)⟩,⟨⟨(R Z964 u87 87),Z7079,(R Z964 u87 87),(R Z964 u87 87)⟩,(R u15 Z2420 15),Z3880,Z5477⟩,⟨⟨(R (R Z1337 u89 89) u122 122),Z7367,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R u53 Z2758 53),(R (R Z4548 u103 103) u126 126),(R (R (R Z5685 u102 102) u109 109) u126 126)⟩⟩,⟨⟨⟨(R (R Z328 u79 79) u87 87),(R Z5860 u126 126),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z3261 u125 125) u128 128),(R Z5188 u126 126)⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z6934,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,(R Z2052 u48 48),Z3719,(R Z5364 u103 103)⟩,⟨⟨(R u68 Z1016 68),Z7183,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2576,Z4180,(R (R Z5521 u102 102) u103 103)⟩,⟨⟨Z1398,Z7441,Z1398,Z1398⟩,(R u53 Z2822 53),(R Z4648 u109 109),(R (R Z5717 u103 103) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5728 u103 103) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1422,Z7465,Z1422,Z1422⟩,(R u64 Z2877 64),Z4690⟩,⟨⟨(R u4 Z335 4),(R Z5866 u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u64 (R u32 Z1613 32) 64),(R u64 Z3275 64),(R Z5193 u87 87)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z6939,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,(R u57 Z2086 57),Z3729,(R (R Z5374 u106 106) u109 109)⟩,⟨⟨(R u117 Z1058 117),Z7192,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2599,(R Z4220 u87 87),(R Z5531 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5764 u106 106) u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1475,Z7633,Z1475,Z1475⟩,(R u57 Z2918 57),(R Z4731 u126 126)⟩,⟨⟨(R u68 Z379 68),Z6723,(R u68 Z379 68),(R u68 Z379 68)⟩,Z1729,Z3417,(R (R (R Z5248 u87 87) u102 102) u106 106)⟩,⟨⟨(R u15 Z719 15),Z6979,(R u15 Z719 15),(R u15 Z719 15)⟩,Z2224,Z3792,Z5416⟩,⟨⟨Z1154,Z7248,Z1154,Z1154⟩,Z2699,Z4336,(R Z5563 u109 109)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5793 u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u78 Z1532 78),Z7702,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u123 (R u121 Z3029 121) 123),(R Z5105 u106 106)⟩,⟨⟨(R Z545 u79 79),Z6892,(R Z545 u79 79),(R Z545 u79 79)⟩,(R u4 Z1838 4),Z3566,(R (R Z5308 u87 87) u126 126)⟩,⟨⟨(R u65 Z849 65),Z7025,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2320 u46 46),Z3858,(R Z5455 u103 103)⟩,⟨⟨(R u57 Z1248 57),Z7301,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u53 Z2732 53),(R Z4498 u102 102),(R (R Z5662 u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5828 u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u15 Z1565 15),(R (R Z3104 u122 122) u128 128),(R Z5154 u106 106)⟩,⟨⟨Z599,Z6919,Z599,Z599⟩,(R Z1945 u46 46),Z3683,Z5331⟩,⟨⟨(R u4 Z980 4),Z7123,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u112 (R u110 Z2482 110) 112),Z3885,(R (R Z5486 u109 109) u126 126)⟩,⟨⟨(R Z1364 u59 59),Z7408,(R Z1364 u59 59),(R Z1364 u59 59)⟩,(R u53 Z2763 53),(R Z4588 u106 106),(R Z5701 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5745 u103 103) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1430,Z7492,Z1430,Z1430⟩,Z2897,(R Z4704 u126 126)⟩,⟨⟨(R u4 Z347 4),(R Z5871 u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u32 Z1618 32),Z3331,(R (R Z5200 u87 87) u109 109)⟩,⟨⟨(R u15 Z707 15),Z6944,(R u15 Z707 15),(R u15 Z707 15)⟩,Z2151,Z3738,Z5386⟩,⟨⟨Z1098,Z7197,Z1098,Z1098⟩,(R (R Z2611 u113 113) u122 122),(R Z4242 u87 87),(R Z5539 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5778 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1498 u89 89) u125 125),Z7649,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R (R u57 Z2929 57) u59 59),(R (R Z5065 u87 87) u109 109)⟩,⟨⟨(R u65 Z424 65),Z6781,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1764 u102 102) u106 106),Z3467,(R (R (R Z5266 u87 87) u103 103) u126 126)⟩,⟨⟨(R u15 Z723 15),Z6986,(R u15 Z723 15),(R u15 Z723 15)⟩,Z2246,Z3806,(R Z5421 u106 106)⟩,⟨⟨(R u32 Z1190 32),Z7260,(R u32 Z1190 32),(R u32 Z1190 32)⟩,Z2706,Z4355,Z5578⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5807,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1553,Z7738,Z1553,Z1553⟩,(R u123 (R u121 Z3039 121) 123),(R Z5113 u126 126)⟩,⟨⟨(R u4 Z561 4),Z6901,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u68 Z1854 68),Z3575,(R (R Z5312 u87 87) u126 126)⟩,⟨⟨Z908,Z7050,Z908,Z908⟩,Z2413,Z3873,(R (R Z5462 u103 103) u126 126)⟩,⟨⟨Z1300,Z7333,Z1300,Z1300⟩,(R u117 Z2740 117),(R Z4512 u102 102),(R (R (R Z5670 u102 102) u106 106) u126 126)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z5833 u109 109) u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,Z1571,(R u57 (R u53 Z3123 53) 57),Z5161⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z6923,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,Z1995,Z3690,(R (R Z5352 u102 102) u103 103)⟩,⟨⟨(R u68 Z1004 68),Z7173,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u112 (R u110 Z2493 110) 112),(R Z4148 u103 103),(R Z5501 u126 126)⟩,⟨⟨(R u123 Z1374 123),Z7425,(R u123 Z1374 123),(R u123 Z1374 123)⟩,Z2806,(R Z4614 u126 126),(R (R Z5705 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5750 u103 103) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1442 u96 96),Z7528,(R Z1442 u96 96),(R Z1442 u96 96)⟩,(R Z2906 u128 128),Z4718⟩,⟨⟨(R u68 Z361 68),Z6221,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u64 (R u32 Z1622 32) 64),Z3351,(R (R Z5214 u87 87) u109 109)⟩,⟨⟨(R u15 Z711 15),Z6956,(R u15 Z711 15),(R u15 Z711 15)⟩,Z2189,Z3763,(R Z5392 u109 109)⟩,⟨⟨Z1123,Z7222,Z1123,Z1123⟩,Z2649,(R Z4250 u87 87),(R Z5547 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5783 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1502 32),Z7665,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u57 Z2952 57),Z5079⟩,⟨⟨(R u78 Z478 78),Z6827,(R u78 Z478 78),(R u78 Z478 78)⟩,(R Z1814 u103 103),Z3534,(R Z5281 u87 87)⟩,⟨⟨(R u15 Z729 15),Z6998,(R u15 Z729 15),(R u15 Z729 15)⟩,(R u112 Z2274 112),Z3830,Z5430⟩,⟨⟨Z1224,Z7280,Z1224,Z1224⟩,Z2716,Z4366,Z5583⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5812 u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1557 32),Z7760,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u64 Z3065 64),(R Z5134 u102 102)⟩,⟨⟨(R u68 Z574 68),Z6907,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u68 Z1862 68),Z3591,(R Z5319 u109 109)⟩,⟨⟨Z935,Z7072,Z935,Z935⟩,(R u15 Z2417 15),Z3877,(R (R Z5471 u106 106) u126 126)⟩,⟨⟨Z1311,Z7350,Z1311,Z1311⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4538 u103 103),(R (R Z5678 u102 102) u126 126)⟩⟩,⟨⟨⟨Z281,(R (R Z5837 u109 109) u126 126),Z281,Z281⟩,(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z3237 u59 59),(R Z5169 u109 109)⟩,⟨⟨(R u78 Z683 78),Z6929,(R u78 Z683 78),(R u78 Z683 78)⟩,Z2003,Z3710,(R Z5359 u102 102)⟩,⟨⟨(R u68 Z1012 68),Z7179,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u57 (R u53 Z2512 53) 57),Z4172,(R Z5506 u126 126)⟩,⟨⟨(R Z1388 u89 89),Z7434,(R Z1388 u89 89),(R Z1388 u89 89)⟩,(R u53 Z2819 53),(R Z4634 u109 109),(R (R Z5713 u103 103) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5756 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1469,Z7597,Z1469,Z1469⟩,(R Z2910 u128 128),Z4726⟩,⟨⟨(R u68 Z372 68),Z6493,(R u68 Z372 68),(R u68 Z372 68)⟩,(R u64 (R u32 Z1626 32) 64),Z3373,(R Z5231 u87 87)⟩,⟨⟨(R u15 Z715 15),Z6973,(R u15 Z715 15),(R u15 Z715 15)⟩,Z2207,Z3786,Z5409⟩,⟨⟨Z1128,Z7235,Z1128,Z1128⟩,Z2692,Z4302,Z5556⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5787 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1513 32),Z7675,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u57 Z2956 57),(R Z5094 u109 109)⟩,⟨⟨Z517,Z6885,Z517,Z517⟩,(R u4 Z1825 4),Z3540,(R (R Z5288 u87 87) u109 109)⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z7009,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,(R Z2292 u106 106),Z3839,(R Z5449 u102 102)⟩,⟨⟨(R (R Z1232 u87 87) u96 96),Z7296,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,(R u53 Z2724 53),(R (R Z4472 u102 102) u103 103),(R (R (R Z5653 u102 102) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5816 u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z7800,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,Z3072,(R Z5144 u103 103)⟩,⟨⟨(R u68 Z586 68),Z6912,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u53 Z1879 53),Z3596,Z5326⟩,⟨⟨(R Z966 u87 87),Z7083,(R Z966 u87 87),(R Z966 u87 87)⟩,(R u15 Z2421 15),Z3881,Z5478⟩,⟨⟨(R (R Z1338 u89 89) u122 122),Z7386,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,(R u53 Z2759 53),(R Z4552 u103 103),(R (R Z5686 u102 102) u109 109)⟩⟩,⟨⟨⟨(R (R Z329 u79 79) u103 103),Z5861,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,(R (R (R Z1604 u79 79) u87 87) u96 96),(R u64 (R u32 Z3268 32) 64),Z5189⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z6935,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,(R Z2056 u48 48),Z3721,(R Z5368 u103 103)⟩,⟨⟨Z1023,Z7185,Z1023,Z1023⟩,Z2581,(R Z4182 u126 126),(R (R Z5522 u102 102) u106 106)⟩,⟨⟨(R u32 Z1399 32),Z7444,(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u117 Z2833 117),Z4679,(R Z5721 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15417 ok15417)
