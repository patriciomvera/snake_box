import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s33934 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 999880487445331988) (lf 90117)) (node (lf 55528894275619) (lf 138547391594616) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834057990211) (lf 9371864823832450269238) (lf 47834057990211) (lf 47834057990211)) (node (lf 1013431976714698912) (lf 1022435872735952918) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9597722763) (lf 3490139) (lf 1044956069896192022) (lf 9597722763)) (node (lf 11409850508) (lf 1035940071326973980) (lf 11409850508) (lf 11409850508)) (node (lf 121510062301325) (lf 9371909862027747311674) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859755) (lf 1022435875420307518) (lf 1859755) (lf 1859755))) (node (node (lf 46731190542357) (lf 100064618266652) (lf 8191201133424225517600) (lf 46731190542357)) (node (lf 134702591025317) (lf 7527109347266800336942) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308436063486623812) (lf 8486484171881704013902) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549861) (lf 6789122472035066576908) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944730714125) (lf 1035930177802911802) (lf 999913472794427440) (lf 15944730714125)) (node (lf 68723570810909) (lf 8264979113515059462196) (lf 68723570810909) (lf 68723570810909)) (node (lf 123160135155916) (lf 9371972930014716657754) (lf 123160135155916) (lf 123160135155916)) (node (lf 3162371) (lf 990893082621181966) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3473723) (lf 990896381558767636) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1008901980485435420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 9371909859828724056118) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280612) (lf 1022431475360464928) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 918813498284261508) (lf 3506533) (lf 936833390257504282) (lf 918813498284261508)) (node (lf 855780147877691534) (lf 126450682986524) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644899552838074382) (lf 9298194943326812946490) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958063) (lf 1022435876628267088) (lf 1958063) (lf 1958063))) (node (node (lf 14429659287) (lf 95666437783598) (lf 990910676015448096) (lf 14429659287)) (node (lf 34638307680279) (lf 9371864819434403758126) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610110881991) (lf 981902372551442516) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 990893082486964236) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805764239) (lf 113257751363591) (lf 999920075904106552) (lf 10805764239)) (node (lf 1432213954964668462) (lf 8043708256622689763380) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 12913153249393756520526) (lf 9298194966416557129828) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3244301) (lf 999920073085534222) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3440973) (lf 990876590483390486) (lf 188423)) (node (lf 3288670247) (lf 98964099989532) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 1135007169977974838) (lf 14564335817) (lf 14564335817)) (node (lf 131407143297191) (lf 1022424878693253158) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731789) (lf 3482023) (lf 990910675612794906) (lf 2214731789)) (node (lf 3959873587) (lf 1035951066443415580) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412365) (lf 8043744298613848326220) (lf 53331750412365) (lf 53331750412365)) (node (lf 974931) (lf 8190993956846249820172) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 1135006071204577332) (lf 6936804525309719674918) (lf 10268893333)) (node (lf 66524279119897) (lf 9298122879135705120814) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426865689) (lf 1144039658134208596) (lf 66526426865689) (lf 66526426865689)) (node (lf 1024123) (lf 6124985643284297842702) (lf 1024123) (lf 1024123))) (node (node (lf 855771900466610318) (lf 138547525812308) (lf 999920076306759742) (lf 855771900466610318)) (node (lf 17114325175) (lf 9298122882434240004148) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 1022425976460066828) (lf 14967070927) (lf 14967070927)) (node (lf 3293463) (lf 990876590349172756) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646727) (lf 3490133) (lf 936831191234248726) (lf 1646727)) (node (lf 1400875) (lf 927843783054671900) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 927843785873408058) (lf 13893197963) (lf 13893197963)) (node (lf 909421) (lf 1022425979412856888) (lf 909421) (lf 909421))) (node (node (lf 1812127763) (lf 3375485) (lf 846764694902800416) (lf 1812127763)) (node (lf 33538930286629) (lf 7527082325669036064814) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101206729) (lf 1135019264605880396) (lf 15101206729) (lf 15101206729)) (node (lf 2056371) (lf 6124994649384040972300) (lf 2056371) (lf 2056371))) (node (node (lf 50031738724379) (lf 1135007170581987382) (lf 999920074696146982) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 9298194936729743179822) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825607806998102042) (lf 9371954913417183887446) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800639) (lf 720654008926339086) (lf 8523800639) (lf 8523800639))) (node (node (lf 15100813465) (lf 123153356161031) (lf 15100813465) (lf 15100813465)) (node (lf 13624713411) (lf 1035926878395613236) (lf 13624713411) (lf 13624713411)) (node (lf 6510288929) (lf 1022407285298987028) (lf 6510288929) (lf 6510288929)) (node (lf 3260709) (lf 7231862348601457147924) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286731) (lf 3359031) (lf 990893083023835156) (lf 286731)) (node (lf 88255274414891845003001860) (lf 139646903238776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 9298086854736732602422) (lf 127008023060679) (lf 127008023060679)) (node (lf 827491) (lf 124804904910874) (lf 827491) (lf 827491))) (node (node (lf 10403045515) (lf 3277151) (lf 6936696432321592819738) (lf 10403045515)) (node (lf 1433647) (lf 113255335444508) (lf 1433647) (lf 1433647)) (node (lf 990906280989769868) (lf 9298140900131284402234) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315693645) (lf 1044959920871243838) (lf 7315693645) (lf 7315693645))) (node (node (lf 83572884127876) (lf 123154362794012) (lf 8191210140623480274976) (lf 83572884127876)) (node (lf 6936804533563976614036) (lf 8264979110216524578862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308436063486509076) (lf 1008919574282502222) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023543) (lf 7969714092754625363980) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477269) (lf 1135009369605242938) (lf 127558113624112) (lf 33537319477269)) (node (lf 12685107381) (lf 9297996781644673400884) (lf 12685107381) (lf 12685107381)) (node (lf 138553499295948) (lf 1135026961187274842) (lf 138553499295948) (lf 138553499295948)) (node (lf 3416479) (lf 7674701296663068655630) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3350935) (lf 8560172037099036901396) (lf 1597587)) (node (lf 127005875314855) (lf 1135002771930857500) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286981) (lf 9371927874227233570870) (lf 5973286981) (lf 5973286981)) (node (lf 1099005867797004484) (lf 138003474546720) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 9961593105863934074886) (lf 3424615) (lf 990893083426488346) (lf 9961593105863934074886)) (node (lf 1071961176664227982) (lf 981902372551442460) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858267791) (lf 9372080998813587701818) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718415) (lf 124809335472216) (lf 17114718415) (lf 17114718415))) (node (node (lf 7896026202252887867526) (lf 1135002772669693998) (lf 6789149506826970382372) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 8265069182209072152622) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 1144031961552699476) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 990895281510252556) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966595727) (lf 1144027563976278094) (lf 7969885255928744820796) (lf 14966595727)) (node (lf 17114325179) (lf 9371873829932193398836) (lf 17114325179) (lf 17114325179)) (node (lf 123710025195727) (lf 1135033558257041510) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260687) (lf 7010438369321756573716) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3440975) (lf 6789122477532624715798) (lf 1237127)) (node (lf 3825541157) (lf 918834384642424860) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 7896125300132025040954) (lf 5302231115) (lf 5302231115)) (node (lf 9076870067985174806694) (lf 138003474595878) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 3473779) (lf 738678303040503840) (lf 5436088337)) (node (lf 12282405043) (lf 1035953265466703900) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632502259728) (lf 9371909871923351961676) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 679987) (lf 6051198665889813790732) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 927841587856785462) (lf 990895283255083046) (lf 10805780629)) (node (lf 12416639157) (lf 8486484154289517969454) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509721) (lf 138546787582036) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072827) (lf 990873291411587086) (lf 2072827) (lf 2072827))) (node (node (lf 999903581619536014) (lf 1135024762768031830) (lf 8191291225207982391364) (lf 999903581619536014)) (node (lf 12819308705) (lf 8486484157588052852788) (lf 12819308705) (lf 12819308705)) (node (lf 17114587351) (lf 1022439170599796748) (lf 17114587351) (lf 17114587351)) (node (lf 3277083) (lf 720657307461222420) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253521) (lf 3424599) (lf 990893083158052886) (lf 1253521)) (node (lf 1400995) (lf 1008908577555300380) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 981886979388637242) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 138003474743352) (lf 892971) (lf 892971))) (node (node (lf 10403094675) (lf 3473789) (lf 972865486348222496) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 8043591159733843034158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 981897974504915022) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 5903651734897633214476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404368996933625331722) (lf 927843783054671877) (lf 1044936275599491120) (lf 10404368996933625331722)) (node (lf 105016045559963) (lf 9372080992216517935150) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733373595) (lf 9298194958719975735382) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204310257855) (lf 7969714093854136991758) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15100813465) (lf 1144037459580928096) (lf 15100813465) (lf 15100813465)) (node (lf 8338874188302428700867) (lf 1144013269855305780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212113) (lf 1022420479438716948) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408175) (lf 6936723450620822208532) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 7305757411287486660628) (lf 1138821)) (node (lf 12148088997) (lf 810743593928343580) (lf 12148088997) (lf 12148088997)) (node (lf 127008023109831) (lf 100063611879478) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876195) (lf 124809334964250) (lf 1876195) (lf 1876195))) (node (node (lf 13624369291) (lf 3375457) (lf 990879889286758426) (lf 13624369291)) (node (lf 34637904994319) (lf 1026933971449659420) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784583) (lf 1008908579166224442) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927759) (lf 972885279906660420) (lf 7449927759) (lf 7449927759))) (node (node (lf 1237015) (lf 139646432673797) (lf 990899680899006496) (lf 1237015)) (node (lf 9002857884217955877012) (lf 9297996778346138517550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775720983) (lf 9298185947122674466894) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 6936723446222775697420) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478020867438799962132) (lf 112159112495180) (lf 990896383974686776) (lf 10478020867438799962132)) (node (lf 16980091061) (lf 8043699249423435006004) (lf 16980091061) (lf 16980091061)) (node (lf 69825498701915) (lf 9298185957018279116896) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178761) (lf 7305793436785970806798) (lf 3178761) (lf 3178761)))) (node (node (node (lf 172037) (lf 3260741) (lf 7969930269934786052116) (lf 172037)) (node (lf 127005875364007) (lf 918833285130780700) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159881) (lf 9298167919530025418806) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 1022420480512458788) (lf 1892455) (lf 1892455))) (node (node (lf 13892706443) (lf 3309929) (lf 990895282449776666) (lf 13892706443)) (node (lf 167129056133136) (lf 1135024762163740700) (lf 167129056133136) (lf 167129056133136)) (node (lf 122609439662223) (lf 9298086866831360507980) (lf 122609439662223) (lf 122609439662223)) (node (lf 15973810384) (lf 999917872787210328) (lf 15973810384) (lf 15973810384))) (node (node (lf 3825410071) (lf 1144009971924451374) (lf 8191210142822503530532) (lf 3825410071)) (node (lf 9076653869361651925158) (lf 963865983540953134) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 1144034160575987796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147449) (lf 990896381021896716) (lf 8121147449) (lf 8121147449))) (node (node (lf 14966546583) (lf 123151745449991) (lf 8191327249606954909756) (lf 14966546583)) (node (lf 1564847) (lf 1026919677798547508) (lf 1564847) (lf 1564847)) (node (lf 140202833862871) (lf 1022395190134030348) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195157) (lf 5903651739295679725588) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598033) (lf 3211601) (lf 990879889018322966) (lf 598033)) (node (lf 7046897705) (lf 981884780365135900) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 9298077849736501100602) (lf 6107521091) (lf 6107521091)) (node (lf 66527500738601) (lf 124807857881136) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14026940559) (lf 3408249) (lf 747685502295261216) (lf 14026940559)) (node (lf 12550856883) (lf 126451891093532) (lf 12550856883) (lf 12550856883)) (node (lf 14027448525) (lf 1008918474770874444) (lf 14027448525) (lf 14027448525)) (node (lf 2007267) (lf 6936642381429482881036) (lf 2007267) (lf 2007267))) (node (node (lf 14563942553) (lf 981884783385329718) (lf 7674701309857208188966) (lf 14563942553)) (node (lf 12416622745) (lf 8412724199592309817390) (lf 12416622745) (lf 12416622745)) (node (lf 119311374549144) (lf 8412697199984778100822) (lf 119311374549144) (lf 119311374549144)) (node (lf 2072701) (lf 675618012652552206) (lf 2072701) (lf 2072701))) (node (node (lf 53328528777233) (lf 1035947770123173978) (lf 8191327255104513048646) (lf 53328528777233)) (node (lf 104466222612640) (lf 8412724202890844700724) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332690018385) (lf 1022420479036063758) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178785) (lf 7231844334202947633172) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646745) (lf 3211609) (lf 990895282181341206) (lf 1646745)) (node (lf 12550791339) (lf 1135009369000722460) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386380) (lf 1135009369000935482) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811083) (lf 1022425979681292348) (lf 811083) (lf 811083))) (node (node (lf 12013723795) (lf 3383707) (lf 7969822190140798730272) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 810743598491795502) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107619411) (lf 1144027563506171982) (lf 6107619411) (lf 6107619411)) (node (lf 8121131093) (lf 6936669403027247153164) (lf 8121131093) (lf 8121131093))) (node (node (lf 14698111115) (lf 963872583899070522) (lf 891817184522125360) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 8486322028001467220020) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 9372081014206750490710) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1148555359906676926) (lf 7305658328797149446158) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3422904355) (lf 1135032459349426276) (lf 3422904355) (lf 3422904355)) (node (lf 97926681079912863791333380) (lf 8486340043499488362550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025113761) (lf 120956211978260) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178801) (lf 828743699055116308) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3309881) (lf 8191201126827155750932) (lf 1138823)) (node (lf 1368103) (lf 927837185984806940) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 8265105215404137693238) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1876069) (lf 1022418281220735008) (lf 1876069) (lf 1876069))) (node (node (lf 9887580933094851559428) (lf 3375461) (lf 6936723453919357091866) (lf 9887580933094851559428)) (node (lf 91277957943850287122169870) (lf 117653516222492) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232104501263) (lf 1026922977675739194) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449731119) (lf 1022435875957178438) (lf 7449731119) (lf 7449731119))) (node (node (lf 10256777044238889312262) (lf 810743599364210734) (lf 8191246169420499304480) (lf 10256777044238889312262)) (node (lf 31339772796951) (lf 8043699246124900122670) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151126) (lf 9371981930616901648462) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 882782497342357516) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797015) (lf 1144026464464650316) (lf 8191246182614638837816) (lf 10805797015)) (node (lf 34638576148527) (lf 9298077846437966217268) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938767) (lf 9371981940512506298464) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293449) (lf 990906276760911886) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1220741) (lf 3227975) (lf 8191327227616722354196) (lf 1220741)) (node (lf 8486322024707362447494) (lf 981883680853491740) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638012103) (lf 9371972910223507357750) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798886) (lf 1044959919126413348) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1140973581) (lf 3457387) (lf 7674737332057157451802) (lf 1140973581)) (node (lf 3691421747) (lf 119854821228572) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092566125297806) (lf 1035940071327039564) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1900752) (lf 5903597691702104670220) (lf 1900752) (lf 1900752))) (node (node (lf 5972893717) (lf 1026919680013271092) (lf 846767993437683750) (lf 5972893717)) (node (lf 9076653868811560468630) (lf 1135002771931168814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 1135030259721961556) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121032761) (lf 8191291194421656813580) (lf 8121032761) (lf 8121032761))) (node (node (lf 12819030159) (lf 8926462036) (lf 7969930293024530235454) (lf 12819030159)) (node (lf 12819325111) (lf 1144013269855010868) (lf 12819325111) (lf 12819325111)) (node (lf 122610245099727) (lf 1022405085738827788) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162391) (lf 6936669407425293664276) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79791760605869320014184452) (lf 3375445) (lf 990883187553255446) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 100063611633692) (lf 12416524453) (lf 12416524453)) (node (lf 14698520779) (lf 8043708259921224646714) (lf 14698520779) (lf 14698520779)) (node (lf 15638257833) (lf 16846127152) (lf 15638257833) (lf 15638257833))) (node (node (lf 936836693155233932) (lf 3506553) (lf 7969741125347505913888) (lf 936836693155233932)) (node (lf 12550824083) (lf 139646433427484) (lf 12550824083) (lf 12550824083)) (node (lf 14027448465) (lf 9371972922318135263308) (lf 14027448465) (lf 14027448465)) (node (lf 2023635) (lf 990873291277369356) (lf 2023635) (lf 2023635))) (node (node (lf 32437539397651) (lf 1035927978779656246) (lf 8560145025396877279270) (lf 32437539397651)) (node (lf 34638710399003) (lf 1026916380605972526) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844703002698) (lf 8412724221582542372950) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 139105000128700) (lf 693632411162066958) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1297089471455658000) (lf 1144034161046044762) (lf 999920077514719312) (lf 1297089471455658000)) (node (lf 1597507) (lf 9371954894725486215220) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 124809334865934) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293473) (lf 8191075026037589147668) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1006739467) (lf 3359067) (lf 990906277297782806) (lf 1006739467)) (node (lf 11476967565) (lf 963882476215304220) (lf 11476967565) (lf 11476967565)) (node (lf 114912724082829) (lf 8412679170193105797178) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 138003474776124) (lf 1958115) (lf 1958115))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7231970441589584003104) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 8264961095818015064110) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569923) (lf 963883578008715342) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 8191048000041778364428) (lf 8389566517) (lf 8389566517))) (node (node (lf 981886983751221386) (lf 1008908580038639674) (lf 999906875724562480) (lf 981886983751221386)) (node (lf 1548349) (lf 7527109350565335220276) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 9298167939321234718810) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523817057) (lf 936826793187737614) (lf 8523817057) (lf 8523817057))) (node (node (lf 11476983971) (lf 1135033558861054054) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 7896125297933001785398) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709622460577) (lf 124804636475414) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326257) (lf 891794094777827348) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 7010591491709087449108) (lf 155653)) (node (lf 55528894308389) (lf 138546787581959) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 927841584434233398) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013431976446263456) (lf 124809334931478) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 10403029131) (lf 3539291) (lf 6125039693076896153626) (lf 10403029131)) (node (lf 12617859212) (lf 112158239719452) (lf 12617859212) (lf 12617859212)) (node (lf 121509793800333) (lf 8265123232001670463546) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 120959030550590) (lf 1663147) (lf 1663147))) (node (node (lf 46732801187861) (lf 102258473926661) (lf 7231979448788838760480) (lf 46732801187861)) (node (lf 134702591025301) (lf 7600896323561772761134) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308436063486623764) (lf 981897976518230094) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549813) (lf 6936696424625011425292) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537051025429) (lf 1035930177937129530) (lf 120960775290928) (lf 33537051025429)) (node (lf 12685107381) (lf 8412553066105004310580) (lf 12685107381) (lf 12685107381)) (node (lf 138553499295962) (lf 1035947769116541018) (lf 138553499295962) (lf 138553499295962)) (node (lf 3195139) (lf 7010609502809062080526) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3506491) (lf 8191210134026410508308) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 1026916379263352860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 8265123229802647207990) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076771388835266596) (lf 1022435873407041568) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1171471) (lf 3539301) (lf 120956614213658) (lf 1171471)) (node (lf 1071961176664260774) (lf 8053751836) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912858300615) (lf 9371981919621785370682) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718439) (lf 124809335406672) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282159251) (lf 981880385338818606) (lf 8191327234213792120864) (lf 12282159251)) (node (lf 30239992635415) (lf 927837186387722286) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653084887) (lf 1008923970718318676) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783927) (lf 7010609501709550452748) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819112087) (lf 113258758340686) (lf 1044956072177893432) (lf 12819112087)) (node (lf 12819325111) (lf 8265069185507607035956) (lf 12819325111) (lf 12819325111)) (node (lf 12913288357932669026390) (lf 1135032458745413732) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3260685) (lf 1044956069359321102) (lf 3260685) (lf 3260685)))) (node (node (node (lf 319495) (lf 3457357) (lf 6051252714582900473878) (lf 319495)) (node (lf 3825541159) (lf 1135006070465789980) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 1144014369366933558) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394310) (lf 1022425978204897318) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288473613) (lf 3359091) (lf 8191327230915257237530) (lf 3288473613)) (node (lf 3691405347) (lf 123153356161052) (lf 3691405347) (lf 3691405347)) (node (lf 44535523155985) (lf 8265105227498765598796) (lf 44535523155985) (lf 44535523155985)) (node (lf 974899) (lf 5534689831825006821388) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 1144013270325116980) (lf 7231952430489609371686) (lf 10805780631)) (node (lf 11511025036863824265240) (lf 9371909855430677545006) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103971162662587912732344344) (lf 126451891093588) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040507) (lf 666610813397794830) (lf 1040507) (lf 1040507))) (node (node (lf 999887088542466190) (lf 139646903238740) (lf 7674737355146901635140) (lf 999887088542466190)) (node (lf 17114325167) (lf 9371909858729212428340) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 1022431474018287628) (lf 17114587355) (lf 17114587355)) (node (lf 3326231) (lf 8191048004439824875540) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253509) (lf 3539285) (lf 120956345778198) (lf 1253509)) (node (lf 3959808043) (lf 102260219002908) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 9298086856935755857978) (lf 14698504387) (lf 14698504387)) (node (lf 893027) (lf 120958627897400) (lf 893027) (lf 893027))) (node (node (lf 3422740499) (lf 3391869) (lf 882793492458635296) (lf 3422740499)) (node (lf 33538930286613) (lf 7600869301964008489006) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101206673) (lf 1144026463994839116) (lf 15101206673) (lf 15101206673)) (node (lf 1859795) (lf 675616913140924428) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707987) (lf 1135007170716205110) (lf 1044956070969933862) (lf 50031738707987)) (node (lf 94905178124558541550600218) (lf 9371981913024715604014) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610379350227) (lf 1026938370838528086) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523735135) (lf 7231844330904412749838) (lf 8523735135) (lf 8523735135))) (node (node (lf 1319057) (lf 123154362990688) (lf 1319057) (lf 1319057)) (node (lf 14161584323) (lf 9298194940028278063156) (lf 14161584323) (lf 14161584323)) (node (lf 6510223393) (lf 124804502257684) (lf 6510223393) (lf 6510223393)) (node (lf 3309861) (lf 990882087907393556) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 8191183112428646236180) (lf 548875)) (node (lf 10773348927599102173188) (lf 139647037456504) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 118211393151171) (lf 9371873831031705026614) (lf 118211393151171) (lf 118211393151171)) (node (lf 843875) (lf 1022420479841370138) (lf 843875) (lf 843875))) (node (node (lf 11476787339) (lf 3293535) (lf 7010483408616565243930) (lf 11476787339)) (node (lf 26941189349415) (lf 963883575726948380) (lf 26941189349415) (lf 26941189349415)) (node (lf 990904631520952460) (lf 9371927876426256826426) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389501005) (lf 1022425980218163268) (lf 8389501005) (lf 8389501005))) (node (node (lf 810731505810817156) (lf 9060679708) (lf 7305793446681575456800) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 8412553062806469427246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 9298167932724164952142) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 990879888347234316) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537319477261) (lf 1135009369739460666) (lf 7010609525898806263864) (lf 33537319477261)) (node (lf 139100906021045) (lf 9371783757939645825076) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826911) (lf 1144034160576233562) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 7969849201842958352398) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3547567) (lf 7674737328758622568468) (lf 1597603)) (node (lf 100617059360931) (lf 1144009971319816220) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047028805) (lf 8412724203990356328502) (lf 7047028805) (lf 7047028805)) (node (lf 1099005867797004452) (lf 999887084851019808) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 11745239183) (lf 3457383) (lf 7010609509406131847194) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 1008923970718318620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131406606508239) (lf 7896134317226884448332) (lf 131406606508239) (lf 131406606508239)) (node (lf 17114718383) (lf 138003475005528) (lf 17114718383) (lf 17114718383))) (node (node (lf 1253401) (lf 1144009971319816197) (lf 120957285302308) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 927837188803641390) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 1008926169741606996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050110474928310) (lf 8191201122429109239820) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14966841505) (lf 1144027564110495822) (lf 8191246184813662093372) (lf 14966841505)) (node (lf 12819292335) (lf 963869282075836468) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862875) (lf 1144040757646000230) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293455) (lf 7969669061156398088212) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3457359) (lf 7010483406417541988374) (lf 1368199)) (node (lf 7046766629) (lf 927841584031383580) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 8265060181606887161914) (lf 6107537483) (lf 6107537483)) (node (lf 1908841) (lf 1044959919260631078) (lf 1908841) (lf 1908841))) (node (node (lf 5436219409) (lf 3506547) (lf 6789140497428692369440) (lf 5436219409)) (node (lf 12550840499) (lf 125352379449372) (lf 12550840499) (lf 12550840499)) (node (lf 12396644407632368042000) (lf 9298140910026889052236) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 111830139851395718072385586) (lf 6124985642184786214924) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393365) (lf 100064484294710) (lf 8191201136722760400934) (lf 12416393365)) (node (lf 12416639145) (lf 981880384332185646) (lf 12416639145) (lf 12416639145)) (node (lf 123159866687688) (lf 139646433427540) (lf 123159866687688) (lf 123159866687688)) (node (lf 2089211) (lf 8191020979543525720078) (lf 2089211) (lf 2089211))) (node (node (lf 999903581216882830) (lf 1135024762902249558) (lf 999920076709412932) (lf 999903581216882830)) (node (lf 12685090977) (lf 981883682867068980) (lf 12685090977) (lf 12685090977)) (node (lf 17114587343) (lf 1022405085873045518) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 6789122476433113088020) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1384593) (lf 3473751) (lf 7010609507207108591638) (lf 1384593)) (node (lf 1532075) (lf 1026922976333217820) (lf 1532075) (lf 1532075)) (node (lf 12249124497688531386436) (lf 1008908577555513402) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909411) (lf 1044959920468590648) (lf 909411) (lf 909411))) (node (node (lf 12013707411) (lf 3506557) (lf 120957016866848) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 8264952088618760306734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107603027) (lf 1008919572671791182) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 6125012663782550487052) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 927843783054671879) (lf 855787287454646320) (lf 12550627475)) (node (lf 103916399583387) (lf 7600878312461798129716) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066907) (lf 9371981935014948159574) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148555360443678942) (lf 990879888481452046) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1335331) (lf 1144037459715145824) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 9372080995515052818484) (lf 1613893) (lf 1613893)) (node (lf 123710025212065) (lf 1022424877485293588) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440943) (lf 7010510426915794632724) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 7674692292762348781588) (lf 1204357)) (node (lf 15369314469) (lf 819750793317302300) (lf 15369314469) (lf 15369314469)) (node (lf 7896134315035445444742) (lf 1135007169977679926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892579) (lf 138003474497562) (lf 1892579) (lf 1892579))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 8191075029336124031002) (lf 7453250302387237781643)) (node (lf 34637770743847) (lf 113257751363612) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523106831) (lf 9298167921729048674362) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 124809335308356) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256632912558071889926) (lf 139646903238684) (lf 8191237162221244547104) (lf 10256632912558071889926)) (node (lf 9002857885867424645268) (lf 9371783754641110941742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 9371972923417646891086) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 7010510422517748121612) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478020867438799962124) (lf 112159246712908) (lf 8191210153817619808312) (lf 10478020867438799962124)) (node (lf 2072765) (lf 8265060178308352278580) (lf 2072765) (lf 2072765)) (node (lf 53332690001999) (lf 9371972933313251541088) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211529) (lf 7674728318260832927758) (lf 3211529) (lf 3211529)))) (node (node (node (lf 303109) (lf 3342661) (lf 990906277163565076) (lf 303109)) (node (lf 6715398561535624495238) (lf 927840484519739420) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512069) (lf 9371954895824997842998) (lf 13490512069) (lf 13490512069)) (node (lf 65428391796839) (lf 1022424878559035428) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 13892968591) (lf 3359083) (lf 8191201130125690634266) (lf 13892968591)) (node (lf 1369121227842846736) (lf 1144031961552699420) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8781650092566125297862) (lf 9371873843126332932172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1949928) (lf 124809469722718) (lf 1949928) (lf 1949928))) (node (node (lf 5972893719) (lf 819754097153851444) (lf 990899681167441956) (lf 5972893719)) (node (lf 9076653869361651925142) (lf 981880382318870574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1026943867054456916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295513) (lf 8191237151226128269324) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12819062927) (lf 123154362794068) (lf 999920076172542012) (lf 12819062927)) (node (lf 17114325167) (lf 1035926877187506228) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 1022398488668962828) (lf 15101321431) (lf 15101321431)) (node (lf 3227925) (lf 6125012668180596998164) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335897) (lf 3244369) (lf 8191075027137100775446) (lf 335897)) (node (lf 11342766245) (lf 1008906378532012060) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 9371864826031473524794) (lf 6107521035) (lf 6107521035)) (node (lf 13282196222757367775272) (lf 124808529051696) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10805715085) (lf 3424633) (lf 6789149504627947126816) (lf 10805715085)) (node (lf 12282388643) (lf 1135033558256893980) (lf 12282388643) (lf 12282388643)) (node (lf 114912858316945) (lf 9298167931624653324364) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007251) (lf 7010429357724455305228) (lf 2007251) (lf 2007251))) (node (node (lf 14564139161) (lf 1008906381015384118) (lf 7969849215037097885734) (lf 14564139161)) (node (lf 833265998702641304) (lf 1008901982096457774) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1008925627905540248) (lf 981902374564741206) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675347516) (lf 7305586271203111387150) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297054836503805968) (lf 119855693889626) (lf 999920076843630662) (lf 1297054836503805968)) (node (lf 12752224416) (lf 8486511179185817124916) (lf 12752224416) (lf 12752224416)) (node (lf 6510338137) (lf 1130507969604599822) (lf 6510338137) (lf 6510338137)) (node (lf 3211553) (lf 7674566191972782178324) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646761) (lf 3227993) (lf 8191201127926667378710) (lf 1646761)) (node (lf 11745452171) (lf 1144016568389681180) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 1144016568389894202) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811051) (lf 972880880249536572) (lf 811051) (lf 811051))) (node (node (lf 14161207443) (lf 3408255) (lf 990893083829141536) (lf 14161207443)) (node (lf 101716973740197) (lf 9297969756748374245422) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698602707) (lf 8043744299713359953998) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 7010456379322219577356) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698373275) (lf 981886982274367546) (lf 972881979022753840) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 819754096281436212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224362949183415074970) (lf 8412724223781565628506) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9408965512754617893054) (lf 990883187016384526) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11208532131) (lf 1135032459483644004) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 837769594302578742) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961617) (lf 124809334915092) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244337) (lf 846758097833033748) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 7231979442191768993812) (lf 1204359)) (node (lf 30239724216359) (lf 95663149137948) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 8486466144289054965814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 59930430971941) (lf 1022420480244023328) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 7010510430214329516058) (lf 81000833945388945089052676)) (node (lf 91277957943849737030778894) (lf 119852807913500) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465414) (lf 9298185936127558189114) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958119) (lf 124809335324742) (lf 1958119) (lf 1958119))) (node (node (lf 10256777044238822162438) (lf 819750798618968110) (lf 7969930276531855818784) (lf 10256777044238822162438)) (node (lf 34638441930791) (lf 8265060175009817395246) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511405016791359471638) (lf 1135020364117508174) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 936825693676109836) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805797007) (lf 1144026464598868044) (lf 990906279579484216) (lf 10805797007)) (node (lf 69823216705591) (lf 9371864822732938641460) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 1135030259722158176) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326217) (lf 8191291195521168441358) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1351813) (lf 3260743) (lf 999920073488187412) (lf 1351813)) (node (lf 8486322024707295297670) (lf 1008905279020367900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399365) (lf 1035927977907241014) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563297027211302) (lf 124805710217254) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731791) (lf 3506539) (lf 990900780007997466) (lf 2214731791)) (node (lf 3959857203) (lf 1135026961187029020) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125265038) (lf 112158239785036) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958563) (lf 639588116121894924) (lf 958563) (lf 958563))) (node (node (lf 3825475609) (lf 1035926879268028468) (lf 120957419520038) (lf 3825475609)) (node (lf 1515577) (lf 1144009971320127534) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1144037459110920276) (lf 66526963769431) (lf 66526963769431)) (node (lf 8120901689) (lf 8191327223218675843084) (lf 8120901689) (lf 8120901689))) (node (node (lf 14966513807) (lf 8053751815) (lf 8191291221909447508030) (lf 14966513807)) (node (lf 12819325103) (lf 8043744285419708792884) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612375) (lf 124803965386764) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211543) (lf 7010456383720266088468) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187975) (lf 3391829) (lf 8560036930209727168534) (lf 1187975)) (node (lf 15637749925) (lf 1135007169977434140) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 8265069188806141919290) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 124809468690480) (lf 15638241481) (lf 15638241481))) (node (node (lf 1204243) (lf 3539321) (lf 990883188224344096) (lf 1204243)) (node (lf 6863008549520194945170) (lf 1144052852273938460) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027432137) (lf 1035940072535146572) (lf 14027432137) (lf 14027432137)) (node (lf 2023603) (lf 8191020978444014092300) (lf 2023603) (lf 2023603))) (node (node (lf 50029725442067) (lf 1035927978913873974) (lf 990906278371524646) (lf 50029725442067)) (node (lf 33539064422427) (lf 9298185929530488422446) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765696389844703002650) (lf 8486511197877514797142) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 139104999932092) (lf 7010456380421731205134) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1297089471455625232) (lf 1144034161180262490) (lf 999920078051590232) (lf 1297089471455625232)) (node (lf 4765294659) (lf 1026919679140855860) (lf 4765294659) (lf 4765294659)) (node (lf 6510338081) (lf 138003474399246) (lf 6510338081) (lf 6510338081)) (node (lf 3326241) (lf 8560009907512451268628) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1812045835) (lf 3391835) (lf 8191291199919214952470) (lf 1812045835)) (node (lf 12684976269) (lf 981896874993221660) (lf 12684976269) (lf 12684976269)) (node (lf 121509793849485) (lf 8486466146488078221370) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958091) (lf 1044959920737026108) (lf 1958091) (lf 1958091))) (node (node (lf 1220629) (lf 3539327) (lf 7674692299359418548256) (lf 1220629)) (node (lf 103916265447573) (lf 819750797746552878) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569875) (lf 9298122896727891165262) (lf 14698569875) (lf 14698569875)) (node (lf 7852564565) (lf 8559982881516640485388) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236565) (lf 1008908577555300359) (lf 936857579513495600) (lf 18143888236565)) (node (lf 33539064504349) (lf 7600896326860307644468) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766861) (lf 9371954915616207143002) (lf 139103053766861) (lf 139103053766861)) (node (lf 8389599329) (lf 972855590743572494) (lf 8389599329) (lf 8389599329))) (node (node (lf 12013854883) (lf 1135033558995271782) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649892996) (lf 8265060179407863906358) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1013431976714764496) (lf 1022420479572934678) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309875) (lf 936830091722620948) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155655) (lf 3506485) (lf 7674674278363839266836) (lf 155655)) (node (lf 10773132748219717271556) (lf 138547525812344) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98530627489893313900199942) (lf 8265069186607118663734) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013430876934635680) (lf 138003474464790) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 11476770955) (lf 3162463) (lf 720660605996105754) (lf 11476770955)) (node (lf 103365502861452) (lf 1135019264605519900) (lf 103365502861452) (lf 103365502861452)) (node (lf 990906280989769924) (lf 8486484160886587736122) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1126030763894587562) (lf 124809335259198) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 83417800140907063963435012) (lf 102258473926663) (lf 7674701306558673305632) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 837765193840148526) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974708232082422267924) (lf 9298140911126400680014) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443547829) (lf 7010483400919983849484) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537051025421) (lf 102263507845178) (lf 999917870841004080) (lf 33537051025421)) (node (lf 1548475) (lf 8486340042399976734772) (lf 1548475) (lf 1548475)) (node (lf 1135030266232520908) (lf 9298194960918998990938) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3227907) (lf 990895281644470286) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3522875) (lf 990899680093700116) (lf 1597579)) (node (lf 100616656707747) (lf 1035923578652311580) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047028807) (lf 981884782378696758) (lf 7047028807) (lf 7047028807)) (node (lf 134705812644005) (lf 120957017284640) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9961448974183116652550) (lf 3359079) (lf 999883785980215322) (lf 9961448974183116652550)) (node (lf 1071952929991475342) (lf 138546787287068) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912858300559) (lf 1135009369001230394) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 1044959922079203408) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642899) (lf 95666438078510) (lf 999920074293493792) (lf 14429642899)) (node (lf 34638307581975) (lf 7896134300734210031662) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 117655797940308) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 7231970430594467725324) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966595735) (lf 1135020364721520718) (lf 990896384243122236) (lf 14966595735)) (node (lf 12819325103) (lf 927840487338524724) (lf 12819325103) (lf 12819325103)) (node (lf 12913288357932668993614) (lf 1144039658134372452) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3162383) (lf 5903633724897170210836) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3490125) (lf 6125039690877872898070) (lf 581639)) (node (lf 7046766631) (lf 1144013269854748700) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 9372080996614564446262) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394278) (lf 1022435873809694758) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5435957261) (lf 3391859) (lf 999920073890840602) (lf 5435957261)) (node (lf 3959840803) (lf 1135030259721961500) (lf 3959840803) (lf 3959840803)) (node (lf 12396644407632502292552) (lf 963882478497087564) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 811091) (lf 5682263784414951669772) (lf 811091) (lf 811091))) (node (node (lf 12416393367) (lf 837769595174993974) (lf 8560118003799113007142) (lf 12416393367)) (node (lf 11511308765289750265880) (lf 8265123225404600696878) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297584074776) (lf 1135033558256894036) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007707) (lf 7010429358823966933006) (lf 1007707) (lf 1007707))) (node (node (lf 999903581619568790) (lf 139647037456468) (lf 990900782826569796) (lf 999903581619568790)) (node (lf 12819341497) (lf 8265123228703135580212) (lf 12819341497) (lf 12819341497)) (node (lf 140202699579599) (lf 1022435872064864268) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162395) (lf 8559982885914686996500) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384581) (lf 3359063) (lf 999881586956959766) (lf 1384581)) (node (lf 3959775243) (lf 963872580610506780) (lf 3959775243) (lf 3959775243)) (node (lf 14698504331) (lf 9371873833230728282170) (lf 14698504331) (lf 14698504331)) (node (lf 1007725) (lf 124809335210040) (lf 1007725) (lf 1007725))) (node (node (lf 5570224147) (lf 3416479) (lf 891800691847594016) (lf 5570224147)) (node (lf 31339638464533) (lf 810743596075876398) (lf 31339638464533) (lf 31339638464533)) (node (lf 8265082710607389065360) (lf 9372081008709192351820) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 7010438364923710062604) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707979) (lf 1144014369836744758) (lf 120958627545136) (lf 50031738707979)) (node (lf 94905178115550791936065562) (lf 1135002771931463726) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610379350219) (lf 9371972927815693402198) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523604031) (lf 7305631307199385174030) (lf 8523604031) (lf 8523604031))) (node (node (lf 15100813457) (lf 1135030260326170720) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 9371981916323250487348) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738332016672) (lf 828743701940862996) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227943) (lf 747678905225494548) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 7010609506107596963860) (lf 286739)) (node (lf 12148056227) (lf 1144052852743716988) (lf 12148056227) (lf 12148056227)) (node (lf 127007486173379) (lf 963870381587464246) (lf 127007486173379) (lf 127007486173379)) (node (lf 811075) (lf 1022421579353014298) (lf 811075) (lf 811075))) (node (node (lf 13624270987) (lf 3318163) (lf 7674566195271317061658) (lf 13624270987)) (node (lf 34637904994343) (lf 981897974504865820) (lf 34637904994343) (lf 34637904994343)) (node (lf 990906280989720716) (lf 8412724206189379584058) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1957999) (lf 1022431477776384068) (lf 1957999) (lf 1957999))) (node (node (lf 98966046916740) (lf 138547391594524) (lf 7674728328156437577760) (lf 98966046916740)) (node (lf 9002857885867424759956) (lf 8486340039101441851438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 9371954909019137376334) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 8191075021639542636556) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537050976269) (lf 1144016568860000314) (lf 990895284463042616) (lf 33537050976269)) (node (lf 16980091067) (lf 918833285667848244) (lf 16980091067) (lf 16980091067)) (node (lf 53332690034775) (lf 9372081016405773746266) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 990896381156114446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 990900779605344276) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 819754091852234780) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973352521) (lf 8486511180285328752694) (lf 5973352521) (lf 5973352521)) (node (lf 1044961022799544484) (lf 1022408385884373028) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 13892722831) (lf 3506535) (lf 7674692296060883664922) (lf 13892722831)) (node (lf 1369121227842846736) (lf 1026938369496236060) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 131405666967695) (lf 8043708269816829296716) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 999917871176597592) (lf 16040714415) (lf 16040714415))) (node (node (lf 1677910037) (lf 1144009971790233646) (lf 990893084097576996) (lf 1677910037)) (node (lf 101717107859607) (lf 9298086850338686091310) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 119854821228628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147497) (lf 7231979437793722482700) (lf 8121147497) (lf 8121147497))) (node (node (lf 10403111055) (lf 123151745449989) (lf 7969930291925018607676) (lf 10403111055)) (node (lf 1564855) (lf 981883680853753908) (lf 1564855) (lf 1564855)) (node (lf 15101321435) (lf 9372081023002843512934) (lf 15101321435) (lf 15101321435)) (node (lf 3326223) (lf 990874391325884436) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3490127) (lf 7231844335302459260950) (lf 1630343)) (node (lf 3825606697) (lf 100061195714588) (lf 3825606697) (lf 3825606697)) (node (lf 5167996939) (lf 8486421110491804434490) (lf 5167996939) (lf 5167996939)) (node (lf 66527500755045) (lf 124806918242352) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731956877) (lf 3252619) (lf 7674584212968361459744) (lf 9731956877)) (node (lf 12148170915) (lf 1135032458745249820) (lf 12148170915) (lf 12148170915)) (node (lf 114912858317001) (lf 9371927886321861476428) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023669) (lf 666609713886167052) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 963870384875814966) (lf 7231979452087373643814) (lf 14563877013)) (node (lf 12416639129) (lf 9298140893534214635566) (lf 12416639129) (lf 12416639129)) (node (lf 1008925627905540248) (lf 1144052852273938516) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056411) (lf 5903633721598635327502) (lf 2056411) (lf 2056411))) (node (node (lf 1318945) (lf 1144031962022789206) (lf 990906280519008326) (lf 1318945)) (node (lf 104466222612640) (lf 9298140896832749518900) (lf 104466222612640) (lf 104466222612640)) (node (lf 9371954918371161194702) (lf 1022408384407977998) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3490077) (lf 6936696429023057936404) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646737) (lf 3490135) (lf 7305757412386998288406) (lf 1646737)) (node (lf 1400971) (lf 1035930175722176540) (lf 1400971) (lf 1400971)) (node (lf 12248998395249496195084) (lf 1035930175722389562) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909387) (lf 1022421581634715708) (lf 909387) (lf 909387))) (node (node (lf 14161191059) (lf 3539325) (lf 999887084515098656) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 8412526041208705155118) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5704933443) (lf 113257751412814) (lf 5704933443) (lf 5704933443)) (node (lf 8389599349) (lf 693631311650439180) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698111123) (lf 927843786880041018) (lf 120958896013360) (lf 14698111123)) (node (lf 105015911211163) (lf 8043600170231632674868) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675210) (lf 1135024762164019286) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1148555360443678910) (lf 8191075022739054264334) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2617548835) (lf 125353252028516) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 7600896327959819272246) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 972858890016981012) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457327) (lf 990883187419037716) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3227961) (lf 7969840197942238478356) (lf 1335429)) (node (lf 15369412773) (lf 837765192095219740) (lf 15369412773) (lf 15369412773)) (node (lf 8486430125394151096454) (lf 1144014369366638646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859779) (lf 1022407286104293408) (lf 1859779) (lf 1859779))) (node (node (lf 1155085) (lf 3440993) (lf 8560009910810986151962) (lf 1155085)) (node (lf 34637770711055) (lf 1135020364117164060) (lf 34637770711055) (lf 34637770711055)) (node (lf 61029271347279) (lf 9371954898024021098554) (lf 61029271347279) (lf 61029271347279)) (node (lf 8523735119) (lf 1022439174357893188) (lf 8523735119) (lf 8523735119))) (node (node (lf 10256777027746147745798) (lf 139646432673799) (lf 7674737335355692335136) (lf 10256777027746147745798)) (node (lf 1499191) (lf 7600977388355065577518) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 1035941172046774350) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 990883186882166796) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478020865789331144716) (lf 1135019265209892940) (lf 990899682509619256) (lf 10478020865789331144716)) (node (lf 16980091061) (lf 8412634130898297126964) (lf 16980091061) (lf 16980091061)) (node (lf 69825498701911) (lf 1035951067651424352) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227913) (lf 8191237152325639897102) (lf 3227913) (lf 3227913)))) (node (node (node (lf 565253) (lf 3162439) (lf 8191291198819703324692) (lf 565253)) (node (lf 8486285992611741450374) (lf 98961684070428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 1026920778652483638) (lf 14027399367) (lf 14027399367)) (node (lf 57731273252903) (lf 124809335046180) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7600842263877932630150) (lf 3391851) (lf 7969849208440028119066) (lf 7600842263877932630150)) (node (lf 167129056083984) (lf 1008926169741606940) (lf 167129056083984) (lf 167129056083984)) (node (lf 8191291231262545068174) (lf 1008918473160163404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15973810384) (lf 127558584336488) (lf 15973810384) (lf 15973810384))) (node (node (lf 2214797333) (lf 837768495663366196) (lf 990906278237306916) (lf 2214797333)) (node (lf 9076626847213796245654) (lf 1008901980485746734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1035951066443415636) (lf 1777753) (lf 1777753)) (node (lf 66528440164409) (lf 8191246158425383026700) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14966546575) (lf 125353251864660) (lf 7969885257028256448574) (lf 14966546575)) (node (lf 2089151) (lf 98964100251700) (lf 2089151) (lf 2089151)) (node (lf 15101321423) (lf 1022399588180606988) (lf 15101321423) (lf 15101321423)) (node (lf 3277077) (lf 693635709696950292) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598041) (lf 3260753) (lf 6789149499130388987926) (lf 598041)) (node (lf 12416524455) (lf 1026920777309929500) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 927843783457488954) (lf 13893214411) (lf 13893214411)) (node (lf 15638257893) (lf 124809065988144) (lf 15638257893) (lf 15638257893))) (node (node (lf 14026940557) (lf 3449251) (lf 6936723457217891975200) (lf 14026940557)) (node (lf 12282388627) (lf 1144040757645852700) (lf 12282388627) (lf 12282388627)) (node (lf 14027448521) (lf 9371954907919625748556) (lf 14027448521) (lf 14027448521)) (node (lf 2007219) (lf 7231790286609372577804) (lf 2007219) (lf 2007219))) (node (node (lf 7969822190145161576596) (lf 1008906381149601846) (lf 990896382766727206) (lf 7969822190145161576596)) (node (lf 1531963) (lf 9298167915131978907694) (lf 1531963) (lf 1531963)) (node (lf 123159866572952) (lf 9298140915524447191126) (lf 123159866572952) (lf 123159866572952)) (node (lf 139104664395965) (lf 5903651735997144842254) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10625756950164750401552) (lf 1135026961791287386) (lf 990910679236673616) (lf 10625756950164750401552)) (node (lf 12752191648) (lf 1008905280631341108) (lf 12752191648) (lf 12752191648)) (node (lf 53332690018337) (lf 1022424877082640398) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 7969714097152671875092) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7379454317793767374980) (lf 3277145) (lf 990896381692985366) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 927853678659469340) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531337228) (lf 8043744288718243676218) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 614443) (lf 120958896332860) (lf 614443) (lf 614443))) (node (node (lf 12013756563) (lf 3441023) (lf 8191183119025716002848) (lf 12013756563)) (node (lf 101716973740181) (lf 9371756733043346669614) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134467) (lf 8265105228598277226574) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 7969687071156861091852) (lf 8389566565) (lf 8389566565))) (node (node (lf 120409073868947) (lf 981886982408585274) (lf 120959030247472) (lf 120409073868947)) (node (lf 9224218816401005428890) (lf 9297978767246163886132) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956382669815962) (lf 8486511200076538052698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523849849) (lf 8191102044336818536462) (lf 8523849849) (lf 8523849849))) (node (node (lf 11476967587) (lf 1144039658604183652) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 9297996782744185028662) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890961569) (lf 138003474448404) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260721) (lf 855765297221992468) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 7674701299961603538964) (lf 1335431)) (node (lf 56628540203047) (lf 963865983540641820) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 963870383869182006) (lf 1646665) (lf 1646665)) (node (lf 57731139018789) (lf 1022424878290599968) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13758472331) (lf 3424613) (lf 990883187821690906) (lf 13758472331)) (node (lf 105015105872015) (lf 123151745450012) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 9371972912422530613306) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2089199) (lf 999907975571947590) (lf 2089199) (lf 2089199))) (node (node (lf 118207768879251) (lf 837765197128482862) (lf 990906277968871456) (lf 118207768879251)) (node (lf 34638441930775) (lf 918829989548884014) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110882003) (lf 1144027563506466894) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986667575) (lf 120955674689548) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819112091) (lf 113257751363589) (lf 8191291218610912624696) (lf 12819112091)) (node (lf 69823216705583) (lf 927840484922605620) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451407) (lf 1144037459111116896) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178765) (lf 990910674807488526) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1613957) (lf 3342663) (lf 1044956069761974292) (lf 1613957)) (node (lf 1384489) (lf 1026919677798285340) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 9298194941127789690934) (lf 14564270277) (lf 14564270277)) (node (lf 131407277777095) (lf 1022418281623388198) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288473615) (lf 3539307) (lf 8191246166121964421146) (lf 3288473615)) (node (lf 3557187619) (lf 1144034160575987740) (lf 3557187619) (lf 3557187619)) (node (lf 8781650092016033906830) (lf 1135019264605585484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958547) (lf 7969633027961332547596) (lf 958547) (lf 958547))) (node (node (lf 5972959257) (lf 98964972961844) (lf 999890383049981990) (lf 5972959257)) (node (lf 31339772813337) (lf 8043744282121173909550) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769429) (lf 125352379449428) (lf 66526963769429) (lf 66526963769429)) (node (lf 66527500640313) (lf 999920072951316492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14966841495) (lf 9060679764) (lf 990910678028714046) (lf 14966841495)) (node (lf 17114325179) (lf 8265105214304626065460) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 1022421578413490188) (lf 14967070935) (lf 14967070935)) (node (lf 3227927) (lf 7674539170375017906196) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253511) (lf 3424597) (lf 882787994900496406) (lf 1253511)) (node (lf 15637881001) (lf 1144014369366392860) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 8412643141396086767674) (lf 13893198019) (lf 13893198019)) (node (lf 15638241449) (lf 1022420481854636088) (lf 15638241449) (lf 15638241449))) (node (node (lf 1543675923) (lf 3187075) (lf 8191102054232423186464) (lf 1543675923)) (node (lf 1482805) (lf 6715425586424339398702) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 9298194953222417596492) (lf 15101206733) (lf 15101206733)) (node (lf 2056419) (lf 8559955859918876213260) (lf 2056419) (lf 2056419))) (node (node (lf 32437539397643) (lf 100064484589622) (lf 8191291208715307974694) (lf 32437539397643)) (node (lf 34638576115755) (lf 9371972905825460846638) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696389844702937114) (lf 1008923972329013334) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1139548161054572732) (lf 990876589946519566) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10625756950164750401552) (lf 123153356161029) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5570601027) (lf 9298185932829023305780) (lf 5570601027) (lf 5570601027)) (node (lf 6510288977) (lf 1022401787740766228) (lf 6510288977) (lf 6510288977)) (node (lf 3195173) (lf 738671705970737172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2885787659) (lf 3440987) (lf 990910675344359446) (lf 2885787659)) (node (lf 12684927117) (lf 1008918473160097820) (lf 12684927117) (lf 12684927117)) (node (lf 121510062301381) (lf 963872582892437562) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958059) (lf 1022424880303865918) (lf 1958059) (lf 1958059))) (node (node (lf 29139004465171) (lf 3277185) (lf 7969840204539308245024) (lf 29139004465171)) (node (lf 134702859493557) (lf 9297978763947629002798) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972369477) (lf 9371909873022863589454) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852564533) (lf 6125039685380314759180) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888236557) (lf 1008908580172857402) (lf 999907975236206640) (lf 18143888236557)) (node (lf 68723570860085) (lf 7896044232040197341236) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218701) (lf 1026940569861783642) (lf 139103322218701) (lf 139103322218701)) (node (lf 211114689265760) (lf 120955808907278) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 8338730055520019054755) (lf 1144040758115811430) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 918834387595395126) (lf 1630279) (lf 1630279)) (node (lf 8302034753247350751392) (lf 1022424877619511318) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375413) (lf 972858889278455828) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155659) (lf 3522869) (lf 7969822183543728963604) (lf 155659)) (node (lf 10773348921001831055364) (lf 139646433427461) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211393167559) (lf 927841586850152502) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859683) (lf 1022439171270885398) (lf 1859683) (lf 1859683))) (node (node (lf 13624254603) (lf 3244383) (lf 6789122479731647971354) (lf 13624254603)) (node (lf 12617810060) (lf 1144026463994478620) (lf 12617810060) (lf 12617810060)) (node (lf 936861435992506508) (lf 981886981401952314) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389501029) (lf 138003474792510) (lf 8389501029) (lf 8389501029))) (node (node (lf 810731505810817156) (lf 102263641554972) (lf 990896382364074016) (lf 810731505810817156)) (node (lf 134702859460773) (lf 8043618181331607306286) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308434414017740820) (lf 9371927887421373104206) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 138554908639412) (lf 7674566187574735667212) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 18143888187405) (lf 102263642062906) (lf 122060555403312) (lf 18143888187405)) (node (lf 16980091067) (lf 837768494790950964) (lf 16980091067) (lf 16980091067)) (node (lf 138553297944780) (lf 9371981937213971415130) (lf 138553297944780) (lf 138553297944780)) (node (lf 3260675) (lf 8191201123528620867598) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3162431) (lf 8191237155624174780436) (lf 1335443)) (node (lf 100617059377319) (lf 95665565057052) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436416069) (lf 9298140897932261146678) (lf 5436416069) (lf 5436416069)) (node (lf 128108474179749) (lf 124809335013408) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961593089371192508422) (lf 3408231) (lf 7674674281662374150170) (lf 9961593089371192508422)) (node (lf 1071961176664260750) (lf 139646433132572) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122609573945543) (lf 1144016568390189114) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040911023) (lf 120960775381080) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429905047) (lf 1135002772535476270) (lf 1044956070567280672) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 8043708253324154880046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 1135024762163740756) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781943) (lf 7969840193544191967244) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819112079) (lf 1135020364855738446) (lf 8560172059089269456956) (lf 12819112079)) (node (lf 1564859) (lf 9298086853637220974644) (lf 1564859) (lf 1564859)) (node (lf 123710025195735) (lf 9372081021903331885156) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244303) (lf 6789077440436839301140) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171591) (lf 3408207) (lf 720658406972850198) (lf 1171591)) (node (lf 3288670245) (lf 837769590141796380) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 7600977394952135344186) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 124809335062566) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288604689) (lf 3424627) (lf 1044956070164627482) (lf 3288604689)) (node (lf 92484965266054652776169490) (lf 1144037459110920220) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12396644407632502292496) (lf 9298122895628379537484) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811059) (lf 5903624713299868942348) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 837769595309211702) (lf 7010609516003201613862) (lf 14563877015)) (node (lf 11511308765289616048152) (lf 8412697177994545545262) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509769) (lf 1144040757645852756) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007675) (lf 7969660050658608447502) (lf 1007675) (lf 1007675))) (node (node (lf 999903581619568782) (lf 1035945571099918422) (lf 8191246189211708604484) (lf 999903581619568782)) (node (lf 12819341473) (lf 8412697181293080428596) (lf 12819341473) (lf 12819341473)) (node (lf 14967038159) (lf 124809334849548) (lf 14967038159) (lf 14967038159)) (node (lf 3195163) (lf 6125039689778361270292) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1646725) (lf 3408215) (lf 6936804516513626652694) (lf 1646725)) (node (lf 1433771) (lf 981886979388424220) (lf 1433771) (lf 1433771)) (node (lf 1679437) (lf 963872580610719802) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 120958628094008) (lf 893003) (lf 893003))) (node (node (lf 10134659219) (lf 3441021) (lf 936836688792387616) (lf 10134659219)) (node (lf 33538661720085) (lf 7896017207143898185774) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 963883575726997582) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 990874390789013516) (lf 1728691) (lf 1728691))) (node (node (lf 10404224881745549475850) (lf 1144014369970962486) (lf 999900278654697520) (lf 10404224881745549475850)) (node (lf 94905178124557991190806554) (lf 1144009971320422446) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350171) (lf 1035945570093285462) (lf 122610379350171) (lf 122610379350171)) (node (lf 115457101795695841518534718) (lf 7674566188674247294990) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1843361) (lf 1135030260460388448) (lf 1843361) (lf 1843361)) (node (lf 14161600707) (lf 1135006070466347060) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212121) (lf 846758100450377748) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260711) (lf 6789149498030877360148) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 7231970434992514236436) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 1144052852877934716) (lf 15369281699) (lf 15369281699)) (node (lf 127008023044291) (lf 1008906378532257846) (lf 127008023044291) (lf 127008023044291)) (node (lf 811043) (lf 1022424877887946778) (lf 811043) (lf 811043))) (node (node (lf 11476885643) (lf 3342687) (lf 7969714100451206758426) (lf 11476885643)) (node (lf 26941189316623) (lf 1008919572671741980) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 8486511182484352008250) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 1022435875822960708) (lf 8523735143) (lf 8523735143))) (node (node (lf 98966248267908) (lf 138547525812252) (lf 7969876233336327274528) (lf 98966248267908)) (node (lf 9002839869819446395028) (lf 837765196256067630) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65427317923927) (lf 1026933972792016974) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121147479) (lf 8560009903114404757516) (lf 8121147479) (lf 8121147479))) (node (node (lf 10477894764999764770828) (lf 1144016568994218042) (lf 7969849224932702535736) (lf 10477894764999764770828)) (node (lf 1548469) (lf 7896125296833490157620) (lf 1548469) (lf 1548469)) (node (lf 53332690034767) (lf 1026943868396666976) (lf 53332690034767) (lf 53332690034767)) (node (lf 3383707) (lf 8191210130727875624974) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106501) (lf 3227973) (lf 8191246162823429537812) (lf 106501)) (node (lf 127005875298467) (lf 837768490630152220) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047094345) (lf 1008906380142968886) (lf 7047094345) (lf 7047094345)) (node (lf 1099004218327990436) (lf 1022418281489170468) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11745222795) (lf 3539303) (lf 7969840201240773361690) (lf 11745222795)) (node (lf 167129056133160) (lf 117655797940252) (lf 167129056133160) (lf 167129056133160)) (node (lf 122609439695047) (lf 927853681478058060) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040927441) (lf 1022439175700070488) (lf 16040927441) (lf 16040927441))) (node (node (lf 2214797335) (lf 1144009971319816199) (lf 990896382632509476) (lf 2214797335)) (node (lf 7010591510958326464662) (lf 9371873826633658515502) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 1135026961187029076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147481) (lf 7674701295563557027852) (lf 8121147481) (lf 8121147481))) (node (node (lf 12819062935) (lf 123154228576340) (lf 990910677894496316) (lf 12819062935)) (node (lf 17114325175) (lf 1008905279020630068) (lf 17114325175) (lf 17114325175)) (node (lf 123710025162959) (lf 1144052852273938552) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178773) (lf 8191029990041315360788) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204817) (lf 3178833) (lf 7969714098252183502870) (lf 204817)) (node (lf 7046832169) (lf 963870381587218460) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 918836586618650682) (lf 6107553867) (lf 6107553867)) (node (lf 57731273498665) (lf 124807723647024) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805715087) (lf 3375481) (lf 990882088712699936) (lf 10805715087)) (node (lf 12148170899) (lf 1144039658134208540) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573325) (lf 8412724216084984234060) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056437) (lf 6789068428839538032652) (lf 2056437) (lf 2056437))) (node (node (lf 12416458905) (lf 981884783251111990) (lf 7305766428382346068006) (lf 12416458905)) (node (lf 12416622761) (lf 9371927869829187059758) (lf 12416622761) (lf 12416622761)) (node (lf 123159866687640) (lf 8265123247394833252438) (lf 123159866687640) (lf 123159866687640)) (node (lf 2056379) (lf 6124994650483552600078) (lf 2056379) (lf 2056379))) (node (node (lf 53328528777241) (lf 1144031962157006934) (lf 990910678565584966) (lf 53328528777241)) (node (lf 12752224440) (lf 9371927873127721943092) (lf 12752224440) (lf 12752224440)) (node (lf 1843297) (lf 124804099604494) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 7010483405318030360596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1384601) (lf 3178841) (lf 7969840199041750106134) (lf 1384601)) (node (lf 11745452195) (lf 102262634922012) (lf 11745452195) (lf 11745452195)) (node (lf 100344827885064449117683724) (lf 102262635135034) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909355) (lf 1022424880169648188) (lf 909355) (lf 909355))) (node (node (lf 10403111059) (lf 3359103) (lf 7674674284960909033504) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 8486313017503677579310) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5704933395) (lf 1135020364117213262) (lf 5704933395) (lf 5704933395)) (node (lf 8121131109) (lf 6789095450437302304780) (lf 8121131109) (lf 8121131109))) (node (node (lf 12550627467) (lf 102263507550266) (lf 999902477677985840) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 8264961099116549947444) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675162) (lf 1144031961552978006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1148555360443547838) (lf 6936723447322287325198) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3422855203) (lf 125353386246244) (lf 3422855203) (lf 3422855203)) (node (lf 97926090784102505085681668) (lf 8264979114614571089974) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025179297) (lf 1022435872601735188) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522863) (lf 8191102047635353419796) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 990895282047123476) (lf 1597573)) (node (lf 8412526037914533249156) (lf 918829986595848220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 8043744286519220420662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859747) (lf 124805307564064) (lf 1859747) (lf 1859747))) (node (node (lf 42333143965709) (lf 3514795) (lf 747682203760377882) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 1144027563506122780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784527) (lf 8486529196882861523002) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735087) (lf 1044959921273897028) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546404981246148614) (lf 139647037456412) (lf 990900780410650656) (lf 84023517546404981246148614)) (node (lf 34638441930803) (lf 918829987132964910) (lf 34638441930803) (lf 34638441930803)) (node (lf 103367511432038939215151174) (lf 9298194954321929224270) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 846753699786522636) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478020867438799912972) (lf 1135019265344110668) (lf 990900782021263416) (lf 10478020867438799912972)) (node (lf 1564735) (lf 918833288083767348) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 9298194964217533874272) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260681) (lf 990900779202691086) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1155205) (lf 3211591) (lf 990910675210141716) (lf 1155205)) (node (lf 8486322021408760414342) (lf 963869282075574300) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270279) (lf 9298185933928534933558) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798918) (lf 138003474579492) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187857) (lf 3441003) (lf 990896381961420826) (lf 1187857)) (node (lf 1466419) (lf 1026940568519524380) (lf 1466419) (lf 1466419)) (node (lf 8781587041621250719886) (lf 1026932871938080844) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1949904) (lf 5460875833932270125068) (lf 1949904) (lf 1949904))) (node (node (lf 3825410069) (lf 98964972666932) (lf 828753594659766310) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 95665565368366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 123153356161108) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121032793) (lf 7969930265536739541004) (lf 8121032793) (lf 8121032793))) (node (node (lf 14966841499) (lf 126452763508820) (lf 8191246185913173721150) (lf 14966841499)) (node (lf 105015911309487) (lf 1135006070466052148) (lf 105015911309487) (lf 105015911309487)) (node (lf 17114603743) (lf 1022401787203895308) (lf 17114603743) (lf 17114603743)) (node (lf 3293461) (lf 6789095454835348815892) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598057) (lf 3342673) (lf 6936723451720333836310) (lf 598057)) (node (lf 15637749927) (lf 1035927976698888220) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 7896134307331279798330) (lf 13758980291) (lf 13758980291)) (node (lf 15638257865) (lf 15235514416) (lf 15638257865) (lf 15638257865))) (node (node (lf 14027071633) (lf 3473785) (lf 7231871362397781671968) (lf 14027071633)) (node (lf 12550824099) (lf 138546787581980) (lf 12550824099) (lf 12550824099)) (node (lf 15101206735) (lf 1026932873280389196) (lf 15101206735) (lf 15101206735)) (node (lf 2023651) (lf 7969660049559096819724) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 1026920779524898870) (lf 8191210143922015158310) (lf 1269787)) (node (lf 34638710399027) (lf 9371954891426951331886) (lf 34638710399027) (lf 34638710399027)) (node (lf 1794139) (lf 9371927891819419615318) (lf 1794139) (lf 1794139)) (node (lf 139105000128732) (lf 6125012664882062114830) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1297089471455658008) (lf 1135026961925505114) (lf 8191327260602071187536) (lf 1297089471455658008)) (node (lf 12617973920) (lf 9298167918430513791028) (lf 12617973920) (lf 12617973920)) (node (lf 6510338129) (lf 1022431474152505358) (lf 6510338129) (lf 6510338129)) (node (lf 3277089) (lf 990879888884105236) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1138699) (lf 3342681) (lf 990900779739562006) (lf 1138699)) (node (lf 12550758539) (lf 112155823800348) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301387) (lf 8265105217603160948794) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176133264657432618) (lf 124809335242812) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161240211) (lf 3473791) (lf 7010609512704666730528) (lf 14161240211)) (node (lf 99517816152213) (lf 8043600166933097791534) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 8412679181188222074958) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 990876589812301836) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073868939) (lf 1008908577555300357) (lf 999903577189630000) (lf 120409073868939)) (node (lf 9224227823600260169882) (lf 9371765743541136310324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977997) (lf 1008926171352268890) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523849825) (lf 846754799298150414) (lf 8523849825) (lf 8523849825))) (node (node (lf 12013838499) (lf 126452763656294) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 9371783759039157452854) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890896033) (lf 1022408384944848918) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309873) (lf 882786895388868628) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 7969849205141493235732) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 981880382318559260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 9298122883533751631926) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280644) (lf 891800693793931296) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13758505101) (lf 3457381) (lf 855768595756875802) (lf 13758505101)) (node (lf 131403384938639) (lf 125351037141020) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 1035930176930496570) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958095) (lf 1022439174492110918) (lf 1958095) (lf 1958095))) (node (node (lf 12282175639) (lf 837765197262700590) (lf 8191291205416773091360) (lf 12282175639)) (node (lf 31339772698647) (lf 9298077843139431333934) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 9372081009808703979598) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783975) (lf 999876089398820876) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966595739) (lf 113258624122958) (lf 990910677626060856) (lf 14966595739)) (node (lf 69823216672815) (lf 7896134304032744914996) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364418639) (lf 9372081019704308629600) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195149) (lf 8191327224318187470862) (lf 3195149) (lf 3195149)))) (node (node (node (lf 122887) (lf 3375437) (lf 6936669408524805292054) (lf 122887)) (node (lf 2751782949) (lf 1035926877187244060) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 9371981917422762115126) (lf 15638012101) (lf 15638012101)) (node (lf 128108608413863) (lf 1022420480646676518) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957263) (lf 3285391) (lf 7969930273233320935450) (lf 5435957263)) (node (lf 3557187603) (lf 1026943867054456860) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 1144026463994544204) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 990869992742436876) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 1135006071070359604) (lf 1044926379994775590) (lf 5973155865)) (node (lf 66524279136309) (lf 963865985822670894) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865737) (lf 1135032458745249876) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643491687329514818043960) (lf 5903624714399380570126) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14966841487) (lf 138547391594580) (lf 8191327250706466537534) (lf 14966841487)) (node (lf 12819292335) (lf 963869284357554228) (lf 12819292335) (lf 12819292335)) (node (lf 140202699612367) (lf 1022424876948422668) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277079) (lf 7969687075554907602964) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384583) (lf 3473749) (lf 891795194289455126) (lf 1384583)) (node (lf 1044936279962468516) (lf 918836583665713180) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14698537163) (lf 8486430117691059191866) (lf 14698537163) (lf 14698537163)) (node (lf 1049465172316979368) (lf 1022424879901212728) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812111379) (lf 3219847) (lf 828750296124882976) (lf 1812111379)) (node (lf 33538661834773) (lf 6862999539014284247086) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027432081) (lf 9371981929517390020684) (lf 14027432081) (lf 14027432081)) (node (lf 2056403) (lf 5903633720499123699724) (lf 2056403) (lf 2056403))) (node (node (lf 50029725442059) (lf 100064618807350) (lf 990910676418101286) (lf 50029725442059)) (node (lf 94905178124558541550665770) (lf 1035923579860729902) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 9298167937122211463254) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089087) (lf 8191048001141289992206) (lf 2089087) (lf 2089087))) (node (node (lf 1319065) (lf 123154228772960) (lf 1319065) (lf 1319065)) (node (lf 13356277955) (lf 9371972909123995729972) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 1022405086275698708) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227941) (lf 6789140490831622602772) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1812062219) (lf 3473755) (lf 999920073622405142) (lf 1812062219)) (node (lf 12617859236) (lf 1026932871938015260) (lf 12617859236) (lf 12617859236)) (node (lf 114912724033677) (lf 9298122885732774887482) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 972881979761164350) (lf 1859787) (lf 1859787))) (node (node (lf 46732801122323) (lf 98959536390151) (lf 990895282852429856) (lf 46732801122323)) (node (lf 101716973625493) (lf 9371765740242601426990) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 8265123242996786741326) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 720652909414711308) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477275) (lf 1026922978548154426) (lf 120960238354480) (lf 33537319477275)) (node (lf 68723570860061) (lf 8043618184630142189620) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520908) (lf 9298185953719744233562) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 211114555015264) (lf 999877188910448654) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 1351717) (lf 138546787581957) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 9298077847537477845046) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013431976714764448) (lf 1022425977131155478) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391797) (lf 120956211560468) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p33934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cc601c803b1bd238c41728e5ca10b42147e481811dfd47ce13191f2a107420c77e81811f8d4cbe34f932d89ae1ada995c4f10b36156a425c8c11095422680d9103030e3cb2781cef11e0606048444ef182f6061c77853298e8e098c1cc835ea64f00dc01d826705014c9633e86b6a4bb098c15d925d06bd4c8e3f68820a43f487c36553218cf21aca98fc69f09ae1ac298ec69f2637134435853198d3a1db298bc3ad06614c561d683d4a287450c35953138d361aca988c6b3006e00ec8a1c67d050144a601d803d2252451430e9142a61f1a6c322530d8b924a8a985c69d0d654c2635086b2915322a446a8848913f230444f53078d1e18da3cac8cd0f2a01620eac85703aa20a43ed530590aa22fc3eb81daa5ab016496a8204a607227446a88e6a5cb04f42f0842903b64b942a2530190de1ee646e87b8a5ff22ac43f48c591ca231436552fd83aa4b8e97187bc8f63237c3d852518d961d4c92888c290e721cc46692fb8faa076a97cc7f7111a1eaa97bc0dd02294bd697a858d0b1e164467e52f5a5ea34342cc8d60a5eb166c2ce8cf4a5e733fc2cf8d4ea5e3355c2c98d06a5df16542cb8cf2a5db138c03a480d91aa2032975c6fd118f235446386ca8fff23943ff52e9919a21ca3d2c8dd0f494b9e0ea92e590e64b8e46687d4a59b4b8c9668d54a5c7166c2cf8d04a5c322ac41052df87323112931c7190a2e498c31b479f91be1e7a96ec39b073a2bf296dc0d700e94b6627186b699ef166c2ce8cf6a5af216428152d58fba1e4a969c81d10151e5e02c879710e94b4602382aa8fbf23343ef52cf81a201d2966c59d19f54b2e26e86b6a5931a8415352c7a56e15cc34284fb09f209b4134802c88b70b6416b845aa58b20944158882a5871d2c38f86a30ed94a9e953876c90d3235443452c1912e213295fc82b1049203e40788ab918222aa8f7c5b723dd497633b925d104149663a3839b24b14af690988e0a57713c42c68558a57349cc34252658c16499295bc67f0dc615ca95ac4030c6d4a4e138874f074a0e1c94952b38e9e0b441d18376a563134425b47c591ba1f12957c7d7255b1e5c02c51e78e9e1a0c13a827723cd205646688149033223440c52ab89e21462954c63f0cbd4a6e3a7929aa54f1b6c1b742138426053c1a952a58d421ada946c387251922e645c8676a5471a743b5528d8e9e1d6a93cc45f2519238e3a786e705ae0b6493c85748f131e2447152a18e9e09c41d28372a53f09c4342529d816612e2230c46110d121e64788878a49701649258346a5370ef494cc69d0ee14a5e1dd92958e9e4a4e1b786d50eb1496e3a782d124b5153e29b851887731d3c16883b906e1152e2a580710a9d4a463a783bd0ee54a3e1c38582a5131d3c94445318e52049c19c452b8a621b64295528d8d3e1a12230c8d511e91176230845d005918ee305863aa51711549205289874e0dda943c7210ed54a1612b82530c5522ce309861704691e3e3c788b30ced4a0e2d98602a5031d4c33b88e111e222ca440c64b0d651e2e3c58880a4ff239443d527d88ca49e293dc09102ea49e6231802c88b7116c22b802ca41b483443d5277871a09fa93ad26911e949ce30a8617005949c627985bd0ae9210e4608842a4df15f43ad526d816609c41dd82a6a4d71ca409383328fdf1b9c299478d8f1a1fba3f5c7eb24d3235445448b5916a19da933c39324514996201863aa4c722ac460886aa4c3157492fc67710fe497646088b8a4b70ee41b75203a4061d9a92cc2c106bd495e13182c106cd495627987290b7a049c299525390f2494647888e08fdb23043f6524f84661a9c11b524d809608cc3539230a497205c3cbc8bf0f2d0c4e01d825303e6085a184c3090daa0c4a924c4f30add03b607680eb0dd1491e165836ea48b0b2419951e38e4e478a291d00b049a400228ec51d0a461ba2921c039029601d2320c6130c821a12886c25b0cbd442e8858421083e4432885d115084e442a257c4af2486106420b84a707be1212921c433086a1212257c4af23c149063a7826b0d090006005800109fe0fba91fc04b04aa01d291ec24d0685041e074814b020d48ee3a680a12473099c91bc4590d0948d6026843900e948ce07482ff020d1f7646f87dca463094c02581f3046d48be06a90e6906b237441a481b8e82206c411878f0f162384440855b0aba1af43338752a45b1aac1d9876ca45709ac13f52298e921c043ac52278dee1d0c38a84e9244b488c3a988e10f1e206c461835f0ce61b2a911c6630cd24886365835f243f231c46a881ea43b05cc903c3a7240d486e073810ca433211433b878b1175485e27485370a2d48560b68171005947c6279874d23e215d42318414a42723c440d5211844e0aa2907c1df023e0722906c78911e5482e09381caa3cb47942ba5209881600b2903c74f04d60e141b9520587260a0a901d1f506c54806093852ca3ff0b2c18846298c2218a28fec7290dd147ee3a684590ae547e63a484590eba1b4c2b945b98e9a13cc2dc845f0ad947de3a684f30b72117c2ba51f591e62076472881ca3e70aec1af51f188be13cc2ba48b591ca22d28f7c74b076a1dc28f6c2c106c947ae3a284eb0ab123be47888eea3d31e2c47c51e78ae6479627c84fb0059478e30986a7046219228f0c3e50835477e3918772a3bb164c22484030935) (ReplayFast.packedGroup 6 0xe043a9405987de20cc02c53a58a72145a9d1c7010ead219643288ce87e70fcc31453a18ece4e7e46288f2a73b0de43a9539b8f161b2a9ccc3ed26194e5e2249280a72b223c43e5393854e0aa41378236a72313c429c91eb271f145c434887ca71b052c085538b84e20dba9c4c7930fee0aca9c3c64d256b1a2495a530da61a488a9c2c4cf0afa18029c1c8f324fe488a929d2530ea54e0608b87878f721e1a9bfc7010c514df622588bca6f70ecc355c6ab0ee14de630f93778a024dd643088a0a6e715ec3ab48df8982237a9b8c72124594db6131936ca6df117c2bc856ca6db0dfc3a992bd06c54dae425887ea6d31aa494353678a42154a9acc4f126af112c2ac53458aee15b2940c74104c60dfc940532b889e1562986c501260f217443e52f78f261fdc15a52c78b4e4aee279856ca56b0fb430f52a78d0e1d4a931c26306cd495e354876aa47721244348516896b19ec25a523387be105a912c8b5114d488e22591eaa41f1d3496352018e8248928f9c61126ad47c616a9344a3db182c93151e58e9a47928f4c0372475477633292229de31c6495a48f18e964a9a257c04d095d239602691f091bf1a448ee48dd8c1647a246ac74326b1234e3949200919b062477848cb8e8e47ca464c04125ed230e305930691831d2c98648bf8e864caa45ec745257522ee1cc9256800310a400048b9829648ca452c3ad241d0d8e3a383628c3f182430f41058062041231bc60b0c6d081e0198206841300cc1044205806608121f8c03507e10fbe01a83ee813300bc04c409b805e026a08bc041022d045602081148237010408d411980820462089c0410225029601f80a4814f00fc05340a9807e02a2110c0430441088e0218222843f010c10f420b8066082a44dc74723d9101602284048c73182c31c485b91ca216a44bc8e511351fee47887fa90cb23c4452485591e22192404c8f11011003e45f800e906322fc41847e7917e1f9a3f0c8bf0fc11e8e45f87a28feb22fc3fa47a9917e1ea241dc8bf10a920e645f883a8f0b23343c2482f919a20ba3f2c8cd0fc91ef646687bc8f6723343d9482b919a20e2408c82b1021201e41588068f9f20ac3e7486d912e21b2430c89710c1211644b88448f9b225c3e6489d918222e2447c8d511a5200646a880090bb235442e488d91aa2272414c829111d20ce414883290ef20a443b48579052215a41ec82910790b1e44682c69163223445847f7911a1fda3f1c88d0fc51e0e46f8782905b237c41647c791be1f1a3c0c8dd0f01221646e8884904f237441346cb91961b2a45bc8c90d951fee46186ca8cef22f433b479b917619da3ccc8b70ced0b1e3fd82c680b31e6c02c47938f3201623c8c79300b11e1e3c88058801f1e1c00747858f0a003a3c1c783001d4d961f686890df611cc04a828503fe188a901c39d0d2e1d0c0b0826324052096412882b11f61d9a43dc8f311ca21ec2b0435f8e8e0d7a1b3c74706cd0d863a3836086cb1d1c1b247538e821d4a908c3ab24211d9e3a187668abb1d142ae45618e8a15822acc7450ab1156e3a2855a8abf1d142af46218c121882311c6090c450f9602683e4a69f18549a753198e964c62987c613261d4d2e268934aa6c7099c96452998e964a62951c74b25454a1e3a59286a49b094c926524f8096493a942c611250949de1359276a4db1ab4936526f8e9249ba938c74d24e149263a69248a48f1d3c92341078072041a917c0d3245d48b63a5922c8467012c1194235809608d211bc04b046d08ee025823a882f013420b441b809a106a20ac04d0829104e02684128833013420c51e1809a47823b7c74b0edd1db63a5876c8ee31d2c3b8476b8e961daa3b9c74b0ee5477e3a591de8473012c11c45718e9a15c22b7c74d0add0dde3a783768aeb1d342ba456d8e9a15b22b9c74d0ae547e62bd91f8814300dc05041fd8c2e07f21f4c61507d1043601c810c821300e408440b5808e02d2324c6130c91486e01c921a82530124094410b8072042a087c039021d18ae308862a8c8f184c32346458c261912321c6130c85085e01d821687eb00f41fa43f9807a0fe21fbc03d07ed0fee01e83fa86df1d3c1b743718e9e0dc21b9c74f06e50dd63a783748c5b1844316462f8c2218ba3aec7490eb91d6e3a4875a8eb31d243ac47578e921d5a9aec74126b94d6e3a0935aa68f00ec9a352b78e9a4ada459c04b11651e063c0800e87cf105c30a83e70dd113de37480f9012513d627a84f7005946b68d690fb0bba43f28d6c5e30bc246b2049c6810cfe024c93951e98d1e18e2426c7430d2a12743b391e910994d8613380d101aa0a94918828087cb128c1f28414a6bf011c02582a4a6bb1d143a38c88a6b71d143a18d8ca6b31a4c3898766a6af185c340821705013686304860b1b414d5638987151ad148062d99200a6a74d4c2cb859519f54d4e685859f1abd4d469a885970b2234129a8cd0b0b3a35e2883cf312042061c883534f886e10f41f4534d82f6061c77b534b8d3e115425c5345a68a009c077823506714d2681d81871e794d1e02f801d042d4d16024804b06713d567aa8eb903023cfa760cf5f1e96060476053438d3e134435b53418d3e136435b533f83320f5299cc60b0d261c6c99c533d88924a0299dc1e707a94ce610e8638a66f00ec01b933584d60a02999c44f23d5)) (q (ReplayFast.packedGroup 6 0x4beaa8ac15300ea0964140551381aa1392a88c17102da49ca979c259042d3a7e37e861d05d138663af92f525e5385670c8e1505ca377a703ce9f1d5e144c70340fd81fa0afc175550f81d2020c939550d8da21d5aa85c883257e0d82a84c44f0ab9541e380875ca3bf1aa42e591dea7e31c149f855058b36164463b550398ea165464152a988724aa23cbc7970a8554060a38525025153fe21b8550a553095c954546387be0fda418c83110e944e614a91388c8b13c4a3142d7842e0c4c12d864484eb0b5c13a836ea9fb19249d38642a9f7012402381caa9f305cc471c8e329ed09de13b8374a9ef05cc13b837691c71b9c47142778d0609d413b91e4a9eb195431454f389e2158250cca192536479aa78c3ed298553be22a84d12781538e22c856c943328648f3d1e71455507e0138216943b1ae40ff941e9433286450e8721144b1a74a71438b8716508250cc58b23ce28ac2db83bd0b86172c5108a1f143213c4995887d10d213c49618a27144a100ca3151e7a7ea479aa76c1b707a553ae0f383d2a7eb0ee45148775144d4d669fa9358a3cf479c51054e989ba1ae2a73c4dd0d6153963058ef0a3cf1de4513456b8dce158c2b591e706ed538e1d4876c91c715d423288e2a9bf10443928528a99705cc1b8542f8e9e50baa5bc45924e1288e3828215071e0c2a50bc5a726890ee61c9875b29be2854a1587011446286c1c9926f142e0fb43448a27299618243818a11296e15e450f874509d6112ca718623113221e43fd855f0572055c1dc8a12a9c707fc91554dfa9c250ac3818a1105761d1c3808a2314360e4c9378a1707da1a2451394cb0c1252dc2bc8a1f09d6112c3fd889929be187aa70c3930eb5537e32594b70c121a241f6864d116e2894421869b08d6537625f86b0a9b71954a6cc69b0d61535e51594d58d3a47baa69c1e10a92180aa68c69d250d533e19d933aa9971c34a658a24a99b1cdc28054cb8e1e1c2c50e8a2b0b624ef2a64c89d116d531e44f887ea98b530423954c38c3e11aca60c845114152fe2d5876aa97b10fc1fd54b985721feaa5bd4b9296e28a2a5dc84b093552e637b8a1aa96f52dca0d8a10a96f1bfc50d54b58e4e1ba2a59c1f3046552c636d830aa95f169c29451ff859647fc185814b021152b610a827ea9570ff41f454a9a67208744578811065504760138021023a514a41ec0ed294103c609480f301e21ba23d6c83d0f59529e35382a2a94b19ec24354a3820a0d0c40c87b6a9430524084429f853e5042a4fc14504aa0cb41a940018002026aa4ec6af0d09526e17f810aa93317cc35b44bb8e0a18ba25ac4b50975525e3518772a92b01a42a954938226003410f54918cf61222a47c19d0ae952360a88552a91710943ca54898e461dba3f7c729024e1fbc29854878e4e1a9c1188644a90b1a0c13f54838e061d7219bc4790d090cbe19b86db065d520625480b4803f007c03a547f915622da3d9c7b30f4d03d607a86e8a8fb07dc10b547b8c4a085aa3cc0e9021151de31383f691131ea44445475810602823cec07b013205a43e2879ca8e70214a38c0d5014151be22f85c10ae951b627a94530a5248260929208a8d7189c1fd54698b36480aa33c5911679519637d86fd0dde2ed2a31c70f0a76163428b54618e3a517e1609200a8bb02f405d90e6a8b701fc0535459819202fc7b044c7806200d40198fe0898b131402884c6a8af13c42748d30a8ab51545f486ff1a95515637886f31771514e27a852ca8a31c34900544f8dce14b2a26c0f900590a661318298a46707b410243f38c520fcc91951fd8e9e0b448fe544b829a043aa24c26b06e5511e1c3942b04d61b541ba54458a6e040ca21c4e90a05510634b8766a87f5004280543d82060baaa1dc38707714fee37b93faa8730dc41b986db0cfa1db2a1bc689281550d62258472a867040c283543186f207fc178542f85a21ba2a16c5dd08d550ae1c98758a8531a9439284110c85509e15c88c6a84b0df44655423870a4f22a10c7030eb1507e325862082ef0ea41c381770eb1507638688c6a8371c0c1c88758a8330b4c11a54178cd21d4aa0ac2670505504e13382a6a823099c342540f8aae160aa06c4eb0ab5502e1f68622a813113c34c84a0a80f48342ae445d88ba1a129eac37f02c24f52a02c7250dd1133e267845527831a949e054038ce21562a00c85b10cd4ffe10e8326a7fb020401653e3874a4f8a419c6f910654fee3458752a7f314e428c53f78a7214029fac68b24a54fce3318752a7e3085431553ef8e4a19129f6c71b27d7087499c880f901e0c9a9f4c60b0e36231a9f3c2cb06e14f9613b8372a7c709c49df53e18ff62382957d2af03a54f7e039806f0aa94f76305871b2735153e274854ea7b719cc9cd53d98d060a0a9ebc2c106c14f5640d8360a7a7095411c52b98c9618aa0bbc6cd0daa1db433e836e82eb05dc0ba836d25714f4628991d2a74b13a49d253cf842a18ba9e6c2bb06c94f2e2748500a79309ac1b753c784d64efa9e2c20d04fd4f0e0a78074a68b11649a253c1882212ca9dfc383248d0f8e1f183f4a77b1c7c351876aa7770e949c553b98dfe231a9dbc89f0c3d4ed63c5855aa7670f7c20953b18d1214dc37d84e9275f0fb4280846b1086217a9d6c6ef09e214e49cc53ab8afa1d5a9d4c4450c854e9e12b82329067) (ReplayFast.packedGroup 6 0x188439c82e8aaef0cec1e755758c1655eaa36c5c728d905d63a78174803f00f400f43ef88520fba02cc41f00b1528e09b94a2a7231c3c9c843e7809a0f9a9e5c6f727954bf607092fca96b22cca5a5503aa0a540a08ec063023952a638d94a8a61b13ac98653998df64e620a1c04902854da605f9368aaa302fcabb54d38b66534aa4bc71f292d149e0a385268c4f096c31355418872579aa3dc25b28f5539612e95a0a937117caba5233847e48caa2ec14b2935516634894e4a6df02fca2e4a198196516246ec5a926dd232638988dc918704b446448bb8e26230a45cc74711751fc601c88b8856702f415995410fe1285650c8a14a967094ca595463829251e2219c43328c503360669550a3bf0f048ef53cf8e0a4f3a9d9c43327650f9621a83e4a49b07cc92642ab8d5a02cc15555d7859e575aafec1610ab957deaca86429de316742ae48f18caa536c23e86288ccb580c69d869d0cca31ac1358385075223c2332cef1104257dc69995fd1a72580c69d869d1a6e1acc32a8d350e1a1bb433286630cd257fcb0088b706be0e5cae892991a4613c42e18d2a9de357f469c95f71a66580c69d869d0d66195469a868b196a4d0c675864b0cc619844558ef11a46230639088c0ac0757f469c87751a6d580616082bb181e288c5d755ff86fe2a72afed5f724ce34caafbc6871a7250ac36695f71a7657ee1da9318abef1a2465a86871a720e4c3ad8a9d0af634ac69b934319d6506c5d786670cd21c2c2ce95f718d6058415d837b0aba57e69628364abef0e4c333866104d6511c94a8157072e1574afad20d0ecd288e16483491445525e2e49496abe711142aa45278a4e04a2af8c8c510160c9a181c14b060557be22085508c4f10fc313430386065602af6c07300e208cc0138128abd701040998794abd307b410355e78c7e1052a35c43f28d5007e26e84e3003e0fd2af2c109021e0844ac155e38cfa1a0c25e55e181aa1204a3a55df9af61dd46bc55dd8cfa09faaedc7f50fad576606880b4812302440478684ab130354ac4420985ca0822aebc2cd0059575606884e4aba71a7c22a8684a5b754fc17548318d16112c235414382864b6a195c2c106564b4c1af43ef90620fbaae8c7212631573e224846aa7c320cc15c93e0ab9b185430986e30dae14a4a4ac43508290aa6036949485430aa433e82a0ab9716dc2e48cf4ab93172c62d55c7903a4f5aae2c2d10746508aae1c20f03f94e2e168938aab830d2492255bf86f60d822b5c6e70ad653da7cfcf9f23ae124c8e855bd8d36190aaddc573033e15b2adcc4030c9a47b295dc5bd257556de2e1876eab6b4ab443a854481ef19341a340f581ee03d2ad9c1ab079d56c613c8684ab271244ac955af866e0282ad6c035084e4ab2ab7d56f0f7d56ae21b8074a6d301fc9b452af825e4abaaaec0d52ab956a62fa95a782a21552ad2c48128e609faad1c5670b0552d60138233046a0b54a5a46278c4e197a418c8310a8556860a98352a5c74b8c0ed43f7887e0fdaacfc439082d56763148216ab37054caccc4450aa1565e06980a0ab2b0f7c21983f488ff11fc272409b818a11a404d55938842101297ec12f25fa0452ac8c25d00e9563e40c87c0ab1b02e4053558b81020334050558988fe0282ac3c25b246956160749570a9170114a4555838026006c03a41f783ee0b6a008c011003201d2ac0c0ed021155fe18082f30dd155f6034806d0aa94abe02092aeaaf72314453863a80b301141ed8058aaf3097432f4085810a021c3425577892e029aa3bc43f28ed520e14a80a4a6d3124c05344ad894a12b43424837883e0f6c20283ef105a20da2e2c5c526d10e561ca9482aaeb17042b6555984865562312c625062555ce01280b4aae3053408444b18962104a104c23f03da082297dc0c725f555be01a842925593b1603f80a486070c0ca8d48cd919a3b140bf8ed0aadb1c0c3808216aad71b44a1555698d02184430b9565014201ac10b827e912f225c4535567811249caab2c6810505388e6ef81391c45558e09680dd0225556618d83429d4b556474b84271d4937be09e81351bdd543e01d8037050937a634086e50c22185c368828304fe543c6f4556180f60262718c14d0aa9375e06580bd1bad37a618682169bc30504073810885c338c46f482e11bc138c617182e51c61557e0378211021d557624080a0aab700d40198e32aab310bc2158e8caaaf07b496a4dddaaae06240bf8ddcaaaf37a40bd8e0a95032a043268a7eaaab006402d80a0a5e70bfc9795553aa7a0422aa8c0810169548621b9520aa9f054c21b8554aa9b1efc08a554b9c3a05ec7075549913a20841b255478292043aaa2ccbb1972193465b554381d20432aa0c7a501494bce308861725e51cf6732873d1d5154fe90987fcaa7b0084050553b89521052a9cc12f022954de06392f6aa6b2a843268a9e894f1b5c37186130c2a14bc29684a7082954ce222865eaa63389c75185df1d5154be33a855eaa5b184430b825b042d54ae9838502a6f31a241f69378aa53387427f8e22aa4f1634a92c4f10ab5548e2f18e8c9163184430a83f68f2722c43c955218c2618542908416aa3f0a3c9c4551d84ba1acaa87c0392a1d0cd636b86e50c26185c1998335077e08d2a8dc14b021d385670a8a34aa3320741b055179b8e061c6f952fb8f2a))) (q (q (ReplayFast.packedGroup 6 0x13ac37882bb0e6a040c39787310a065a7417556c18e464c6290fc4eb0e82503440d887d2d820d92908c6ad0166504a39ac4eb02061bc415d816106f61cd42af86750ce2487c1b244d388be170435680b3253a5cc490884bd114a134c2c457378b0646f2b9ac67d05055cce25f849c89a710d42698074ae6358342b8856d02e205b436c802d04560cc2b97c6e72d06118c2ba429f8e9a49542de971f024e5c4c026954f086e0cbc37282d305aa15540378063114a077c0e281712d0658c4231829f0469232632688c8ad13182cb44572d8d1e18eab95c34907a15ca63788bd31ab6040cb2f57278a5a553c299572585765c8e13183648e6b0aec378887d11061e2c42e8801257e140c17583650e6a19cc365539188064e42733c2671ccd5c86a0e887cae3f1ca427981270b7a14b2b41c2d32d05543e3a682670d425b6c9af827f2e1e55ac3a68701041e1ba416a950eae3b1c045e8561984ce5862a87c68308c61194a87802cae371c04315571988be17042b857178b7a49222ddc4f30b7615d2b8ac15723ed5c4e27985bd0e52049c93592552a9e14b2afbc69b2bed5976421889f0c121a24b2e9364a4170efc90557118b364eb2afbc6552bee18a2a62c68907da1d2435096db04ce111ca42828303fe0254a62940aae1f0efcb01570d98964e8ca5e8c8d07da4652a5ed4bd07f610ec358570b84ce58a2b84c57b0eb55c1e10e863aae0b167499957038af61d72b73c747103a5b9a9bac0b326954ade95b93750ae55c06393930eadff094c11a56fd8e9a1a8491c520da41a4caab7dc1c9038a022405a529f8d424a7aa08c6a128215be621e8554adef040c53456f58e4216ec3b752578b7e495ab79c723078256dab78c5c90edd5bbe1cb9318addb1cfc325930eadd71b443ac56e98e460f0498c56478b860ef40b99646adcf5b0c46256e58e42172494855cb8b16353c99995caa6eb13e427d93750d09572e2e595caadc70ff420191e31b2d333e3458ccea57307fc38092b8adc31e1c08a56df8a725b4a07ac09101e93ba60c68ee8adbb58c4a7e54b98e2252e2b6dd56b28215b6621e83faa4334864ae7562d89d658b2b6bc03d007618bab6ac58f26654e662759398acbf13a4b2f56d38806145ab68c4e927f15b3e0f98280ad9b0864987541d8c165072b32c8e110f2590427588e710ba23a4421966528695b2e33f86e8ad5b0b0437b96aca4fb0b3493e56c982c2157ab63d5d70dd15b1637b874109d2598ab61c6730d8e0d7ab60c673118d5ab627496acad7f1b4c2b956bd83023c2ab5dc64b25695ae61f695cea56705cc95956b78b324ccab5ac44911395ace3fa87bea72f1a2c34c9396ad631a6444e56af8fbe1e84ab056ad8e3a4802b55c1612cb15aa60bd8502ad4f012c0268648ad4b1a0c14056a38fc6081a3f3c21f0fce1efaa2fc71128bd5a860398234ad3f1a2c2258470909f00c401a85069053214c41783f08b4b1694442884e8fb720a43ed56638c16598a076c0ed02195a764308804a6eb09cc137802c8c474dd4311569b81560362b4cc00f0f7d5a5ea609434ad2b217428356938a025a4643086caad1f058487c968da58a0d8ab45c4f30dd15a26348878ead0f2f0c50b8bcead0b16cc09381c4ad070b5401653f789d24fdab30c6f12cc15a0633a8364acff21e43fe567d8d5a117c342567b810605e2b3cd21310b159de1188330a1f30584b20500fa1f2061c80740f581ea05e2b3ac5ad2c1959ceafc9640ace305ec854566facb659b640f966b8abe59a633888c69bcb37943fd566789d60584b16d65b2c814936133962d2c52493413f56658302141ab31c719118d18e614b87eb0c715986305870d2c4107f616681fcacbf14e4281565d84c22272b2dc74710fa220c46392bf0ce60d9ab2cc4eb089e157a92fc44b24bd07f613481fcacaf00ec01b8286a7f31c3c9fc53f1a79e4fc421f83f4a84f1c44a135655ab2a18b292fd25f2c81594e80b8f29030e43fa142c20d050959460c690feac9f052ca3c564d84d60b2c1c48374ac9708745f15649889e1582b23c3770cfa1a0c3b996458db215d2b21cfff2146060478e56398df60fb4b1c964189d658f2b1fc89f10864d92b1ec44b0abd58ee04280a0ac73531c3115637814607229c5c67b09090f861f083f8876f0edc9c55635a1d63ffc0bd90a2ac67402485481811e4158c6026840f005953fe12a8234a7531544a7f93a8a94f19ec2ba4e678462529a116c22d0059398e7338e630ff558be8cf900909fe4652b16c2832b160a82b15c4eb0abd58a6141958b2825589e0248047039158961868de12489588e6c58d1d0b3235ba942d285046958863a284eb1189238e0b985ad11c5587e455863aac3b1c2c38a8d24a53b1ab494e561b84e20eec1bb54b18d9a52c29e2c269278909de0b98276ac331a84359827f0c9607fcb08561788b205d2b0ac70b0e2e3042b09c64b0d71584634386f50c4149f637382cf24fa15d2b07c56f0ae213ec232802cac1b13e4231856cac17116492041fd841a07f22d4c69f0b5212e2b04d3192c0f1b343ac55498e8e5522407c21d101e58163269338ac071a8413382a3062609fa50bc4f3142d58063a1869704c60e7444e882110fe0d9c364855ea52b09ac94a55ff975a112c5c652ed89c24bb2af3c1e72b430ec41e9557b8dfa208440f889f1002) (ReplayFast.packedGroup 6 0xb046498775192a57442a58c7712fb14e4b9b497b9862294c5f7837f057646941c78b6e92f305844bbd52f06cd23661a880749193195c272482d88b215ec95d47eb89d214e473f88c68d531a543b388f324fe5c121f8c33f28790d063789386853f1fac14d422f84ae08e20afd27f0f1247aca06866702ae4e74a1c415b8b8653e208dc6a90b961dc204ec3ad2b8a02745d1870b1ab220b41f884eb0e8a0c54378897712f631dca8285392b522e04081850310b2218443c885511b25adc45f855924464aac62d815f02b619c42288c4b25ae134434f82bd0d621e0c32587bb0e7e0d04089409dab8a0a7c04e858b2856049c39486d30daa5d0204ec82d053e1ca446483f11702040c5d1870b1ab213ac2ab86f1023621fc43e88ab10ba140c29a83930e521d643698127013a14b40cf83d2813b049c39488c912f248a43ac875b0da61b542c0852f24d614c41fe951b04320c4cb9680f9191e08bc143809d2c61046e5c0810312f625dc4bc897d0e52142c2758745062a5c142ad855918b6055c0af815b0ce2114409385c7038a072caa380b11f5e046c3dd878303d60af4a3686cb0a6a4846430850297470fc4b9c48c985921c0c1a483912c4920b61f895c514d10fc61d68d592de2058490895a909d61d1414f83150de22e8cb6f870b0e6a2ef429c88bf0b3621fc43e88ab10ba21a428185012556145c20f811107fa0f6cab187bb105a223c38587450aae0fc430488c7056e2324366942a91931c2c19983390676086439f88c90c9656f45e943f197a20fc49d184670b015b7e3a28d6117b21c3c39a4ba39ab25bc40b092112b5213ac3a287230ede4b0c2c585cb0ab621f442e88692e521c3439a8bbd2dbe2e8ab78c29f2dd25d52908c3ad1ab25d5cad484eb0e8a0a7cb78975b0e161cd49088bd107261c2c0b087290eb21b4c36a812724d614c4b9382190b16171c2ad8ba310fe1e2c34a88ab11f223243b38bd3073a08c4575575b8e8a2f64bacc37b2e615bc639496f0aeaf0eb4394829f2de25d565639211157e0e4cad48a3b0576356427586f10e8a1c2c30488c710fa155c14f9705151e1d6cba8d3430b015d0e338855ea4230a7c1c99210ab53506c14f55978106565a1d1c3a3278d553e75392d6aa1f0e449144d59853e1bc46ac97432ea2543cae2839314d21d643ad87030af62e04625810307da50bc45088610a0e142427485352e3e31daa87c29f072655ac38587430c121d2437887590eb6506c36686d30af6543cba9954f06f62e4c5758689285e0e7434b826311321e3c47793f3088e1d9c5d1858b0d3e4d042ba86850d6651d4134947b050d553e378870b053e0e4ca0d875b0af61d6436686d32a1e5d4c3a186092eaa040c15d92d72a9e0aec37883ed285e22844518861100e56a2baac7430c122e4c5758689285e0e7434b8263113223bc909878f0ece0d8c223858b02ae15d2ba9c7430c1228ec53e8a2105761a24a17839d04c6226490987fb27e60d9c2748a8f02ae47dc555554faa9e330aba8d7512b8a320aba8c29f0726356414f941b178a2ad4081837b05765d0c38587430c3218243ac86d525ae353c1d6970f24d62d14a8d839d20195d0e6ac97432ea25ce6b749738aea30a7c37896e90726506c5ec82bb158e0dec081875b0af63354a62942f16ae226445182632426201c1af82eb072e55daba7c70126e556a6284873b05d5553e1d6971f24aa10dcaa795a907a95d36325833b0e7d5d2eaa383d4ae935b9cba3c8f30ecd356614f83931ab15d1638792d6ae875ba46bd57138c9618a26b9c16d0059356614f8d591ae6484464681732875356614f97430e161d1c6b99211157e1d6436a870317a2040c1bd82bb075a5c4c2a58d590a7239cc96bc6f109d214e43fd92d6ae8748a4b748d92ae835c9c9354d73a45235cab71c3ad24d553de28193070ab1533605986ad253b4a7434182a6a85f1a24a0592b503fe192caee86b2a5670fb4a6692b4a42348a414f51af85920d24198429f875a0a7a8c7c5b926861622269d34b0b110a7eba091af2dd2367c38589e713ca1bc414f8c9305a22b149e38bd7020615ac95981732e2653dc33e868128de357c2c58d0b09d214e4281885910aa145c1fe84031b2e1c9c321942f0caa1c1a14fd741235e5ba46cf870b0e861bc4562829f0a96357c274853909a62f5c15d837b231e2d541ce82632441463e5628bd70206357c27492111a164d4cb71851710ce216c28144d3853e357c2a5870b0692134c5aa839d0d2e463c39c83d5237a16249a18d0b26a646fc3b381a511ee5704455872728b2365a269c3490592357c4f389e50d42134c1ea8d0b26a6077c0f186952dc64c2435b864b088647b403a86591b2d5d061d691af2e8257146495741a35e35e4b748d9f0e161d0c562858302c21cd45eb82c9069249ac2a58d5f0a72166c8ed90c12e7f067c1ea51af875a46bab9ecd932e77195435953f38d3211243c751afa35e1dd49f996f32e714fce3ba91af0e821bc4b798ac706fe0a7c6b084e90a721c3cb608bd90576040c281885910ba1fec47393f2ad830d241c783cea44339fc91051af875a46bab58c44f2d6146be3ba91af2d825ce6ae28c94a35f160c3ba87412d8235ec563837f2e622f64b9c854b1ac214e41c791aeae731dd4b6087411af62b1c1bf973117b20d24164926aae63)) (q (ReplayFast.packedGroup 6 0x100c2e58c0482b725544a9815a92f70274256897aacab1bc4b2f44ad83ae12b494ad4230db64c62256c1d7095a47fe1c3929485970b2c18880e923fd398e93f84eb0abe19c4b1044ad8e22075c37896b70aae1d1427584ad1b3e160c56393c717b20cfc15c810307020bac3fe94b91cc6546c6f844adad6e155c0eb8775095a2d541cf8583158a4f1c5eb833f02065952a28c351069e01d426f86b6895b075c3a786f127c609c43508bd7054e0a8c19f82b9158a040ca28958b2cfe184498486b70cb6034425684e4acff0c4c99a5451a7c62f5c4f2945126860de468582eb2cfe5c12b6fc33f05720e04a1e56cd820640eaa28c2710d424d7c9dd845b28a15adeaef921d03ad5956810951b232158ae2219578ab97012402381c0aa5f195434d94fd2a0b4c3ca599654a8db1c94b6654518e9e4eec372929ea873484c5ab94512e2a22e2a02c4f32809500e22c857b2e064fe6369856ca7bb12fc23a41d7813a075c9e1d41b07264e461e983cf26c3053c98dc35324430964aee951c9d03087440f880d064d39fe32593089ce715eca704e0d872639ca6adc12103be5bea686c39307a52e8e1cd86a98b3a1aa23ffc6a10d661adc13795a9088602cc272440f8b8e02cc207431797de1c442ce920d0ecd09be03580ab2725083e04e8bef28362e0415c833f0e221bc410e880f064e323440592290ffe0de4b7b82ea83b32344440873e83af083c18b826f03b22e8c04e8c2325324b0cae8858b185a30642e58c05089e4e42007c00f03ad2e8e107831705821c440ec826f0e8e1bc494c8ba3258657442c584eb0a96343429c85cb1ab535e647388e1118e21e4a014d5b89d61d1c2c18ea7118e21f4999855b02c22a3a686cd5b27ba572a0ecc09d07e209bc378871107360e646cf8d7b1a1a2d5a0ebc7d703ae013c0ec4d0d89d60b043a38d791c1a1d4c3319363118e02cc43e8d0d2d562b1a706c37f158d35e627582c10e8e239c47088c710f219c4b158161158d09be1f9809d07e209bc1cd8d9f1ac213a41cd839916ae0b0438887470de238346cc966311ce35e4563861106fe4a9c6c94e0d8e8e184c6bc88e7118e18246c98655261135e6563837f0ea61a2cb7e8cd484df02741378c3107360e646cf937116a909beb7a809d12f60274388839b073227a44f58b570b7a1a841168d9904de5c5c563918f2a2205b40b8837f1a1a1a446bc86b726124d849ff4d798d4213cc3a68459246e4aec13094ab25c2226a6b9d49f05450c5e107809d0de2324c5f787410e2225dc1f98c8309d61a7494c94392ba2162c190831718ee4fe429c886710aa49fc46796b724461cfc62d8c4b0c964c6a4bbd46d1925103e35684112bc60a9a137c4f30aea5ca4924422d8d4216f427986130fd6103c13785890ada4924341846502da08b4151426f8d421d3422c923724e2023c1378d728fd71c942de84f30a6614a432181212be5083e4bb820f07e7170c94c420f87e625dc04e820f0fd6541461847eb8a961d1c3a6809d0de21c441608e0d1b3e357c27485390fd639fc74088f5118a54bc405935308be1a7c9108379278635e2910ce8105821d1c91082610d0938363ba96de841f027410783f192f630c2107c3f312ee027438882c1236a279c4f28d9f2e2e0fc46cb868f1c1a0d84410881f257e227c455880d11f61d9c2c5972d16aa1a84b9e8cd30b120d0485b92bb2c1a36440b681710d0600b410794132eab562c140573d8d421a3c4f289e709e61d3422c92bb0aea05b40b89511295648dab96c7112e7952ae13793090d6e00b4325847d295618da706d71713ca279c160874d06f25cb440f880d1af25444706572d85820d9c45c82612e5a2d521f8c97707e646d4b8b8ac50582027437893c306c2207c40097410b1246941c783f117ad5d0634d87250c2627943a68459246e49c40b681712dfa09a4b6e53c38d3627944f383790d6e1acc1e983cf01ae195c32c93c2a36b0b04388874d0de21dd4563837f2e72202c45391b51b325c5c1b092bf11da1d4c345868719aa364c22c861128222d5cb9ec21d26721ce419351b5958e0dfc34d91b5257e23b43a986872e7946d634d86130e9a46d2b9cc81d0f12505c1af573791724b8499c572d8d420a8c918827eae2f055c93897172e5311642c456f182ae49c2b6fcac71ac257261bf96aca36b0d7c1b0826102ae48dc2c4971687e725dcae48c8f2dbe3254b7a854b18ee13a429c91bd0b124c6494c86cd0b1616fc62d8691080656e48f691b5191a192c1f956df8eea324aae4cc93258651b2ad4c2a104ae4e4aa97c539013a30c43888767237e1a542e08d0aa7ff110c2724d799b2e30c41e78d7906764ffc5aa5505813a25ea3f5c6f10fd551463a38d0d16ae3a0e13193f29af31a84a088267290a48c4151497d84ce52b24bdc775186525de9ae897b12ee324ca828c8292ef160c741809d0de225f46188d79158a1c442758161118e596c40f897692fb0274378877512fa2b1c6198d7b06fe13aca2f497d8de24b0ca288ba309d6517c1bf95d10a9625f45555451813a1bc46118a53185a13ac1bf9450aa0b50e4a36c775192950e627586f12586323ca0e887d2ba24a6463b96b72b914e1e33587669ab31a7c35b4ba3a5861c443788d752ba24a643058d4f0b1613a429c86cb10da172c28b840319fd25ee04e858312f6) (q (ReplayFast.packedGroup 6 0x2cb25dec67b11012e4e0f383d68c5718ac58dc77519112bae12d92ec8c570274315877515d5191e34d864695d72f3419f839b05821bc4af38b4d16362aea4ebc10315d518ae04e877507361d0c4eb8abb2bce355418a8b4d2dea18243058d7f1b0a1c1432a931f0c561a6c31494b32766191a55fc60b28fe4ce24ebc1e713ae27542d995e7169a0f5c5c98351157d2e4e4eb89d50e221bc41eb833b06a20d3c97686030d6e14d434d873f1b0a235c5a8c8ab26712afe1a78a538c964bb435c44098cae1c9434d84090c85228e26e86008c1f18241f696928b5f070c0e283b101990fc656983f11529133e1fe849a87e316bc26742c38c1e0b0c3fd43178b3e318a176c351029a0c320adc1410251027604e8393062d0276107809d05da308c3a2831714a6506c5b7815b186605dcbac8bee82b71d1404e820f02b61c2c39a83a717dd0bb618b809d041e1bc4914970918562fec1f6941b14a62dbc081942f1142228c43088070a12141c39d86c905da0bac0ff837b24ee2fba18bc15b076a083c04e83f08123024427a420f82b60e9c18b820f0e22056c1cb86f1076a2afa58dc10306f62bae96d88ca957f32545638d7b0e8e0b0427581610f3b596cb368978862f0c5c933815b074e056c1da879c94fb1bc4b6f438b84c6597a18bc20f0e22056c1cb8a7d157e0ea41d28b571b260e2c5ec833f0572203c6cc8613070e1a6c18b875a957f29f4107815b072e1bc455f83b5076232545ab8d930e8e1824b7a8d61105a335434483ed112e50e46cc88990c3e2b063259312957f083c0ad83b5158d29f6378815b041e0e5c1d383b5076232545638b571b26367c160837f04c61a1cb2f4a218c125bd23cec20f02b60e5c64a8ac71b3e0dfcb5691b51ac1083e0ad83a7041d1e663099404862f511c2b49240841f1e743a1871102b60e5c378941b0f320ec410782c1062e288419f837b02060bac3fe921311964f5c0b08b4494430b045e28aeb09d60584b3788b8862f1e743888ab517465384ba88a8e841f056c3ce941b0f320ec41cb809d16122e04641820f0d2e0cfc2758c8f062e1a6c62d93430b021d6c1e2970c8f331e743a1815b072e1bc41d88d0b177a288453e82c10f320cfc1bd810305d6200c3fe92131196496458d866f0cea50ac1c9965d0e022d423ccc2c102b61e7468583b128361c441cb8b9315d61a5c3b3858b0f3220349348abf2e5a4c4c5e9479984c61a5ca0d8743103e22e492c815706f250ac91486d317a215d43048689088e1e6255fc64b02b60e5c378888d101a49a495a972d17a219545e94a7d9442056c3ce8d0b0762506c3a18711072e2c245c0820f0572323c34d86b30d36040c62586f10c96195464686090d124ad41f692d70d6e228463b84bf108a1fac20895cf18b528860ad879d1a160ec438883970de229a45108a7d05823644410881f113e22ac4068d5f2e5a192c56092b50caa2afa6c8d41b14762884465837924525d4c55f4d5f872e20349349256977b056c3ce8d0b07620e5c37888f711ea23cc6cb88ab10ba2004406881d0c961ce49a98d5f05825bdc0ad879d0762506c5758d9104c622e45de9259030659526afd41b1702357c081965518ed4d4e5348a210582495eb9693131581365e3ce941b0de223dc47a889f1002365c92b82c12e2a506c5c992b52e3a50aa92bc6f118962e0495a833f0572040c64682eb06f248a26cbc8f7113e29f495a9267157d364657588b902ae1acc33d92709abf506c388815b072e2c245c0820f067e0ae4647946d064d342e9b984590af61b4c66981b70ae5334e9fc87568f3b056c1d38d0b0e22056c1cb86f10f3a495c3ba82c1158a599c669479d9a1616243af874302b60e5c04e95df0eea324c66982c107622d5413186971abe4aecb8b84470cf622e4410881f11562034b968d970f3a364430486891139342e0ad83a726a613ac388815b072e1bc492b877505822b140b0965b2e0a4d0c685535382b60e9c3af874302b60e5c37893532d6e577c3ba8c9316aa2b146c882c11abe5c5c9d088b90e0a5ca26afcac502b60e5c6af967f2de94e8616084592e2e4aec45c88f11042207c6cb88ab101a5cb29a9c75f0e86056c1cb86f10c125adc25695df0eea11646498b55158a0b0413193532dea357cb8b927106ce4e84b94c81f17ae2004b8ac33f2def040c1bd82eaadeb098c16087110de213a4463881f11720d7c0c192d6a743098c16089e50e9a1824388815b072e1bc40ab816d02e254441b38821103e22ac463960509d2365c6af869b0fd650141669630a6a72d5434b8c93058211640ad86090e861c441cb86f10da65bd4938946f1abe4d4c27493a0adeb324c5aa8263058202740ad86090e861c441cb86f102ae0d9c410881f1156231cb0284e91b2e5d046af56b78762056ab22c2c106cd225eb02889706814ace37892b2a4af056c6498775076a32522dfc5bf08be591492b567f8c123644305897b1b2d541614186b70d66110ca89479d8e4a1fac32a95048cef098c16087470c120fb434494c90f1e19dc277883f257e573c239879d1171597e4f3835e8f3b130c3ce49e7a57a1d4a4bdc69b2e7512b64f5877513cd075e30494c882bf0864193415b813a12b40ad93c31861056e25681d7013a1bc44bd92c3185a4a6cae8870d0b163064274853902b6308c0af88670a2e) (ReplayFast.packedGroup 6 0x53143448899265e2ba47418ba0877328f45e39667172907b607e94210cca1de407e839b0e2207b410783b911e634ac9fc8a9c87731d6c695858123e64d0c67541ed8cca03f41cd82c124de2f4c19f86f303da4d949eb88cb07720584af38b32a6cb207c40082e9159307fc175c2872bba51ca0f6cbd301fa49bc332839b03da232c17583b9abce0ee2175c39b119603f44a08803113e210c1cd93d702c2496433a826124de48a417593652bce2c62175d5e7168d07b6379833f0cca0b04410881f113e200417582e912820e6c1608711101a0c9c0f68219047e0ca407e92290e8e1d643668ac926a613ac46388c30c125a8c3e05353956e50bc53d4bd38cca0e6c38882c117a628d45d68161265e0d848fa935297a703f4937866524520e6c38882c10e8e1bc45e995df27ae496413195ef147a28c4a628a10abdf0584af38ae8abbf208440f889f118e13acabd4bd38c122f4c51e557ba4522e44a178bc6aa3b099c13f466581fa5c24914877907361c4416083152a32083ca8e87590e0619945d7833f27860ec459a88cb101e55ec69a81ff0d360a1ca39c27f28e61adaa8ec20f1a6554662bc875a81fb1de407e547f81660ec43569412882310443f553f9903a4fe2a36c3b12675511e13386a1054550e626e92a4a76f2a548f98abaa70f4afc47d881f09e2166c9c388c69ae702ac27247e387620a8a07ec38f01f9081e2da815f89ae079c30093430b0d03f61c9815f06f20e6c38882c10eea34e4552932f19de03f469793b723e503f60af839306f2079c5db839b0b5a03f49eb92591196055c1308b390d4235ca07ec39302be4cbc67783790e220b0455281e70b5a379c65e84490d2a2edc379833f07361d1c18a8821103e4afc400880d11f60bac17480fd06520c9c4eb812d03da08fc08a8d270f821f8c10386090d1222741318b39280b0ec451053f982c24f5a9dbc8f302c254629d9c4bf0d6d103e1d8840ea7430584b1e5353973a47cc5d6530f83ce4b4e2d68de6a3d302148f45277916e1cdc9db456982c259aa157c241055d057e0af8779041d057e1c985690de21dd41cd87110582057c1bc8abb10134cbc2758a952dce1a542ce974682bf0e3c1c9856906f21dd41cd871105824cbc93b93d724b205841308263179a2d3419f89410d420ec43fe82a31012057a93bc81f104620043c58941179a5aac5d351f38d2a16743b351b595222e8c55b4d7387624cec6b981c4a30b0fb45eec4bf2b9d2f4e3048673178e5a3c5ca4ac9911e1bc427485392cc6231c39f86090c964c3c56445698eea0e4c2b44bc58ade1b4c3ab49d78d2a167c3b34569871e15a233bcd9107a915a633b874d06f216b40f38de7265e275c35083b1264e099c98482a705460f5412e958b293e2b348f9856893af1bc41cd8711058218ac5e989d717ba2f145e04bdd87361c444a087fd11de484c3b388cb0b3e2d025e9cab1152a2f16274859f2e91250637882c12e2919de1c785a706f20e6c38882c1062a079c997867726760cec4cb8a212df625040888a4314520ca496988ca94434cec99781e70b4e1d343508a2104ce4a94a4c82a32b9a527c2b4d4110ad207124a0c3152676265c99785a70736356c4a08353178a54749eb867b2de119de1c7932f03ce285c2d384f30aae1bc41bc839b0e220b041e283b10c562f745218a9514520cfc46586771042207c5e988ab1002203417483272e5a07fc10c8ad30cb2097a5eec39b17ba250650b86f10e222e6458f833f1196250440f4bdd87364cbc4eb81e70b4e13cc378871108922f149eb925902ae19a4131857515e619ec19f81030d6e49dc4a084bf021e2104238817d1f952f1637887111042207c44f88ab12820cfc39c8af326724ad45f1897b17b9250640082c124ee46d4b7b869b127e250435b86b30cb24bb24ebc6f105822e9c596833f13ad2136a9f88ca8c571a5c5e241e98762071200fc7750c56027400f81e91099379e2bb88a2909b079c1cd82c10e861c4437883d70676546c2d695e7159a36442bb84bf09ae17cc426918506f6040cb7b8de70ffa4b5c90988cb168146161cd874315e62f045d396f50a72167c756484d87360b043a187110de22ac45148a95150a13a429c859f089221348c28ead051e57c2566cd5f02a617fa0f4c01f0c560c5404e8acd03d22e4c1a9825d0d7217dc96392db8cf61aca566c09d0c56007c1cd8711062a1bc41eb83d306760ec4566931b24ef169c27982c100e21524090852b0a5a1c944728157236a207c45c836124af0dec57951b58582200440683272dee592c5794acd8676285c2d384f307361c4418a86f114521a5c9978a95263619de542844905821524090852b0a5a565436687250cee2b4c566971327d5365eac582a49443169c2ff94e52611265e035806906a5007e3158997003d0bb62bb93451abe17fc36986e705d9007e04e95e707360b043a18b9306760d441a785ad03ce357c2bb8bd32cae3644270801f25da4f3c4e58929144227ca6c8c6b92b36180a6afc5ff2bde18024cbc62b013a579c04e8a170b4e13cc5c98351069e079cb2b8bd109c2007c97693cf00920134494899713e614cc44b872513f52f4e38886f1121a243c5428a2925da1ae4301864b0a6a4fac39f8ad311ae1a6cb9d889f256a2b325e8c6b90d6e180c33e869b0a8e52b432f4bc58d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x4afc339889a845b0bb4107853d0de2007c38882c10e8e506c56d822d1ae2152c27487eb16d20e64b7a86090c163a9c6d38dad0e0a23c23f5d41b141e28341d893090d424a949a184bf09b6137c68f94510b260f540e681df0bca01d444a865d0cb23684463422d803e0bb4449941b1b1a11643a68a0f141a1c44160927102ae05b40b895112af6208440f88ab101a08b45b483992e5a36b434d87eb0d0a09a4b18422d941a283c22c92712a2205c40b692bb09e61d341d886a1231e08b43428d1f1b5a1a44a55557b91725bf45b44893841e14f4378801f0e220b043a3941b15b6283450794c50f3a05841cb83991cc62da444992a5268612fc26d8d1f28a2163c1ea81cd0bc90bb6a6a82eca9bf0ed494c42eda91e007c56d81e729be363450b85ad071e0bb2a6fc01f291e1c44160879d073250e45b444b3888e0ff42e584d109651dc6160874709d60ed496187711ad2172c9f48cfb29bb21f4b6a54c589d61bc434f869b1a3e36b4b9096d4a95b16ac9a254978d3a1adaa47c703275524461da92c282cb16340b0940c82c70114020851a801f05840b28163122a2444007547789d613a46ab5405a80a2da2a39c38f279e0854a5695dd050e09b4ac486b6a8e30fb49fc54078caa18b2352c06909c910463528410a783169c279845f0b72537c2f993c0a433112490c53f98982573a9dbce7f169d4e2e1cc8af4853f087414f9604a70f0ed4a4b532985824ca2575d41104ce4c9c9af86b30d6e2baca4253838b6253429b2c26306bd4d4ea0d8bcea567192ca6e520d84d208ca8dac53b1a4d36460ef80749a231624b8c4cb18e9a184c353923894ff1a2c3438a7e88bb1a7c22e4bd382c256fa5e8c68b2d692e8e304868917292e669978d10972b1d1c34b826311391e760b0879c82bf1d6436997092786057c0d5948e971b506c3ac82eb07ae48844cb956d004609a4050920494f7135c2da86008f3b1d1c37884eb0f3910f62a884dd088a10f49c594e694eb4e0c3b34a1fa3e6167490648b7862625ec918484d8092048497641ed9b220f5a00fc1ed0eea1de400f820f1a71202e10884db0cbd199626892a482bf1a0c33d8465050603f6a3886b6803f07b43ba815f003e03f426e92a514524d0c3ba81ed07361c4416093b711ee23d4455880d2e5a0ee456940fd83da007c07e84d703ce16d42c3860081fb1dd40f6815f003e2aec542839b0e224edc54a88f30b3a49fc9118aa4803f057c0f687750ef203f41aa8557003e2a92194c35125d9057e997815f116e05840f6877507361c44160866509ba4a9419488b916722cb437884eb2cb65aaa194c8b702c20ca2332c8b703da1dd41cd871105820ca41b386750cca20268f9859d280d19966588cef0de258b2194c8b7104621343c58a7482bf057c1bd81ed0eea1de407e839b06aa155c00f8bb7265e33bc34a832911ee23cc44f866508b215dc26e9675090a1adc35c94772bb919963a38cbd05d611240ff82151a7e182437786890c4222d4325826326122ce2194d32f19de1a544df89c10e22275c3b38d270b16079c1eb8351069e4bb45e8415f82be07b43ba877901fa0e6c38882c106aa2a943788809003d057e50f84dd254a03f43ba81ed0652199495f88fb10461e2c40f839b0e2222dc0af8161101613acba14a758d8a5d0a332c39b27ae49640b082630cc9287e19481ed01fa0e6c16085871cea22dc0b08361040e213245bc1ed0eea1de407e8355003e34ba426c1ed0eea0e6c388881f257e23ec4058d2f23e633ba405c1ed0ef203f438882c10e8e0d54378801f09d6231a194c77903da03f41aa8557003e1dd41cd82c1065213749528b3904c64964410881f11562034b968d4507731a6c35b43298eea07b43bc80fd06aa155c00f89bf13820ca417582110b5a079c1eb835b86a24bb45e88d90865307b43ba835b154a0d6c0f6877501fa0e6c3888bb70652202c95f88fb07721374952815f9a5e2ce48f9920319de162c0af43b981fa1dd40f6835b176e0cfc194839b062a0ee2405c39b27ae232c0b08665abce2d321dccd2f0b0e05848c691a52162265ca8d83c928ea594a194c77503da0d6c5db83b9142e137495286f3067e07b43ba839b0e220b046938b390d2e232c40f92bf101a223c47d832913ae1d9c2888cef0e7e0fc6325931e87731bcc19f81ed0eea03f41cd82c105d607fcaf382e9109a2ce21adc1ed0eea1de407e839b0e220b043a383550de2007c2ab84eb2dce202c45388f323e60d6c52193b703ce579c2da84d714521804465972d0b0e4e1c1f88ab086b71bc427596e711e647cc3ba874702c25cc4b168ba726862e620f6c0fd284207b43bc835b041e2ebc1bd8a9c86b703f493781ed24520e6c38887470eb615e41dc866506f62a6c54f8a770c121a24225932f15121a548f9859d11ee23cc44e927f06b61572332c75b0af249bc9148a35175a57fc5c68bb102c21a2430496012bce2b921dcc0fd0eb615e43ac86eb24de07b4914839b0e220b043a383b906f6199430488b709d62e8ca5c889910b24acc9978a74916f18243ad85790eb21bac93792290e8e4d4c53d94c511321a249978a1f1d062a32332d32f23690ee63ad85790eb21bac93792290e8e0ee430495df0cca13ac46388b70d9621f444f886112f24acc51846658c121d6c2bc87590dd649bc3a38b912af6) (ReplayFast.packedGroup 6 0x4ca4a024893a65e347c22481e7141e28343a39473071e36846d395e70d1a59745b4882126510d6e5078a0d15b60de41bd83d717d648841ad484982062504b4e96548fd7003c3cec57929c118369a491248b571c4499482c310421ce45a842c385823a0499441d98b5615e43ab8cd30d9a19eca5f400f83b21dec04e94d5001e07643bd809d03da1d442c386f1003e1c4466689db13b22af4345837f0ea6239c4708801111e484c4a09329179e2d3c0f383b111260f5419d834f06a2294c39f400f83b21dec04e94d50e221bc40ec877b013a07b400f82c10e8e003c1bf87350f3a3a7c5cd839916420e3caf3400f85821c4400f86f103da0764275877b013a1d442c38747150e1a2c33981e7159e0f943a988e711c2231c43c82c30c1a3894007964087cb0df4a398a4483b30f940ec87eb109253541f247eb99ba0f92246c3b509191dc6a0d8b9083b30f94378871105821d1c275877103b205843ce83972532162c3f5940c83b30f940ec869d23d633760f6869d076a47bc98c85810d9a1d5a0ecc3e503da0b04542941b14620cfc34e8711118247bc53c85810a9614e40ec477189d60f940f686f10e220b043a383790d3a37940b0879d072e4b0cae892992c12162ca06887d283a1dc466e4de587ca1a741bc81ed1cc637948f5c8c10ee347bc3b84e63950a37963ad87590b021b34426c5b72545200e2db809c87cb007c6f28d8d003e2af4731874903da33344ec86f10e2255ac9a9833f0206250440187fd100a201c44f921310c2236c9949655169e355c35094110d661adc32592b50e7e360429a853d274625ec32e809d0bd20f94426852a9d3f13ac3a3816121f24f6cb394de583da007c38887471d3e37941c7839315b61cd45f54e9f8e8e3394543941b0e6a2e6a731c37b26a537960f6801f0e220b043a3831509d619cc6f2879d072e0e649268b6924522d726f2cadb24522b3a6d0c3d70d6e332e1a7832887e70ed41f948498e2207b4107853d1182152c37882c10e8e332c6aa857f09d23a9c4638849076a4b0c94c8d850b96237c6824bc999ca1bc434494711082223495a83410c9623c69898dac912714d429c85ff0b6616b46ab4771841e14f42ab81ed0afe13ac378871105821d1c2a588930ee119ce378867291273a9c9cd937c901b110427246738c12183c1f6868924ed1236b03876e88af13ac6bc87530cc6199c463887d23d507b622b88f108ae07b438882c10e8e0ed44608673091a083c2a5853d2532170c4068abb0b063554081954e901b115c1da8315278519ce22b83b511821bc43888315091a083c2a5853d2786224a246d4d508ad12262db929883b31bc4753962103b1115e406877b013a007c0f3845709120e64a1c92d3169d122622b880d0ef602740f381ed06fa1bc400f92d30ce651dca2f4457901a1dec04e81ed06fa1bc400f87110e8e13ac39a945f28720e6451543f789ba1224246949108ae0fdca73480d83da0cfc378801f0e2220345e4820f0a7a368456d837b12821ff4403921311b64ca439f8e7f16d1368629e81ed067e1bc400f871129c215ec55e837b12821ff4403921311b64ca49db873e979320340f6833f0de2007c38882c10e8e079c1168adb1b1a040c4a08577142e16b43fe8d5f159a35c42ff814d09d23792508c5ad1a1520360f6833f0de2007c38882c10e8e1cd4406820f0a7a28445e48da124ce2b3a6d0c4eb0de21824b1086cb0ff6234443087fd0e7e3a7c2804bc989d61d1c1bc9229159e18249a186cb152e1e2cb6a4a1185821c4400f81ed067e1d1ca62853d0de24d0c3598d1f0c965b549ca873e901b1d1c0f687110e6a007c56d822d872649ba0f6c1ed11e208b20f6c22d0ef602740f6801f0e220b04522837f28722bd41cc879d2d5a5a1a116c1ed0de21c441608747045a2034508820f0a7a0ed446083f31791342e22c8d0a97934b0c5e48bbb0c1613a494c88c50b16172c43396d31741342e2bd8cd2942316dc1da876f0d9a1b649d593451799203611681ed003e0c545f58bcf1a164f0a116c1ed0de21c44160874709d608b4508820f0a7a36840b0879d072e23042a58893253258242c583791019368627582c10e8e0ed49619299147e172c9f494dd1465284611684eb03da1c4416085b7277a4dec508879d072e0e643b78af30d9a4eaa508c6f10e220b043a38a3f1422182c10e8abf07321ce4af8422d83da007c38882c1062a29145f5879d072e4f0a0f6c22d0ef60274a6a81ec91e31dec33bd4d5013907b63bd809d0de2007c0f381ed287219cc9698abd169e355c1bf83992d5919cea1c84dd0582285c55e8b4f06fe0e6435b86b92e721a6c32588a72672361a0f6c77b013a079c3788711058213ac26e94390ce607b41bf879d02c20e5c90f858b0ced07b63bd809d0de2007c5158ab3073214e4a2f837928e61adc99781ed159e1a3434d8a970b1656e456a467389d6079c3788711058216cc30185350ce61e740b083971cc6234435c8895ae9a4cea339c6f1003e1c44160874714561adc35c869b0c962afc56a42ed90fa220c46392bf0ce60d92116c6f10e220bb4107853d045a0ed4460941b2586152c44992990b96170c68285831aaa361420184af239d224e46083b505821d1c2ab84eb0b063a9c463887d2daa1a7494c87710b96059454a480d8ab61fae43e8883118e)) (q (ReplayFast.packedGroup 6 0xe4c1078ca28783023c63d83c10a6e31b21e0c08f18f613c43a282d3193e1de43878ca3076a5ba4a0d960925322fc45c283790b960ae419f86f318be2f2443e94270fd6182464b42d399420b4c647877b193d0bc61e0948885a70b4c16ad4d5194509ce08f834d066508ae2d69344811f23046518273192e101c0478c9f0eea506c650408f98da2e1437f822b190a29b404788c119465c1443e885d09d6040c281850707d620041398c970c5e327c0ff877519421cec3ac837905e108ae1158c8f096a15e416a44b5896a1d5c16a44b584e6325c4608ca3080f1c04908427384e6506c16a42739182328c139921085ab32844608ca305a71dd464f427398da2e14a70822b191e2304651808f04e6079c369857d112a1d544698b8c84e71bec9d58757189a15e41f68a6d190a040c2ce922309d65a5443e422b918208aa067d6d5020613aca95408f811e321462f84f3019e237464785c50457101c65140cf98be32840678c8f0b8a1ddc65140cf98be023c64285b90b8e22540f384d70c05023e6368c5f0b8e023c0f384d7019e29ea047c08f17e2317c2e28ca30e2e13ac2e38e9f191e164411582730ab21e2c47c8767073e2c349ba87fe84e7317c2e28ca3011e2fc438b87771942164427587451d3e26044c1867128362e1415c86ff044a1b2c479878b0ece50341cf81570d3e3a04586422b8b221c5c2758745072e1d9c479927f0ab219c43bb8ca1044a506c5c2422585721bfc462408f98be0eb404740cf912a180a047d1df1946049c2e389811306023c3f7853108160b5416980ce811f477c65181270e52171c4c08983011e0954112926b0dce0b54299840b019f00b405881c903ce12d2047c9831302023c8ef8ca3024e171c11a8023004e0b4c11592550a5609cc0678547096b323c203c779193d09ce09380270046171c0bc81c484571ca40938333130626042e38407019e0724056834d00e9033e39481270666171c0a7807503ca033c0e581790aaa5c7a047c1270e52171c35680b3077e482c0e4921f04e608ac11382ab28a6023c15342ab82a201d421b8441096909ce1df85c70fde14c4155840b04e65a0a90fc0b30d5a035c94e5211a422327a44acc9f2706328c44a8c4d0afa484244ad3831946327c63686f10a6a119c90f8c85112a4cbc1f58c5f0b3a4c3290fc57924231dd465048958a6a313463684eb193e1bc4385921118be1674b828a1f0eea4e6443e83971942325c3bc888f26fe22546475211993e1de49978c8e9d3f1a3474f8b0d0d2e328c904c5c9250d47ae011802702f13a7e9b88ca30d2a317c059868d04ce0ec41534e818b8e02cc1d882a70542072c0fc82732412578a733c23f2aad398e3de87e52925389603c80a49bcb0f941f69696900b48444024d9788aa13442424cdda44a4ce266cc74526fa13c49cd4bddac361b9422d89e6979313c42cc932a977b05842c7950896a31a841338b5097231a841338d9705052d46baa82a4944316649ac49e78e9e4a7a4ebc6fb281525f63a692389283061cb2848db8e9a59f246cc74d246d16a626b85a8823b017408e4893871e25f2424c71513ad1e663a687988b570eac73344fd8df650da246c7492db50f9637d92b486531be49f0400f9126003a0f6c9e727ad003e46d877b013a003c378801f0e220b0427e848d03da1a2c1f2837f0ea6239c470885d1002484c4a0932906522d0c57a85392d8a4f2c38285ab16c50ca644792a52612192c32e86f10b5a079c1d8933b2c4e0cec39f85391786273419445ab87d653d21f2c2c115660f943a988e72d8a25ec56a41ed891a13f446d801f03da1dec04e899b13322a1c664837f10925ab45cd839707322c840f392a526120f5427084e30cba2362246c4fd11b6007c0f6877b013a1bc438882c10e8e16ac345848d06fe1d4c47488e711c2227c42e8801242625049948a2116862d7429c83ed27952886af3838f26125aec5ef448d9566123456745ab8e8e2a1c66c8cc906fe182434384e924a113f646d801f0de213f41bf8b51144216ac345875311ce2384400921312824ca4a398af48b5728845a888db09fa0dfc00f81ed16420e642d5897b19bd2d4646d84fd06fe007c0f6877b013a003c3788a2116a21a2c3a988e911c2227c421921326522d741f6834116c61a6c9e08b2f2766573a5a8c2c119b22c8434383990715288646d800f0ef6027418a83b12bce0e3c5104a53871e2f9227ec8db003e07b43bd809d0de21c441608747150e1a2c5298acf07ca1d4c47488e711c2210c4479213265228ac952930912f64cbc25f864b15aa2a5ca0e95cf09fa1cfca39833f1489294e46d801f03da2a1c3458913122e1dec04e800f0de20b040f38a5314560e6413188972cbe2b541bc837d0d3636845224a5387da1a2c37895e706f21d4c474889f10860d0495a8ad50c964f0435c8bdd152d276e5a08b6108062cb246dc15f11270fcc007448d89d219ca107c5c30919057e1ad820f003e057c4498da715b607b42c4853d001e1bc4388947317d60cfc4a08849100e35c446d92bb177a1cfa449c2c10e22007c007835b041e057c0f68ce50b121d1c33984e91ae216e45e48d1e82bf0c540f6815f001d1fae400888f05d24ae439f415f8726057c5c6435b83ce003c2d6801f0fd62b6c0f68ce5062a0d6c4498beb128221243fe8d712426) (ReplayFast.packedGroup 6 0x36bc18382fd06b6362217ec2c10e8e1c0c36680fd1b5e21346cd8d4904ee1824375842f1ada172417e442f89d61c74463887d2c42219c275869d0b1a14dc66c96d5117a145c67084b31a350c1eb748c4085fb1b3438180fd254636ba14cc70301fa36bc36696ee81fb1c0c17e8b6501fa0e7c1ce846f188103f6381877f1b120a6465282fd16ca1a5c07e87431a9209dc30486d1060e346c34f87e92c9a4a2c0ab842e8fd31a249458ce0860f13ac2ce844f04d659341c4925b02ae0c1c620477f8e060a6465281732c99188632f86b88b5313ac1f685068987577435b44618da61b342d9853285331c0c17e8b651a921b5436986cd053231041a487eb075a49146b6811108c2166c2cf8d8907e2346a230c7150d2e1d9c47a88692676153c6cd43f188be51bc2e081ad0b524d2c65042998e0603f46a482770da60b0414c8d1b08c213ac6c4946f02ae0d9c410889f2686338465083f107c9118616087170e060bf45b2874304ee182437586d3118e207c45c815728de36240b08ad685330b0438b87430e06352413b86090dd60a646b684e9273e212214cc7170e060bf45b2869701fa1d0c6a482770c121bac230876723e6165c6c48d9b0efe285c47e8ce10fea0fb4344844927e622d444c92190fd213f41f284c3092e092c15a829888c30b0438b860911ee23cc40e9621117236240ab9271088e11645d18ce085fb1c0c9f182fd0d9a352407e8ca508c218846c486d12df9188631094391b35188668d96d511064afc64b8ad7188205841cd964488c34d0c17e44118982486217ec70319c2188413b86891a920fb49f18ca501fa1d0c50189ff0c121bac369846118821c5c1608b8d05fa579c2084b8d8e064f8c6528ce10c42118462082c10e2e0ec413b86891a920fb407e8743140627fc30486eb0da64cec208cd9b171a327c6d48411080e1d9c6c486951a3632862c4949a8823366c2c885950b2e36246b684111a35327e6cd868f0ece16442ca85971b1235b48c78d1a971b1a845008a0511ee23d44798843118e20749fc84e906ce346c6b681571d0111861d887031a921b543668349171a5b8cae0933b1b5235b49aa81111b361a3c2ca854f08c21d9a310c7031a9209dc1f693e3194a1bac36a86cd072e0e6c6208349171a5b8cae0933b1ada4d540888d9b09d2165429b943f0a9d10be92f8ce0880f112c275868907da1d0c30482d524464e6443f887d113e210c44e885d07ca11cc235868f0a0e092c21780c50272101a183c5610e2e57d207ec38f0e060c1c5b286cf0da250443508d4901fa362427586750cd2098413b86eb04fe0a0c0ff809513ae3384ae984791a361ad42ce864b0ab2531c31049d787da5a5c27e43078e06275c620871704c63294b268157278e0e5c1c48d4901fa362427586750cde09843a182770da21b3c2af8a1f060e21fa4ebc70304c611beae28ca4860f597468d95d319c103f638180fd194a0e0c38180fd194a1b54130817306e903f633a866904c21c0c6a482770da21b3c1318b650d425bf4a088ce108ca0fb407e9485050607fc04a89d7114221149d9846e81fb1c0c1318b650d42098418380fd0501325e1c7834907564d8cae081a1079907b61bf839b03d9323e1c18792990b14dc6b64c7b85fa0f4a636c3e526061d4a62fc6eb0ea619dc65389ef86fe2b6233bc3a7278d0d6e1da95b684ef1c1433b835b18be35f44f689ef0daa0fcc6d287771b1e16b46368c99070609da636c6770e0a31ec5ac835b18be35f41f98da50eee363c1ce8c6c98f71c1433b835b18be35f41f98da50eee363c469c1e70762234cad04c6d86b61c1433b8c5f1afa1b4c565837f0b5a4d1466b868b0dd61d4c47092132d864db49cb815728de343a62fcc5f0e0a19dc1ad8c4d1b4a1ddc6c781e7071e0f4a62fc7050cee0d6c6268da50eee363c69e84eb072e0eb461a8717143e4cbc68746778cee1c141ad8c4d0eea3502626c6cd2bf52fc635088d897330eb4ae04b8d86920eac5c6436d88b215d20bac36d02ea09fc106927a971b1b543669676970b0d2446ec1e726291e4e1d394ca8cef19dc1d393c70ced1ab699d809c8cef1e4c04e870506b619dc5c2877511ba1ab25c2c67706b61c143ba83ad0d5919de3c9867696b70e0c1b84b0d8b864a42536c69d297d2846a2382270d6627ce35b89838886197a4c0d5e711a70bf499d47938ef60d6e38287030d9a34fc6d1835b1b4e4c641d483af0f250d6e38287031b4634fc1ad87ff8ef202723f5c3492dc50d6e38187051b4634fc3ff88d319360d6c61b87eb11bb0d2499d48d38e061c146d187ff1b4e1c2c4f989f11a7e1b541d3838307464eec4718c3716b635fc1cf84eb143e2e6244ac59b2bea22fa3ffc7030e0a1b343ff8c9b077a16dc3b747ff8e061c1469f8da3001e30dc2db82f08fd70e9c1d68c9b06b630da3c9cc37001e326a356cc39001e3272329c8ef109116e62608449276112d6911887f1086112c1f68689285a4e62203c7930ca50b5691194c709f90b4e21b8416841f110cac8408f841e323c16a808f18f60764642859b041e323c1698c6d03ce506c5368b850206327cb2a885910f2488c5e48c4d18be16d49c241d9841e323c169808f18f628442d6857903b23134b0693a31946325c63683f907da472c2cf8c5f0783117c669420f85a60f046428c9f0ef2))) (q (q (ReplayFast.packedGroup 6 0x234c18c82070da6162c9a2829f01fa1d0c13b87030dd6007c5c2860917fe2bf434483ed0892098c90c878f097e22642374317862e31fa4c0c9ff011d22ee32688ba8d5b03f414f8779265e02721c1cc890603007c613420781fa1dd407e829f06320e0c2c8809d0b3a0c0400f8703040e327c604896312c2079c34f8306840f03f414f83190706164404e8703040e4b321c1c0fd0602007c14f83190e061b5461387eb06920eb46aa85950d590c0618c80fd0e0619dc74081e7163616743ba8c632686161c53d429f81fa1de407e8775060203f438186d51302304c00f8c71053e323c697429f8e0603f4609801f18e20e0c59c839f0d2e27044df83190b1609dc36a86cd0b3a166c6778d27074e2d6c9df827502d605bc130867d2dba00b46a2840b053e028caf149818e060c6436a89811a5e166c3f58d2693031c0c36683190daa1b4c3f583ad1a4e57042cf83f119dd0c0607e8703060234e49f18c71003e304c1d5898091b331ac00f8c0e863303f43ba83188fff4c1426543a388b248549384319987a14d41d1870311b234bc3ff8cef0d2a0c6407e870b0ef234e40f384dd287219dc3018b3918e22a942d9839d02c222546934c3d87461c0c46c8d2f0ffe33bc18c80fd0e161b5436687791a7250e459c867718e2007c1ce8c1323e61fac1d695c111ea349c0888869255523661d1831901fa1c0c369822b1b411ffe9a1831887470c6438183a30ffe23649a18d04963f318c00f8c0891b31b4c18c822b1b211ffe1d180fd11b21ffa4ffc01f1879236618c80fd0e061b54369822b13fe35543f58c2711b2007c1d38c8893ff1b4c18c822b0e06137434a80fd04ee14e427495b9077236121d1c9ff01fa0e8c3ff86d50fd60c6407e87032686302400f88d9074e318a1d1c31913fe119c07e870b0e061b543bc809d268650e45968cfb152a18ac58f8895073a0e7c1d18c62963f055c0b08c63074e2d6a4ffc4eb01fa1c2c50f8779013a0e5c46cc1e718f64cea1e8c69b060d0c8e9718118863303f43ba91bd11b23a0446980fd04ee1c0c36a831915fa007c5888c8f163d0c668de88d901fa1c2c13b87030dd61a5c4ff853909d20c6400f839d17fe1d9c1f688f510ba140218cc8d913fe13a407e85390d2e46f474088d303ce1c2c3a182770c121c0c37586d50d9a3a7c1cf876711ee23d48c78869111e231c28c93a506320c8c1fe873f0c960f44ade808e87a31c0c36a86cd074e0e0c64793bf04ea0f442c3867d29fa4f4c8aa4e9f97ea2ffc6479711184d27fe8de88d91d02079c07e82770e06472c4ff8397073e3a7c5fa49ff8e0609dc07e88d9237a472c4ff518f9156227cb02834117fd27fe74088d903ce1c0c4ff918f18a127fe07e870b0d2e1d9c4ff88f6a3971a5c3858609003e0e745ff8c1f0ece1a2447b889f172a0d041f28449187a192ca148c08a37b2e1474048d99d022e1407e82770e061b5446c518f874e3a7e1c183d291b31dd43a18609197a304c344801f18e20e9c9f18c8f167234bc34b844b11b13a066c880fd0e060c046d0c7791a71303600f8c0c9b231ffc07e4d7f8a7a027266cc3ad2e552c7e58f8b4d1947488c9cc887f0e6e227c1f243a38e060e8c5ff93431811317e34a86971605220636986cd295d10462248ba286031dd407ec0fd08221ddc4408c4d04ee03f434384111a96317c47488431afe3474a388ce311c221e4b6a8d8b071e4f1436896fd16ce1a6422c921311561b5434d95dd1b560c04108823519b2310c38d821d0c76100c6518d6e99b31b5436693169103313413b80fd0d0e10446a58c5f11d2210c6bf8d1d28e2338c47088792daa362c56c86d12dfa2d9c47587cd2426239c42e889f0dd6582c653837f2652310c1a48cd903fe2204b084cd9871e0a1c184809519b135fe9a18d7e99b303ec0ca819702ae33626bfc69f18be23a4421889f189a03f46a582770d0e338c1f684fd07ca07fc325838f0d6a0a1c25f809508e9317e62680fd04ee1a1c62f4d3fa98251c266cc17b296e35bc29b944299471fac93881731886055c45c8ca6882331342088b0d1b39327e36a87ea91b34efc5ad826102ae4982208cb0d01fa23642088ac2992f0dfc56148d981fa09dc3438c97071e327c108830113be278c46c82830cfa1adc1eb84df09b6364246cc0fd04ee1a1c64b8d37071e327c10893c50dd61b4436782792ba634243a988e911c2227c43c97051aee5bf446c8b53019a1a6c11a8ca1090211ba650d16d1f0a0a3c8a44c9f8dd61b4c14395dd04fe48ac1338c9115862d4c1ce936d02ae058435b8d772b4a47ea64bc27701fa1a1c3758b0d1a6e33441f6838f192e31b43a9864b11d2227c42184fd03fe0a1caee809527ba1ad264bcb0d071e03f4561837f19225934135922b05060c04a3a80d307ad2e3622586952e0a597443f4b0d871e079c50ec7050da61b4436786cd2cae0f5cabf834f06a2130caee92ed09c21accb53865e8bf7161c2fd4a0395f60e6c58749ff913e09dc37588b5871e50ba3f4c38f050d1dfe1f68687286a59943a98185031a590498385a88967055c2b9446f871e10be50e84c288230dfc33b8c9086b7098cb584307871e368217ed25326650a661f68689082103f614c870301fa36bc34e8d490d9a21346cd82fd194a0ef458696e50b0635b42a5853723790bf638186cd01fa) (ReplayFast.packedGroup 6 0x236e27388eb11421a1c37a939d2c312356684934319a1146e34486f50ea5123627386a111d60244648848d1b362b0c34386f50a350e8e27386a104ce4c2435b84430746236c9a186130c22197c12d825716a10e8e27386a10d6e4c24221864b04ce22b447589e313be342446a96fd1962185430b8d9528b20e8c6ae48d599a2544c1419205071e366c5ea80ed1585139e4568b5311aa30bc2738d9d0d3a1acc325933912223652273c09119222d4c46a8c2f0732208c16088b902ae4ca41bc88f90d2e1c5c3b3858b143a35dc3a68b0d1aba2124684869f08be4d0ca3786d90dc6139c34286090c1609a46c7952f1b292c368fb84f30aea1a0c33d8b0c943b024464888d5185e208c40588b891ab23e4411809119225ba46ce8697073a23546bb8b1b143a498a58dc09119220adc36182bb0ece2f542cd83492dc6357246ac0911922235415d8bd515830d241c783ad079d23560488c912dd236741ce869704c623e4411926326ca055c1bc8ac11b2a182c38988d50b16139c2ba86830cf6117c586c4592a09139e0488c910e8e1b4c273942b0d9634dc37b8d9a95835ba46ce88f913c6277c34d897b0d66363c32b86591582357442487151a121d9c9a0858b00ea047c0ef83ad03892b061bc809119221d1c8fb8d090f3633448fc8c971b351e6e304868908921e6a50ec091101632424ffd2551ab9202e0b08ac290130e5c08d429787324ca410e9323052d1b06b74939088b7170c355442f84ba0d4a1c4c6d50eb10dbe43c88ef0aba156c33686c10ecd0b2e3489264842b113c77842138dfe040c17740ed8d1620ca048c09101da363cae28385074e48ac1e7821307a503b61c2820d1b3a03b4ae28c2f243a0e9c165821516a50b2e1d395c501da493210acac301222f541cf91ff1b3616141c091a4841b0ea494a40ed95860244135874f13c6277c69b820d0daa0adc36d86e505a2116c0768c2f0506490410a8a251b3908560488bd50dfa18243a18717042a35dc27588c710fa5c1434f8d08842b02445ea81030dfa5c0c6cd868707021d4c80b88e9090210ba106c26b074e0dba0bac0830059024610689e30712277c04881751aee3344b26826b04fe08546c7815703fe1a24b1c8d36841b593410681731aed083634e8d9d0d363654389869f1a124f1c1cb964d02ae47cc479927f2cb234da048d3c701220ea46ce409193be278c1c4964d01fa1d3c40487130e2a1c5c6ca8d5d185e0b2c30991fd041a0242404c3891012184c30886b72456202c3594809a78e59344f189df2c2e35dc1cb815704d61d3cae992411a12111c40449c18e9a5a2a478c6c90d820e74412926291cb0e5c355948916a60e6461748d39afe367429b8d6e916b071404481c8911b03f401d8039061d220697a92f08fd70b243f5486ba57a0d92420c2c901fa0d241c7962490631a44adc42998c120a623bfcc1f001e31fa396c0431ccd1c1634e86b08e07529c3b9465186fe597a2a7c64d28b107be474889f2c2103f662680fc82eb05d4b2641d98d32113c94040fd83b207bc07e87031a9a1dec69d81e703b207bc07e87031a9a1dec69d838f1439146e1bf8752885f227c21743fb887210521f8c6930c6d0f863448d3f07c90c663a38e8284ef137422c8577090907be07e8b0d013a1dec07e81d90e0607bc622800f0cee32a20f7c0fd161a02740ec8703063236340f782770dd635fc275937919ca4d0c68f96d510fa21a42c786d50d9a2e643f581112da235c218cc1d90e060c641f08c4486331c0c0ec80fd0daa0c621f0c0fd0e060764586809d0da607bc64f8d710e1e28343668b99075a0d248d7811107e2347c2c9854f10d622aca2c8dad0d3608a41ea86b30d6e195c0a14319801e323c654430989d64de20f7c1d90dd60b7413b80fd07f60c2428d83e1063207bc3bd8d3b13861b3434d96a703ce0c1a0f7c3ed09d61a1c3a086510e5a1cdc339850110be216444f884310f213f43bf8831286a59040f780c52d5e08121f0c64d19be351c27583ed0e6e0f84280430984ee0fec07e864d03b22b04382827701fa19340ec8ac106124cbc68c430987f609dc07e864d03b2146c5608cdf1a8e0fb46c3864b0dd61cdc18492db258e35ac9e583e190be227c45a430981fa1cdc1fd83e1061105d60ba93c68a370fec13b80fd0c9a192c0ec88411a8e1a6ca73851a90830fec07e864b0ef653a404e4803871e33623b1c3a704e91c163bd8d988d5b1c3c9d2451b8ef634ea237c593152d057e654815f18890fee0ec870301fa09dc325864d11e10f862f99612861309dc07e864d0c960fb4344846703b21bacb0984bf0bee5ae44208843111a217447484fd0a124f2c3a981ff01f611bc1f083790612013488781891226332a1dcc3b915a90f860ec87050da610cc1f083f907f64d3c237c6cd110256f46b5431983b20c6465f80fd0cee314c0078c010e0633943bd8b8519a90f46088851a863303f418c83d10ef64ef42db8cb487a30c6407e877b10064ef218cc0fd0e0632f433b8c51001e2ffc1d792c2862f403c792429f8d124612103d71f24aa10dc47241d9840e0a7c07e87030daa323c35687750ef202740ec8c63003e2e1460441d981fa0a7c3bc809d03ce081c36983190b164d143b187750daa323c13b870311a611bc18b898b18a2262458887eb17ea225c1e881d888df)) (q (ReplayFast.packedGroup 6 0x105a5a8c64b264102c605884b885d30aec1be82e896370aec3fd4a1d9bc613fc72748b384ae22ca1fdc6130c2a0fea19ac6790d020efc50e8334961b38d430e8e92958703bcab34a1d83420a9a476c8ed0121284604e8d388e071a8438149e9941228343bd89e893ff110c40549e393c6178c2f091d493c744842ee911c93c32fa45ef864d17c9277e56c8acf0c9a2b524eec67d0d6526be2aa95f31307110435c49798ef202743ba8d3891db027469d48e588824b3a46dc09d0329235604e89ae919316cc0f396fa917b237c4549458901313cca71478180c201742a644558d3e0134023845525611a8e351871f2d4d1dbeb0692152c1d1c0e9b186b701465cca360c8a724fe2f2231dc03b2b0d16c61c3951886bf0fb41af450982e6591c36d86e70e0513be02695aa89db040c81c44af85762f4a239c44f117a4bfc165444d857213c4b3142978d260a5a1d1c39b2d590d7e081902484e70eb413943278b621dba177c1871e4509be3bb809083df19bc3b341d987320b04994832706f255da04bc4f12c9102460488c9103b235dc04b81951b3a170c47241958122324404b839d16a60e6c617839703de366c1c9826728fe16ac68481950d4258a20cac1d91aee07bc6cd8d371b2a2b0c0488c910af60e54416940323f22f54aa18d5d095e0dec08184032021025e0ec8d77012e07bc7398d9a812f07bc6cd8ac3074621844228091192227844ee8cd104de2f5415d837b032a0d7c410881f113e200469b86ff02065bdc17782490c761c046c7868907da08041f285070a1210c427484ed09de04fc2a295b510de025c3c0844d08e518ee0f7942b1b3506560f78d9b012232441318b5307261a8466894151a6e4ecc0ca448d8caa5c6a137c1ef2836366a103c435082d07be0ec8d7707e602446488d9d04de2d4c1ce826315860dfc10393430d3e3344359868b0c96117c5ea9473071e363c17586f503fe07bc3a9445f85761be4b2f42079b3a0244648826f16a60e741318ac306fe081c246897b1b1e1bd422f8c2f075a5b045ea82bb2cbd117e0488c911b3a09bc5a9839d04c62b0c1bf82c12cbd081e6848d9d04de2d4c34b809119220e741318ac306fe3654389820708be30bc994821d10424afc31d87ed11f60a6c24c876688bf36741378b531a1236543898ac3012232441bf8263073a1a5c103845f0c961ae430581d91aee1d1c1d696c117aa509441092bf17a223ec66887671092137c26d858b1aba5c7c6ad8554840f024464888a724d2207447a925906c630bc0ab820688bf07646bb83f1267251641fe89ff185d09be0ec8d7707621a8422f86c10c2225ec98492a504de56a432d80b312fa1392360c6a1076207646bb930928fe4d8ca2386b704ae02ac4c186a10c2625f4464445f8b561a841d8845f14211af60d083d488bf1a841d881d91aee4c24952865b0d7a1a0c22c845f1ae60a9a35ec61103b235dc3a6941085971c6416546bb81fa1d3433f84652d8d17163a696cb0ae912ce389876685871c6c1614475a3ea21220ecc5c5185e12cc6ae81270e5234dc23a8d9d03b2366c1d1878b28561b4c36a97052dc634242e397268b8b11d46ce8717012232441cd82c11a6e13ac0ec8d9b0e8e0e8c3c58ac3283605844bc8bd50abe207c37f966889cf13ac9dc44b3958611d46ce83a30f1602446488161117d12961bd8161279911d60ec8d9b0633506c1c9847483b3024464881d917aa0df437c82bb07461e2c561816106324afc47687530cce157c2788d5d094a23046ce4475876a1b0218cc3a30f16024464883650cd219d413183190abe2d4c6ce84f126e23572236c6c50d761afc363920086330e8c3c580911922157c10a86c51a125804a3f8b5283b30e3c3a8855701223244561837f02c20764668858508961a2c18c8e751b3a139cb008b5283b32b0c0488c9102c20e8c3c581d91b3a08549a18d0883b32b0c0488c9106fe0e3c3a88557076a07646c78a231126160c6178b53073246920ecc09119220dfc30486870dea046c2368d091aba07649b88b52863302446488c970d16024464884750ea623842368d5d26e217149c38b531a123654305831888db13c42364475812232441d1878b0d7a4e84561446d87461e2c0488c911792342440491df28c230ba08dc3b5023506561d18845012a119c23683eb07da363c0ca85890e02235491441958746211404a8ac308da0fb46c783eb0f16024464890f91aee119c0ca95071b364f3c345847508e2035422494752e3234220cac3a3108a0254561846d07da363c1f5878b0122324487c8d770f9a0de446d8471088e4f3c13e8bd50c5e040c36984b30329236e3458d9b0e02235613e862e88eb2b0c5ea8103012232441bd88d5014201a4087901288db11d4333846c91ab2b0c0488c91004a00849f8810d17aa0dec081901289cf4c249528443097e099c3508ac301223244a0a827f012a035412d880b09ce35dc0b083a3108a1e2c10a8d0926865a7c668480b8c26184432f44e78e9a47a2252c3a30f1603b410a88d4891b1a1c4bd8d8e840f36543898767109247cc2c58d5d040e35da1d1c8eb0122324427383a31aee12346c792671b36224c5ea82bb06fa1be4a0b8823012232444058364891b139c350848d0d064a94984844311b6366ca0d94e1072650ac902847704fe1894a8984a50549) (q (ReplayFast.packedGroup 6 0x181e05c819b1ba9074e0e980c71c9d074e6588e5f026e181c0e9461f849a393a303ccb11cbe04dc01886110c261f4c3ea87d70f6220543fa86071c66393c126861f05ba04141a380050e721e5474b841d2219187e6588e5f1c9e093409b80310c22184c30b86152a5a0c4c10b8e971c8201cca4582ad1d160a3c20a84a91ba9181e3e987dd0f6204dc124820585ca0414006820486eb39f40cf8374894357847494423818655821ffc5eb07fd092e1258e9687bb107436b86e50dba184c3688e8f0846129c1ee43ff9d2a39f436b867906c10f9e0658e4e85a7142c30986150a22145474782d31d150cf602182450f21024e6ea80931c4a1ecc0824223883a3574212821f96a63a2a049cdd50172025401f86130c2e003410f8093035e06dc0ce8dfd1d2a387406e812f1bd60eec3d387e50446390411d828906790eee03c86130c2a5544ac68e8d091e1264a4a8e8a844700bc3ef82230776397a111c7bd0dae1b9436e86130da2090c18f82230f2a046420e850b07fe0f761f38e8a8127036c70780df01c237ac6fe80390092024a1ddc7f1020e38cc16e9232867b375405c8e250f561fdc3098617046e08f41568e4e843f19e434082a71baa39f419a807901720cf43d387e5001a184c30b823b1c820eec6fe80e101ba0c947078deb043e090c11f8e5f0fe238ca1ddc0db012a01241dd8e0f0126037c01c8dea877739f436b867903620dd674a83618ee61d9403b43358c26185c144829506690cf63098617014a520c144833584763902157c0bb018e373a100c679040222cc3594201a6124a940c9c25713fd01de1b08077072e32c419a86e50c26185ca11833d0476064c5898d771c7a0c7435e8df6832701dc25083970dca508c1b0833d1a6e18444f0833519620e645a886130c2e08ec1dd952d06ea0804ab58b6906fa1a1c5b1871b125e24ac3a386fd0d02181c140809514560f540e68753065223a4475889f0f9a187c0c9819707ba05640ae82e50f0a38f472687f3055d278664e839916b912861c7833d0c26185c19a823b00ee0d84250831b063a37dc02486bd1b2a38fa35ece3b00ee0e5c65882910d7a3732250c613066a0cf430b823b196238f43408077072e4efc1b08d8f2ad60e3c64f8e5c877739ac18d8e4a86eb38bc71c831b028238b21b0c077072e0cd465883d5188655ac622877b03ce30ca19ec077072e0cd433c86810546050435940778cf21a0403b86b30d6e27fc12d827e80ef0de419a861100ee30e462186ef0c2630fc32686790d6e55ac62286870ef630cc26e8c0118da3052132c265009619e434083bb25a20992170c07f056509963728d5a80ef01dc19a83b11cfe0992152c0390c2e185404480e90059099633c868105460504744407793de01dc1c78af5057228ac1c28b132ad62da43088b5d0d0e1bd43098b630e360de465886d70cfe1b8c37286150da219443a997390cde19d413288e1108e229c9098bd306c22d3c0ab946f24e21714597841b1686162c20192651cc23944250824305650506309861704ae08da03bc9ef14a62e4c73680770dca1a041ba8cb11cba34240a0933102dd050665881410dca4eec57a41418dca1a041ba8e5d1a1222340b740779962397468483350dae19e437186810dca184c36882e11bf60504446830b061a48c407381af034606e40de92731c16171470d8dd100ee04ec05d82a5014a2c4c5a787a502c21f440e9414182820ec457a42e1828232c472e83350dca184430986170da20c7c71f82372462095c18589e11cf5050619a86130c2e050471f83b1047505066588e5d067a0b743088617063e37ec6ee8d9b00de050410b82e09bbb0b746588e5d0c22184c30b861501ce0b84a9682171cf601cc31a8e71024a105a6cdc1af034606e47058e1b1ba202ec76287a50fa2074c0858ddc9a1301240258d0897272e4c4f786e52dd6366c9dd8da19b3a2fac5c5837f148936766ce838106f632a26cecadb06fa29ca6cdcb6915ea0e045154b9393de32c437286d106162e4c6ca47e38cf21a043f14d95866a184c3688cb10dca0c2c91886790d0255ac1088de906ea1f8c64fcb6916260dfc5154b93866a184c91886790d02011c152893094a7184cb758dad13de2d8c52983b11cd9294e30986e52776294c04749ef93de0e9c64f49ef93de0a2419a86130c2e08ec6588d771c7a2e4c653833f071e2e2a6c8c6f5254d2e4e65886d10eb22e4c6548c951ae71dec6534d099bf60c7c71f4c9f8dca508a529c37f15a927be309833513de0a246b9800f1a1127be5a886130c2e0cd4144823b1962392c71e89ef0e760cfc72284451016096c3098b510582327c1bc9365104222ac99c8a5293df184c5a886d11b564ce4453881d26520de43ac89ef1b5d363e1cc8d77811e0874589415f82be35326b9cdab188608745b34cb199624c826aec42b08623a3a6adc16f2c3534fea948dde85f70beca8d416f82d605bc9394c918df6324250eca1d1ca934de9c58b8a9a13351c10e8c14866b4c8465893210dae1b9468483ad07aa0cc419a88b29a134c8436b86e504ae4c5a668c25d13fd332e33c86b0996309744ff8c2e993f1a0413f4c9780da136c0504c918d0e31b2647c257046931ee222880a987b01b4035880a985f19e435b4c0f87560f525eac38f07ad2d6e12680c705692d4e30986150a4a) (ReplayFast.packedGroup 6 0x45c0e6803900063a342f495e11d2a36fc1dd87a725d237841694003800a37ac0588e0f2b0a045c25f80051bd60a946ea80bb1d1e19e41028dfd082e00146f582a51baa003443780fb0f72000c08a400d800a37ac20e800c81f700fc309861710de21d43d287b9255a046408a823d062a001c11b80a504363902058c117007200146f580b10bd2179c7468e8f085a03241f3841d1cbe03ec0028deb25e6556c719822305f639ba111c0390b9e05fc97e92af0446092a20ece8f1d1a10b401c85cf000a37ac33c873b0a8a37846fe841784461ac21f3c0390b9e21ca058c0051bd6378474a80b1022e07346fe81d30f8621dc169ce951bfa0b4c74780390b9e1844309860307ba151439d87371cbe58ac74b40b1822e00e42e780051bd617ccab88e8d016203249714117800a045c6f543a18dae1b8c024804d0a5d0dde02393fc866b11042a642238c26185428585132b3e3a2a01cc0391c3a088c19a8090867b0a441594335800a37aca9185e106690506240858880730cf40a08039035639f40d48dd500ee19e43408e4f054e1de4148809d1669050619e8077028200e433c86810dca184c30a85c10352067c0d585bd0836375470783771cfa3a2c03f8375073a1acc72786b713fe08f41594375811e31f42018c60867b05042e18038844700146f5867904463a5c39b86b1066b3a3c2208e30844719e4308861304463a3c39d8e5f2af20b8e22186b6844700146f584451c61087e3bc809d1539082e3088613150108160028de11bd505060a08e9280733a4c74a80051bd600e410595850409082e37286d10dae1b8c2e280391d2a00146f5820b0bb63872102c5d31d1d00e674a8039040a3a3c11180051bd61b5c37186e50da205042ab85c52bc236fc152821f1ba90a9602382a48447142c28682071d15087e74a86130c2a087cae68cf508361264745421f9d2a123c1dd88890b41081e3098615040d081601c80051bd61b5c37186e50da256142e282051c3a082eaa3941b0b0508160028deb041636fc0a684410a9a142cac28e0f040a030497e80fa841712042c0420582fa16042408dbe807300e47468e95000a37ac36b86e30dca1b442e88e8f2b0a081201cc0051bd600e470e820b28c6383a105c6d70dc61b943688157040b17140a041d381c20b4c08a4141aad6160a01cc0051bd600e408bc12f01f737846fe40f78f3e558201cce951d1a03240028deb03b61f443ea87b925d200e47479571016300146f580db01ce37f4169953880733a3474a80051bd610b404982d30072039c6fe40938a8635fc2a240399d2a00146f580390cf219fc30986150a160b4c2868dfd1d16012420d80b124e50036b278e5e800b003400280932a9603dc6df8e932bc230ba049c1e7028239f407b8dbf022e393c6588e5f026e1b5c37280fb062a0cc4199923d012606844098e0f1baa1e9405e82911d8903ee0a080f71b7e00dc65880fb0cf21b8c34086e50c26185c30a81d30096024c11d82a701020684a2641d39c9e32c472f81411cfa03dc6df8117026e03ec37286d11c821f8c146831b2ab22be456e8813061a0e444138afd0eee0e820a0c00d000a06747078183078e39ba07bc00d000a061c0c68e1d1cde0f1c00680050302383c0c38e1d0dae19e41ba40938dae19e434086e50c26185c0ce819b03320a9c199823a801b32c430f8e5e800b024c7468cb11cbe04dc0028dfd01ba03dc6df8117020a0f9c00641179962397c17282e31c6609f473740f7800a37f406e804101263a346588e5f026e00c4062800d020a0b741728e332a5a393c75292f6801b03740208e8d1962397c09b80310c2618543d787b50f724ab420e8ea508423a2c20b850b022e0c5418f81411c8100160498e8d1962397c09b803101ee074c3da820b000a375401f87910fba00341028e3282eb185c30a803702e900360498e8d041600c407b8cb11cbe04dc0028dd5007e1e443cf81d30f6a012430b86150076003416e810501b6001c06f802d1c1e020c04c8dbe801b32c4727803f1cbe04dc01886110626547c720400581263a3410581d30f6a03dc0248cb11cbe04dc01886111c9e0014719803b1586383c06f810505ba0b8c189952d1cde390474b827d067a36fc3cf8422800b074c3da80931d1a082c07b8cb11cbe04dc01882e5020a001400692d4841702fc0648dd5034238720e9c0931d1a0f9c01880931d1a03dc6588e5f026e4ab40218e41000a32c472f861103a60c4c71982e511fd074e07d86e50c261b4416e830f29460c5491840f7883a10b4210821f1d1d024e0498e0f01be32c472f813701ee0b7408287b7103203ec37286d1061e0c3430f861329460c549188e412ab239f40e983c71c3903de19a8e330126383c06f8cb11cbe04dc11181050f6e20643da87e10c3e184c10592331c8228fc07b81931d2d03de6588e5f026e03da19ac0931c1e037c6588e5f026e088c08287b71032187ca968e970e720d1a111c0931c1e32c472f861f026e03ec01886d70dc61b9436e86110c26185c30a86d105ca0b8c7198e6f0076085ca969347062609f472780731d2e39046df80c3008655843d087952916088c745953b09ed024e6588e5f01260b741728e332a5a4c82049c1d31c3a12846df86071962397c09b86d70dca1af46ea819d03320ccc73e833501251af60e9819b1c39)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdb62e5937a86c325840078988855f255c1578960866b25944e18a09001e2632193c6fb26f10c2639480fd0592270216fc77513710abe38096d6854b0b241a4888c853b012c02486e70db20ce2046c0b5004a008c045808d0c825a8420a424b81a210d42549573082908669279413046505d656b80f9803e296a06fca6f01be29a462680f882931c6c55f40df8d9a037c4268a7281bf29bc06f877514e105061d7832681bf538453786cd01be29a40a08a630e0229ac53780df0292299c2bd8a5f07da1a242b385651afe29a430486d10d9e1b343bc8a730b7616fc34e922d0a962984a5e8685142a3a4434c84c104c248620a4ca631afe29a430480fd145e1bac366874509d61de453996e9263248b45238397142a0ae419f87112972203caf888cf011e0864b7640df94de298c3808a6b0af215f45338a5f01be162c65140df94c61c04535857d14be0fb42bc8a6709d61d143aa8a6f01fa28bc37586d30d9a037c125829d02ea0524294852d0866486c8d390290e5e0b7c339429d94c629ac52f864d011e4ef498f8a7314c21674651424b81be29bc531870114d61bac29a824b0be6052432694d9011d092e5378a690a96534407cc77914e5037e5378a630e0229ac375864b02ea534453980df0a6a052407c40df8e02192c0ba94d114e629bc5318a6b0dd61b4c366852901be12fc3bc809d0af215f45338a5f0896081e34494f082eb29bc531870114d61bac3668a6509d214e49bc8a5f0afa29a40a0c779254629ca06fc64b0eaa1c04535860914de03f45178a630dd60ff406f8a6509d214e4387937914be15f42bd8a690a96299c32287450b1a219c8d8885b118a0b7c28140df8e0210e4531814129a229cc3258a6f047a03e43808a6b14de240c48286eb0af215f45338a5f09d6112c34483ed07ca4de4a618de5113222842a0853f018a21e443087910abe141c3e3807b01be059a0a4c5790afa299c1848a5e8283197c31e86b681f31de453440ef8b120db42c1405180a2472424991c680a3126424b91c2809f1204ab58588800b013c0ba8051000a17dc26e958b017d00160ba800502a2014422081410dae1b8c2a680bf0c3e17ba002c1750282001407c8051009e02dc05f868104fe00dc125958b0292557caf2829d0fc61334066400580a20abc1038141000605d402782a51cae3aa474d80bd01de3764ac58467066a13fc0028df2866b000c6918d21106e163c0d48eb2854b1b8c33f95ba828355ac0288141009d03e60288175009e55ac07c85f7028103e60ba804f006e1a041e5827f25e603e405fce57017a3762028c05102ea013c01b80f9017d0146027817500a203a405b80212ad619fc00183eb0142121433c80bf25961b5c37186e50da2160c0d485c480a3014405fcdd71b9e02fc7294175809e02040ba80511b9602f470b417582ea020402780212aba389a0bac0811c42032c70b4051806e185c30a8376809f01440618361094e0cd415782071ca237e40618e550a26000c1ed80b91b9e020470b86d70cf21b8c37286d10d7a0a9470480e10352069c02781751cb51af606180b91b9e020470b800307d6378c50e8a990302066c70442af8dae1b8c157852e894f014406284a70186394a253c36100a2030c05c8441094e373c30f86d70dc652342f7c1a90a65129e02880c30102385a1b0c051066a030c05c80811c2e1b5c33c85f10bee1dac03b8eb30eca3a140d38dd8866b014406180c51ca5045e2fc833480a301446e080811b72045ca9081a91b6202fc6e18335840e0abe21a84a6822f1af46e480811b721b5c33c81a706c236f2028cdb50dae1b8c1fe80511b660374157858b0a660cd428a858b00060f6c1fe80811b721b5c33c86e30dca1b4402781171b62069c0cd81758ee617140ba8076866b14546d980dd00060f6c0408db9009e12446e185f71b8d0abe0408db91b920abc0d48db080a336d40408db90292014428585150a2637246e285ef0eda36c405f83351b85014600183db1b6a01446e180bf1b620a946db80e10f0a3724248804e8f0b02fc6d8876d810206a46dc405180a21af66d882af817a36ea028c0811b72000c1ed83fd1b6a1b5c33c86e30dca1b441528db701c2013c0d48dc90a6617146e385f702ea01dc0d38772809f013c02882ae8c3f12a4303c6130c2a5252157c2af022913de1ed840487cf1f9c08942af8f7e20e42024081818e032415783e71ca60204aae8e5689431094956442395322a842018a88883b38440bd8df2882f38440bf8e7687ff0774aed82ac87cf031c0608dba87bb01140218e42877703bc74d42d39a6a1934699429d8dae1b943098617046a08dc14e83328567293c00f8a6484971a0407c82828447097492140f98c2e18540238081005a1b8c37281a1033603e210dc77915550816485801f1201074e03c82b282eb123c2cb8e18822f370424c8dc881f706ac3b640ef9d52144c70140b1a5de386201cce07007214342888dfe80733a6428a8e00801b012407781748007000c006843b1161003600188b1087e332a001c0031d2500161c79546800700146f58de1001a383c01c80031c3a17d474785f70bd63a541ff8dfd0266074c3e18877083a0f2472f400d8006387400294631bd5000e0028deb0162383cac28e8f000610b47468de107b9000e0028deb0162383cac282a51baa) (ReplayFast.packedGroup 6 0x173c2ab89070afe2d943328d1a920f1de4361c75901fa2bc45b98ba523c608c41d592a509520a82266c4eb0b2223e441181ef06f2173c2ab87670d861c24389870b0e2e0d9c9318261099a160c324c75901fa184c481869b24521adca4286b3240a110c23b83132a26128c32444cd8b0648a43ac8c3b16be03f4b8741ef899a0d8c36181ee920b5a34b2c49038e921a6c342422984521964b804901a6fa0584afc48ff83c6077c03a48f1805e00cc01a80311fc63b242418fe091cb1db437f84e92d21238e333855883cb239c3a941e183c2079403a48df8d1e100c2cf91ec90830eb442047ef873e1fba440c3a71101236611c823b00e600ac20a48d58e32100c3488599089e13c491d849a8027004c4724265802609920b7c01302dd1aee00986ba89df004c277476f80261dba467c01317b90aae00982aa860f004c183445d80261172459c0132db922c600994f89153004ca28489580265cba446c013256d222600996309103004c4714873802649f2437c01325d9050e009814290cf004caeb456b802615aa42dc0132a2120e60099514906f004ca2944f5802613d2413c013241d206600991e4902b004c91f480f802648d2016c013005901d600980748e431a5c39047ef843a1fba3f8ca03073e0e745f947ef859649d442444f989f213cc20d47e9aada1d6222bc74108ad139e3a284e680770aec01d472d80661cb23f3c5cf11011f8604e88d88e431c5444a435b8e8a0d6a17ec6f705f90506390814085d31be417447cd8d2e23c23e3c6f127ed16a637d85a88f7f1a246f247b58d12275a161c39905851ea637f87a88f671a24b1c4105825a041227bc41f09ed14261de8508861703f4185431181fa0c42186c0fd06191c1e07e87068f6303f4a3d42278756089c150460f8df6183a194c74106511ebe3a28d788f571d045e847a985765bda3d0c6ff28791cd63a287348f0b1bcca5c4059806a01623b9c24d25f5041606e81048c4b03f4312400b825a037428a800b2a991db637f9444840b0814483472fa446531c1f246bda6fa4dac46f430f81fa0c3a341d2e7012519ce2d987ee880b004cb418530841f196498940a78026083a005c7a91072029c005840485ff096417f941f28b9191639481270a5d190620186448c6f18dc454849a8c5b0cbca0c83328c3f04ec2ed81da8bdf090c18f8345868a563c08c454185220a3c8aa43a99efa3dcc1468f8c80530094014817886c30344a404335826604c48cf42df81fa0b3c18842af8266045213bc2870506085e0fa821680cf0c74ab140658d36136c031c6570d6100f675d81871e85004e30f801280771be41be838a806f12648bd401785ca432200ac4f10abd004eb2b83850026595c16f8017002a00dcb748a0d141227d44c687410c82270c4fe870d0076276439a89128077005cb74831500ca1a4c305826305be283437c837913d20b7c00b8a0d0e8200f4997827713522664345933c806f0054009965706f2005c01b803b12ae0abc4ae89652dae1b34536877b12a500ee01b82b907520cfc2f7871105be005cb6b833500761b3453683610ef6235201bc2df006e0ae41d486f300c6019c4df43a9a64e24944c289ed26524b8435e40678df20ae419f871100c600ee993803b007a26d44b789210c8218b41cc89b70c964faa031c71105be4d74993803b007a003c2f7891d12e61904316808f09d6192c55f4037802e255c157895d12ca25144a786412dae1be415d894b12b21b34275870d26320e5c9004015802a018c03280132cae005c4c6826305760b7c00b8a0d0d0e1d0450486fd06f200dc01d891305021a0c3a988e711c2484c1b2815702c2276493889cd0e1e270c274853e80cb005c993892d2dd2246a031c315002e0cd400ac61900ca019c98889110cbd004e0328063002e250cb748353127a24cc99380150466246400986730a8224d41d492c32ba224ec094821d0e5e5b5c49c472f80ca019c30c864d0cbe416c894831d22b119ce366801712865ba45128933126a15060078936897712ec2ee85e11fa512ee81885e31fa9117e0c3817b1dd90a5e1318296854b040c29e9036832b0874165405180a23e4c7ca84911f21005e0ca82df08be26544df80170892269416f932f0a81005e0ca82df0ce6117c4ca9327124e1a5c3a180370076005c3448287266a0a941bc838f1312497449f401785be065401d803d13e212ec49f8a010e1619042a086730e8600dc00b8067266a26241b0932f121a0aec20a87350206275496b9255139119ce304860b13e219044fc445f85be00dc01e872f0a810b7e1c99656854b06541cf8961073a57144c4419585be06543a88037007a19cc15287750a8224f422f89910e5f1374367d4a50d6d117e3459327124a00dc01d8287266a0a041bc898504c20e7422f46738eea25720cac1950eea19cc1cf86f70ea200f499b89850582098c2a0827713221a2cb2f861f06fa24f235ec03b007a18b4320864b267227da339d3271249190601d803d280d06563ba89d309d61ddc3ba8717264e24940ca839f143e4cbc4cf461f806e00ec3f444078df6101a2f7c9b512ae003c4bf45bf87124eea2ddc041270115062a087750ef227922a0c1950eee280229fc60925d514a67ea8f090302423a266d50b0ab5129e7eb96bd212110ce7688fcd02fa3ee21bbc13b200d)) (q (ReplayFast.packedGroup 6 0xfc7b8402f806200d40178ed481975674a3e89c881830304065499f808a267a123c24d048e3f7a064c0c91f4a04c47e549d78086010482240c1818e0302065c0c10196030c78349d5886e4d9a4e9c5cb01992746126824121a5270e02089c29373031c4dc49a5934a26e21ffc0c707fd26fe09a89be939b091c12690ca934b032c4d249c98c2e1ba24e1c043007e3d3a4dac041136900de24b80369383417423490609233176c48c49b5807e3d321bbc13f06ed032609b8135025a4122060c9b50182032478d49b59dfe031487340b9936a3d8405c8efe937f04ec0978fa693734dbc50c8f78936f40047a184991ff126d606080bb1d7526a6222855291131124aa44867859a0b3c433888907d1265609a8994934b02f47b341fb83f648c4188499f807e3d4a4ccc0bd01863ae24cac139025a413a4c8c12f027a3eaa250c0450941263614682911e8126262ca858d15790b8614882e0930b0d3c1e747ad8eee4d42249c49326d21eb427b43439e12061484742f781fa0bdc374424f849e4594123912c849f0924126912a848b0d0c122824f04824512122c343226e09148b4434384860944126913e82eb05d45384067825a0c74033958f068525fe9f2802c919b10cc0c588cc92e70e4caf3496f8306061476344339e0610ca003c28f000d002e24c800a84133e948219049041241122f7c1310bdd2596097812d1f911dae120824d20a903ee07d876a92c3003c544495d8b222aa24acc38f2499255e278938f1791254e37f9432893f100ca2c92b3093d253e0a780d7014d004e0238012827f04e409e813f1f9512de33f8679096d252e241947488ff035421d847e928b03440238153014d201615d8103100a084a4a1d12f23220b94810493992721b2a49fd699022524f62bc8bc492773eec84581871de524e6430876c85b7008c16d41fb83f608da49bc39914b924d6555859b156924061318900924b0aec492493387320e74600492f99021634645492d830205f47e7415583be0552495cf3d218a060481d43fb8a5e171c1fd49278092012c19742db80420b6a492c2b917dd2486305871309cd2476025825700e91dce09d8772923706340c58fd88cdf166c2ce8a8a85df0bbc78290f7031a3f3a177c2ef031219ba48cc5e30bc2475a489c39f142924367959019030e4402483c907192a30cc1cc8b56920f241c584839f17dd241e1ce839b15f108560b082149047091c97b480d8be62032058d2f5016102960b080a480230044ac181788fcf248c4a882c313a102c605887e71af5033e37f80ce8f270e4466c42ef85de4032382c6f12d511b0e273887c8d83192c38246bb843a1b04165436384c60e741b1437188c61aea16cc5810eb505ae16c816b06e119c634997068cdf3f3c0c58ed28cd73f1c0c58eca8ccb0e9c8ff464989d6112c1f684fd05aa16fc45085d1108a11aa2dfc3ed26ee13f22d5c3870eb21b543c9457f84b6097418745218ef6338a266c77b1add12d6a328bdb0dfe34f2259c2692b8512c6133920c895f0964143427981aa09e4207c0852b5d0f9e099854526020aba0b4c0e102d10296032859127690026164830a800f090473187a7014a001c00483e6881b0e74a2042258e2e01943c585910e8613ac2ac866d0ce21d9c11288f2876f10d425495d486df14842e641ef90961c0a032c77903de1ddc1db8ca500ca0dbc6208d6d10461fac5f384af15ad0ede0f787790eee0dbcae28c4086df164447c84b30ef207bc3bb8da900ca35b438b876723e61a5c68d840f16c901962c888f909661de40f787771b520194411850b0e2a21243b38d1b0cde1a5c5b2836f18822b5c1b3926d19490d9e160816106cd0dbea43823123c60eac32b82a1081a12c48e041efa9c201962c888f90ef207bc1b780650966173c6928d430e4a0edc1c982670c910ede032859111f21de40f7941b176a208c59b86970ece5854ae28c6f095e2a8a1b7c8f90ef2019442485cf0aae5d4467641ef8ef201940c7c7771a9101962e785570b0607bc3ac80fd0dd648a40c781570b2223e43bc84b306de13341db943b1932019425a8c4e80cb055c03244cd89d616443bc87170b7e287c9508906876f07bc2c888f90ef212cc61d85ab17e501963ac86d50d9a50ec047898700ca08a413983ad00ea078c1e9436f83de1d6407e86cd2452063c275859111f21de425985cf02c20dbc38b8a5915a2192413682290d361adcaae827686df1d6407e86eb11f212cc3a18a1f0ece19ac34b86cb05760b043618be083df173c2ab83930b05063e2e785570b06063c0f7838707261de43bb8ca4831f07bc3bc87770afe32942bf83b703de16443bc84cd06de21643e584eb24523264a0d86fb170e16fc5f9822914de040c28185e1031e025413b457f8ef213342bf85ab8b9e16aa2dfc8f90e861c5c3b3866b0d2e1b2c15c8af08b571d64366826b0c910ede0f78779099a1ddc2758665143e1c5c2d583b70b7e31022d5c5ab17e519960f787790eee199465289078b2248a46308c99096a4d0c62746658b7e15fe2e7940e899b07bc2c888f90966023c26686970ece1c5cae28c3a899b1644259808f16be09c43bb92971b5112ce34784b283df164427588f91046173c2ab81ef06f2133433786970d1e1a541b382bb05821ddc3bc86650afe506c5f0457f8afe4d0c68b46658ef2) (ReplayFast.packedGroup 6 0x10ec21a83e88ae70c2ca5886e706e215ca0afc15f1b5d38261a6834b00e9381e6288bff99c2007c5ff40f994e203e456b4e019452495c5884dff8762580a6fece270bc23aa25a8d56901065592469cbc317be2ea45cd85b91771177e4698d290a7614dc6a545d98eea024219acb51066a41422eacdfd0bbe17542ec91d49bfb448489285d1223937ee26f84db00e91a9603886a49bef37dc2e985db2241177e8ec85df23b537e63a692789bef476c2f0912490f721ec8f94deb8a6e3e7a6f4d64d036e4f1a6cfcd9f19253796811919305ca44c26f1cb65073a32926e1cdc315b1219e07e84f310cd377e34086e502de4a226eecb6925be32a24f3c6b32682247205ac0d108ee279c05a4dcf89be03620e8c1cf03a2373a6edd001030e3c7a4fec9fd20a1375e7cd9181233a4574003907a9bab09ec19b951293db27b47b54dd1866e1ada6dbc7791b6d36d678a8fed030e436a5a9cb5b018e2d4a6c9d021216e06047984c8d9b26323400f8c2a81f303e456d4db392ee1dd46cf4d99992a2f646198d991b6a2d5a6bbc3b1054735dc1d882a29b3f36cc6cf4dcf9cd239647248ddb000e38126dbc77b1b6d37266e48fd91e1a06048494493a32a3e048548493232d327e2ed8c9e9b9b373414682911ead37367ad828f213526364c68feb051e3d12699cfaf1e9634cc8054dcb96ce1a4c6d54dc99b923f0c0be8eda9b93061c0bd8ef88c431a6c3104dc39b862a9a6e2cdc50ef61de456d4dc595ae1ddc56c4621930618826e1ca73001e29720c7c18f0ef21dec6a6418f831e352a212c425085647126e0d091222e3dac8888493223936fe35095a90d650a8e13393090d420a8a4bcc9791a7512f634f84bc870736241c18d8c9b7b3f1c1468fce9b770534b7c4983888a260a6dbcca917d62da46228dad1b6b0cfc1614db3803e30c26d8c3ad06960f526cdc6f30de22eda6cac77b02bd010620f8e9a800b000c01a80051c06010409880e12dc1363e27594f6853f0a7c35c4d798cf61ada1b4c1c906d2070a6bbc6a11abb02aca094d5b8cf61194b52955d0d6d34de26c807486b73644343835b11d134ce0038fee83a70a440e940a589d60292684d1f508191f7e334883284131ef43ef88c30411332e24b84911ec9327e2eb911c96532a345944bdd97ba1622433c8670f3131b654b8a9314c2007c5254c4d830e3c623edc5db03b61f6c2d04c3b9e9a0a3c8224c1b82f640124e0c9c11dc52256232889497df49c42c24bdda96e160a5ebc13502763fc2536c0e12a7112e654e809d01210b369e982cc86ef04d41bb40d381a629b225bc4b70971264609a89909207184c481423f847e57a2284c5c30a112e363a18b8c95d71a8457546378d2218da459c725116522363a6888c92bb37d44ae8e28958f55042994ab5a1be04dc7e44a8f808a00fc7cb43e387c6565429942a3923a0a8a156c0910fc223b2054c0bd01524be4156463f8c7e236225cc67f0cf212e2245d6a509152a3654685970b222c9a546cb4f0b1e2cba0b4c169151e2a5c2c88a8c951f163c2cb8abc82d32b1c547859d156901fe03f816897a70c7418d905897a302ec0638f7c939b2734864824921bd1fc63f88bd1194e0e646214bd18fe22d9a102c205122d19be5e8866f151a167c5544bd195662af42cc8a969727588c5c9859d0b3633e25c9cd030b3e354a5a9d5db03b525760bd8e12926b24d45638989156524d649a898912b928965a98a251fae05fc7e04a2596a606245124b53a02e43fc0bd90b096a304ec097906895f3431481d817b22492b1679e90c502fa4492561ce7902fe384a166d4b304760b341854abf826a4022540cf491d7e06047ae427f83f209fa074c0e902f129b6a9e94a094d329a48e64a6b843a55d24dfc9bf224d2666649837b17ad002e885800a8173266405c400ba1da43947b08fc90016411a534c4991f312836506817d02f63b3a4b7c96f21cd28ee5359104937340fc19290988d0b09ec342445f88be421222bc6f708ad26660638998934b26e44d244b1896252cc140406785ca019a501d17f147602f47cc4a019406280487f4a3b94d245fa4f2c55302a60f522a0d13513ca40ca253c8cd094d0ea62a083a9147645d2535cf2f030e407250cca6b14323b340c58ff294d7438477f818d1f9129a683c919b22b63e64529c131000d28660c381891e2d280e5018f2902fa42c2501c17f140525fe4bf90ea941328245298fc488bf286422f817d1d99294e0c38efa93db27b47a4497f9e3a061c7ff44858cfe121213ac67f091505ae13a816b12fd28ee14a913a944b060c848415b81ce056a50ec70f0e221c3460d4007863e001a4cfc041133d154603680690aa125be78d81871ff523369a68fc102fa3b62219c8cd086625bc7748fb09433117c7da4a0d9dde061c7db4a0982f605f476e4a0383163bda500cf0b030a42424fecee7030e3eb24fcca3b158a0df453449f795ae29bc1be8a408a8315041d444b7aa4212da4fac13b249527c6809817b215925064f889411fad27c6b29818b03123b624a0c9411e1526fe863817b207903264df80c893df3f6c7878181212910de21b841893db061c75f49e9a0ce462c1929140905704d409d900489ef20ac27b49e585ca466a4ecc9d91fa5005e7e4801721bd278688f8f67093244524ecd0ef05ca43324e4c0450086))) (q (q (ReplayFast.packedGroup 6 0xeb44d18069023e5bea4d1c69b0e4e5a9c1148c1890831a642d681e71bce098c1bf8715073a167c4248d0911ee23cc3ba881d26525b0c3d58bfd15822e5a236c5ad03ce379c1bf8741134611b468c8d1d196633c4376868b09d21d4c47488e7113e598c1a082bb1a2651cc5d4446d86fe16b434b839d0eea33b4657846d0dee0e8c913868b2502301c15d936d088e2e940ab85750db221024d1c5ad03ce379c1bf89a31a3a32cc67886ed0d1613a400785390ea6302c473872710ba1404b2a83ed0206344c6028ba893471a6c2d681e706fe0e743ba8ced13460e8c9138c07056e1c9c114827318334ea44378602981b083c03a4933926657246004c0581fa57da49dc37f1ca1145e6128bc9180d14468d591a90a2241b227cd4590e6e145a21bc37b06f2079c6828ba702c2579c66c8b2d18120b0449d441b8b5a0fa488c817f031606248e990bd1e6a40bc0b695e12ae2180a1f4c4370836478420c84f907d2180a5fccc0d1a492fc6662801f17f1025e2cc80968ad30b0438e837f11c215a49099329169d28469668bcd130a2d322b4c8e110f2239c3a084f10ad127ce27881610b32391404b49b397ce2d944c2c37b1a11226e08197448cc32ea4b928b2e86b718241ad455d8d4e35722adcc29181630e47248bc8816712e4051c0b30632028a1dec2bb05d9028e0518a110121028e67580b31a561b6c05183790ab60ef49e4455b86f21a744cc83b5130a1acca3989f2893f1444286907681472234059811b016633ac695872301220fcc384869d076a537c2c580a318ee320c62d808f1792100c64a40a38dda028c6a78c1919ea0584160844f10360d942ae866924a5028e37689b317e231ac27881610ea6206c2ad86690cc221fc44d8dbf109622ac6168c050146127a5f8cbf109e205843a98d911036156c33482ed11360aec615947316dd2fc66ba8c2319fe2fc45a284030d220874b0f8820936723a447088ab10f2484c4d98bc91aea089c5f84d618d16597a695d5fb016533ae48880b2996b13c4387859908064cac64ac95710fe22ac39b945898d702746954bf1968a4ca46114b35ab62121a4d9ccff02c25492059c0b30971233e9ff86b290b7216cb7e456184d6487490383850ac20a0a458c18108e102ce44680b284e309c4350935f119d22361d393c72b8a0e149c84637874e13422b0c5852aaa565c255426584ca09c45f84339a9fe0ce2268c17329f622c2059c0b3192a236c63540b3816625e404888ed11b635846918d2b1c4a0584278941b175e0dec15d86f31a120bb459a93570ac24a9465a844f09a233aa059c97901220ab4476809d1ac20eb44d98d231cb22cd43509309254a192c22180b319d6167c31b857b08b24dcc68584df111a1b3436a81b11c120cca31bd2a5097e32d411884491a6a100c31b40b3875a02ca72cc091013a506c5d7837b1a12162c2cf8d0b19d607d634f942b2ad60e4c35982eb03ea37e245fc4f105da22fa118d2a523c608c41db82a09c8b0aec37982ed8e8e0bb204bc161012d34de27893a085470efc151438b85820e2a059c5c10165089e73f9458816702cca668227114a34da2b7c0ef0add28365068e449bab1a146ea8d789cab1a6c3954e538dda182c9cb4b558eea2d52728c46d272d35863858d609c9f1a8406649e593062792725c6210d6d35ee9ea8d7a93ab05344ea4e498f1623ac6c8441d883a389a684c39d1a12232a721d44b094d386e7218848927710348fa8e1a925b24ec4968f0502f63b4a722cfcb1e020604843491b9e7240d40c3911e921b246c4864e43a3ea0d8a720c1c30b5e38fe9a1958a9237246c78681891db5294e05e8a529c7b0a4414a913c9c7709341704d49a14a3c7c0c0900096ab0e745aa4c859af6058464a47b1932226547ea41f583ea1ec2172d0f31fae0b94867453d9a9214f46424d49a36a3522717cced0a76339a5d5cbab0a7a14dc5df4bab975614ec5da4919923238ea66ac5e119a9246648c8e2e9c77246489185d72235196e32e865b00e938e694283129c67063c3bc877719091896b9a8287282a1acc312831303e625ec942443f887e2472186c2c9061938c61468241271138be2ee85d3223d33562ee908c976f2edc29b8bc08ebb178c85f44ab89561b4437286d70eba39dc7178ddf133233546f08b99055938be6fe84ab8eb612aa439c873061903a604180e89c4b348c69d859b1a553356712830c895712ac4bcc091013a25e24fcc5d9192926664fc899913f20dfc1c08b80999f2d5c3ba8b5498971a1c6674bfb9896335400f8bfa9ac31c3c6b04e2586920ab2710c537155d209e4138aa289571d6c2554e138a7a209e29d8a98817702ec8748f6921e2413c52990d8895737dc4f18e131c42209c2e684d101aa209c2e684ab1c4a58ea716c28f21b1389671485e11d5538763bb87791ad924bea81892e9a6f135469b4e1b873a498a10bc287050612bc10b4e199b3a2e2c1bf8bea818f0354a3a40bb9c32031c05d8f7a9c3343a405e8f689c17382c29e8537167d382e59b853b1661001e8c491a322c63e8c0039080874b09c41d292c8904f278c70584591c2647ec27d875b104e57741eb945d1c31382e70d86a51c261d6c70e81090042382c710ca011b893876709875b1c31386e70997189c3328946e24e13a9da37da707cd9d1489382e64b951287d3) (ReplayFast.packedGroup 6 0x1a641318d8b0dda355c47488e711c215a442588ab185208546c083410b1608ac666868b08925a246c3869b0e4e1954a6d8643097e133a115c8690e1e137411594db0d92361c20184f88683355c6c58d07169e098c34c88e90dda15a461482151b020eb447088e70682333434584492d1222c46c3434190d2079c6ab8d8b0e1e341c26e822b29b6180c3648d870a6a154420183d12df508ae26e94db1b0e515ca0e4215915618242a787ab1b0e333434d92ca83df0dfc034935b03de0584115859d042a1dd440d887d0f160d8c4758b3f1b2213c45ac947312f62bc45af86f90576598a115c34106fe1c542cd877524062caa0f7c06903de08ac3ba8d52845708ac3ba8b4a8457167c38a837f081a3424479927f103a4ca411587750a2d08ae1bf87890eea36445e58a231af907be3ba8d02823f1c546569469162901a62d6811f00d208ac0f78ca918fe318c2cf8ca5077e31c429c81e72bce51b41d882fb159a1a844ac949909da2e220f7c11f03de057c1df806883df01a408f85ad03de35b400f83a3183d07be08f8069077e07bc2cf822b0b5a079caf3946d07622b341bc82fb1266310460985390d422564a4c84ed16e90bfe1f6879b10c21f1a145c3ed12a501a608f828b02be047c1458ca90e8e35c42d683ad1b5e35340348dad0c16226c14fd6c117d50a2e987811f051631fc6318b1118a20a7c5fa839f0fde31c4424808f11ea217465287c72caa0fac1f681031936106c5c4429f8516318c63f859f261e079c2d68ca518e201a42748539011e0fa420188df23a2474c3258551101a1ae2145d30f051607bc5ff829f17f21dfc6b6429f8652112438a859f081a23dc5d182ff06f60a7c00f89b328e6368a17fc59f0e2a1034479881d11ee112417f432995fa007c5b242ff9a124ca45d1829f96ea51cc61b428b83ce0a2c5a08d27073a0a7c1bc837b19b22f0214fc3ad053e5b045e0429f8576232c40f8801299e1e82145c1e70b5a01a41f483ad0516167c17f91b7053e100c1bc837b19b22f8a17fc62b0e860e746f18b3913b62d8429c84e91d3a47b444d873915e60d248cc429f8b3e212488491b711ea100c4ed885d1b523514236853909d21c12145c5ad00d20eb43a18d1b19de345c305889b2d822e9a0f7cb1f1a35047e145822b023e16b40f395e707460de40f78bf7190231946398c53194e1bdc34586530ea6023c47488ab044d07be14981ef0d1624ec3ba8c6f0dee0a7c3a98c9911d225ec4558227011d0a2e987828b023e079c17f8b1317ee32046398c530e3a13a43458ca70ca6023c305889706523274a398b8a8ca7263c34d865311ce03b41838b8a8ca7217440087c714fa0fac1f68b8b193a106e07e94f485ff0a4c0f385ad0e9a07bc345893b0b3e268c37b865306f2106c34d86130d6e0bac4bd83d704f20bfc48646538eea1d4c3f8865311c1268e3ba8c6e853f1bdc3458753192223a43258843053d106e047840308350a2e08f85ad03ce0eb46f38069011e0fa458e828b19020a4e3ba8c7c8517182c4d18b1318ca314c653869308061a2c376875311d222ac3d582cb05160a4c8b849a3934607ba58ec3ad06f20f4a4d1c68b18be182c49d859f08061dd48db8b0f18de1bdc3a988e911561eac14982ca92771dd463041ef8eea313a08fc11f03de24ec69489a31842003c6b749a3877e047a49dc22b0d4216b41df8bf917e2079ca3683b12c4e0cec37b837f0d161d4c47388010f521dd41838bbe877f16b41d1c3bf0d42079ca369627108107be08f822b0d420dfc3a085ad03ce51b41d881ef2c4e21041d1889d0d1624ec37b84e90ea623a447388ab10ba089c4d1800f0f8e30fc1f6897b1871268e6218dab0e3a0b044bd88c70c12369249dcacd1a961bb43a988e91156089c6a3897b12760d3c1a8886f0c06566435c493b80ee1d34a0894470626356a44ecce3197e003c60043a39a3a33c40078c0a84571d3411584590dc650420f7c6a106fe16b40f395e728da50e41d8962705f6210444e868b07461a542cf84490eea24cc60886f70ea607bc47449338b3e0e6c4249109204623cc0bd95c6874724cc1d18775180d24ce676801f180522761bf877519760e8c5fe484183ce36c41a6847190de1ada08fc11f08e22d0c3ba8b3e88e316b40f38de708e233f46648d6f0dda24ec9cb83990c1630840348d6a88e316b40f38de7073a0d04238893b0dee1bb469244718eea33121a0c77519f1047e08f837f0b5a079c6f3847116ce2cbc59d8b210dda003c345875315fe23a44738069113e22ac42e8b63068251643e3965516ba192c1f581030c5203f457a44718b5a079c6f3837f0e8211c434a859f10820eb403483e912661a2c2248775166e2d7c37b84e90c16100c3a991b711d2239c44e835d2cc524ce3ba8b1c90830dfc3ba8b3707462bea238c775165511b61ce8e1a823f16b40f38de708da210445883e908e224cc08f447186fe1a2c22489a30dee13a49cb87530c161b1c47488e711c236ac421885d242614e4b2a972303025aa42388e1f092238aa4d1cd4b1ca6351a499c3ad0e82338c65f8cdf0c16226cb608b9a91370aec44d48b186fe01a408f868b089224cc37b893b272e1d4c1cc87f10c121b1c47488e711c230e4421885d2426536cb2a9723097e22c2499cd4b182a1bb41cc893a823f24cc65f406983ce)) (q (ReplayFast.packedGroup 6 0x506c93384eb02b259540818b792e222e0a0accc4f170e0a2c64c41138b361d0c4b5896918c21bc429c815d0afa523c93793a316f60de41fb8103012a363cb2a815908a6114442c8863057a0afc15c878310aa1f3c3dd96d1032e04bc089415d8a721bc42cd815d1b1e040ca0d8b7a842b058c1658c6718aa13c450f8397072653aa0b1c16318ce31d42bc85ad2c1a342c5e2875727460fe4624816d01fa31e4086835f16f9058e0b1821503ce506c3ce8c8716fe040cb2a885911de21241cb8d0c842b1e74634416398aa31642bc85ad2c1a2f14685875727460fe40b68c4701fa3174086835f16f50576227844b188d025e05994d5002a02cc4b9809682b314e4ba28df128963a9a08fcbb91a9634c4678837b099d04066738b9f19f2047c67940978f3a025c0808b43169e2ceca0d8b6702b22bd2080c10103ce05740b1970510fa2174434827328362bc4162801f0afa4eac26e821515b90b162ce8af115ce2b843e386ad2e220fac2018aed26fe1954577427389d6058416e837b05761bfc176870b0a7d058e0f38b4b167a007c385941b15ee2ba40b1857d2756137410ac6cd0daa1814139843c82c70aec1bd84e90a721bc43a38b1911362014307860b03fe2d1c2468b4882bb2cac593870b0e6a506c57141019666506c572837b0a2d025e3ce8101045a025c131815d0d321d1c0f381632d561e2c162837906f648a410a879b28362f7a162c1632d561e2c0b08747086e59cc3cd82bb2836499c5ef4163a8ee1d1c6ab8ccd1b16506c29c82ff0de22f3c6c0837b1136201430581ff091a361a0aec09719fa341ca0d8d1d175205663878734812f33c46948d3128ae058404b878b02b232fc2be93ab072a49bc6a586eb17720de438783bc82b333c434c82630e8e1e6c9338d40820308b4080411f8e161cd2080c79d0d2e0e74131874703ce04041bc837b245213b408f815902ba1c2c0b186a928362eea0b1c41b05fe506c5e3415da8362f2c20d8bbe82b31a5c1ce826302b21c2c0ae81610896590453a8cf7174621fa0aed41b174105665c98d03134226742038d0e823f0e74b0e837509f2058450f859d0f9904061ce854f003e1c2c2a8811f020205640ab8161182e506c1d68bbb1a12162c0e380cd07d105661ce826306c624144108cc10822499c6a841018de21c2c00f839d09d211b42cf8539109205740ac88f511e6217443496e72caa213c35696d102c60b140808401127d047e34b839d04c6156c08f841b28362e8408188cb2cf259522adccf32d1e32aa2a8c3750aa20584690941b0b3e26145d64551873a0d8c23692bf1a4223ec8f94375873a33a41ba8ce68a9f0e741318b932836153c2a8855b02c2354c5e587151a11156e1ce8263120a11b46a94551ac3a480c696454f9a0633b4b478cae8a7f2cfc5788715057622fa28bcb23166e587459889f315c9085644e8215173510de44e8ce319921e4c21b44f9a8362eb2276c39d03ce1dc40b08721171e33645f844cf8e1e27ca21bc70f196633344f98b9a88371c542cd8a7487d307146f0892c87a31d946e443bfa5ba3772180cd89060236321d1c1611ae233945f5870f09e234dc6ce8e4486eb05843904015802a0d6e34f932d01650d060a280f085971c2c38a8c7c802b02cca6a80148547098c16086ed1ac10056059829300290a7e43792a4852701a4af3943907620e3c0f7c6a104ce511ca09958b116e0a02034d46d0d4221041a6806105450056059806926b600540f78ca919124b3463f8b1118c60a4c5fa839f109223cc93f834085270eb4b608c7f09e21c545888c6305260a7c047840306b621fc42588ab05950d6e6318341ae0a31c214fcb890d360a7c9658c50853f4d5c14f897b19350a7e43e872704521a6c4c5853f056e09cc238429389e21c5450f41ef802a02cc03481ef16d235c468f8d8d012e058444192bf117231140f3829306f20dec66c8bea8527058404b8883257e22e46228daf0e1e0eb44f9829e83df02cc96681ef02c20a4c67d8b411ada113c1ce87cd0e1621ea149d2cd0e2a0a4c04b878b11f2212420683971bc60ca4b608af31c0227ca149cb2d086e480a0f7c0b31aaa1c540f78a10842b079c66c41ef9b12007c5c28c26802b02cc034801503de2c4c6458c8118ca263c6538bc910fe22ac10a838103ce2c745c58bf7060e51cc34d8c9d2c0a023a10ac6ed17921e2c4758d911442327462984dd29b632d404741ef83de0a4c38a84f10b361dd46308b0f1792287c43f878b072e1fc442588ab11d6079c58e8d911932085462784dd29b6023c1ba82cb859608ae14a9408842b2f243c588eb01da5b045c341ef8eea321a00ac06906fe07bc10a8161002a2d0c67e8d6f089e1bb41ad8d6506824e5c1158cc886831b1435f86c705da157a115c4dd29b635ac386947317861cd4694401589e205841bf81e7002a2f242cc887f103622ac11583410e1e1bb44f982ed14420b041d184dd29b651cc5f2961328b10e8e6008a2317350d065b3972328e60aec5f4422b86fe2f243c588eb1b2205842cc881b1b4a2d7438789f311722f7c401855a802b13c40b0837f1a3a1c3c376822b1b221d4c689866728e600547228ba8845705841bf88e10ad2484c6058ac10cc108560f7806926b6362c3768d5706fe08546c887531b02198ca398bcf113634c210acd07169e) (q (ReplayFast.packedGroup 6 0x1de445e83930c9a48a46a042d1a6121de432588bd197d0af665f8985162d0a2e73980ae84e302bc138891102ee02d407682bd05162e945ce8b7b001e5ba45b5428b89e21d14145870f0de6106c62a808f0eda182c42c87852dd22fb215ec177057a2e845d28b9d16f65bcc0078b6a857b24440bb828b29be170c6808c5919d2182c3a3889a851733b46308d150e8e0aec226427181da02d42e782710aae173497a80af0a960a2c1688ead0e8a199415e870f0ef233c439a8c64857b34746768c610e2a0fa2138c271016a173c076854b05160b4415e80b10b9a33a46818c591d623ab444d42d197521de45d242bd815e39cc15e42c5aa86043427d91fa857b03b405a82bd19661de465742bd81da02bc05a828b0b9e152c15e876d10c6201c16287790e1e13a4632874705760dec44d860f0426182c68981ff091a3462162c76d10c6201c42c88ef0206347463087430e2a165420682bb0f522cac472833b07625d2c6f642bd99e21de4676428b8a6e38ba138c665015d02d616280af832e02d40578bc10ef62efa057c0b5015e03b40cb8271174e164c4888be30e32100c1f98bcd176e255a138c0b5015e065c138891105162f2443f88ab2dd21dec113cbe116e6089c0ca8af085170fcc3bd8bca84e303b40cb80b50ef62e9205ac0af01da02d413883b505164b0c0cb83f31aaa163c6b4860b1ada1c34b748c1f0572349c154c6c326650a2e05783b501da02d4138819707020a2c2c7877b2bf65ba436d8c1d0572508c1af8c7c85170fcc3bd8d5284e3065c67d877b19f102d60578197016a0ed413892c305522f2443f887d11562174434876d2dd20a2c3208d4485530ed4961819705520b44379853b07e65ba46c28c89184e0dec19f82bd0586192c9848b4c85a30fcc6c442a9876a4b0c2c985091b12361438782a8857b1c3ca2c88650e7d0aa620184371a5d0a2e6d48c41044e06545b24271815e0ed40cb80b50b261d0437c83810ef60fcc961820d0d3a57ecb74870904e22f24154887d07ee023a138cd8304ca100c34888a7115a1adc3c492c1097e20cc333849a84cb360c6128227032a2d2a05ac0af01da065c05a83b52586345c305871904ca318c3a382bb099909961da92c31a2e1c6430581970a1234143a296e918120ae426640b5815e03b40cb86f907021dec10683f32bf6340c6308709055102be0cb83a3032e0ef407681970b9e0a2c15e8779140a346c0578365194a0ec4350837b016a1acc952844309be058c12e8cd11c12490c47f8c41126625f42e6416387620f540ef8d76816b0ec45028ce12612192c45e8da90cb2195c47f83d503de157470440af832e1de468d85cf02c638cc5028ddf074e0b445b283a5254a099413880af033602d42e689e51bed0b463bc8a051bbe0e9c3a786950ef228142ca8715031e1db4067843710b236241fe840311de15ac6d48767073e310416887270dd256f432a870682c70e9c0b142bd851603b415e8197080e32a415d874706b636bc38786551b4e1824472818e880f1acc34d835a857b347c0cb85cf243a17346d7853b0b26173c203428b832e1ddc27681970ef6329c15d818f0ef60e043a084e90eda217443088e70516364415e897b1b4913b6076819709da1dec90e8d8b179221f442e876d031d13b63bd8d1c899f011c02582a0899b2394677435f82c20d7c5de445398e6322c228c537019d0d6e6d6860b06b51136305871911c9058e135838502c65124acb8282887b113c5e4895710fe1774a5d44378eda500490b40ed823603b220dc37b0551101e2a5858323b51006278858d0f5d0fde643844d17e50ef670e84cd1ae10e8e20087770ef22f9a154c4f1057605841de40ed832e173c9a180ed29c207d42c040eda68651fc0cb85cf05520d9420080ed07461dec1fb8d6e81db065ca3f85cf26860aa41b280770d3e1adc35984430c9634446fc826101d90d963bb87791ada329438a8595136503b60ab81971c32100407683650ef635c2200cbeb0ef62fa21b2c15701da14ec379877b19520aec1b2881f111e1004387873e88031a7c19d833f188a0eb41ea81df0332279c19740ed99c636bc65380ed057621aa154d207070a2d4415443f9ab16129a1fbcce307ee329a154c69f0e9e09ac9458561070a0a0c154963a82cb362c6a58165260e1db21fbc2bb06f6362c4808b66874732a46d783a31b190fa615d88e487a30a3c05443c18a1a145483743bd85da549a1bad16d14a645221adcd4d1b5a13a438c8ca917d635343a382bb06b50d7e40d878b06ca23ac3ef435b8dfe24e217fd0f32ce24022165d00921e6061c79042c58cca044a15fc3d112590af638c870f1b550a9e0ab9206851723ac37c88330cc61b2a139c5871281085610e914e832f02cc089816d83ce0e9c0b1c38507a5057635382a682270d6c00a40978b6a15e41e040158166535404b80150166044c6328c8118e605746458599266621f442e8869194e59543e386ad02060fac2018b8b011e03f4a4794f518a64eb464e415d98e615e42d6960d1a162f143ab93a307f2314c0b680fd193a04341af8b8a8227025c00a80b302c60854275811318ae31f4227859d2e0a1bc443e885d1002506c5be810312a6363c1f5873b02b231e4651822d189105663809229286218ba089c0b3002a025c0b18215022608b4b82887d10ba) (ReplayFast.packedGroup 6 0x522c35789be800f0e8ca2582e4800b0f5c1c982af0c9a390c1ea81bf002a23041eb85b3055e16f41d383ad0c9a06f427c83970b16194c2f18a0303a22f440e7833d0b8e0dbc4c1850b04fa11fca89824f0c8211e400386af0d0a000c73280410009001e4cf8007084a512c97b9634855f19341ea81bd002a171c1d883ad0cb20abc3ab86cd0da614bc31f931311b10abe1ea83b1075a1964a59864d037e06f400a85c70b6616f42c583a7072e2304285865313c60abc23f84b183f212c419ac20f04750abe12783350c820abc2f091832182467c83e8b5b2d6629b2157d0eb136a414489091111ed6424407082af085202f43c346598c9a0f540df81bd002a16cc2de858b07ae0eb41d3839711820e4c32984f90bc2460c8cf907d1f3a294c8af465587260f5a329c09106b6367c4928db31af625da0bdc5e30bc205ec85f464d87ae0e4c00a85b317b9190e048831d9b66366218dc9e9063a0c6c82b4641806a00cc89941f983f25b3a315ce3904a6102447f45d5aafa1754156460f86b6241c4a145e596522a345a2859d16ad074e8c6916d1f0a3ca412681d280cf37d47348e051d0e019c71b45df8bbe04ec55f45dfa1e604dc7eb45b9a74e536411d450d84aa0862194cb6906522c42207c0d5081d0cf628690a880f3364cb218a81049a0b8419e80791ded16ae6c99643150238ec28643259f4e3f9c19290028ad71c3461f45698e4a1024b53865911fd0b1614682c48ac3451c8b5828f1f05157eaae8481010e2fba2aed3a7296609fa2adc127075a07022a8cf111fd2061c86a454f8e4a10522a2c9a522164bdc005453f9e66061c813452391864132099c9910265102e90d8432868b04c41a24373a436550c0e14247848e148c4db85a086bf0d7c841416ba9f605ac1b9840b2bc51466295804d106d145e7d0907f22c2461c52991a081eb049c07a45138d9a1b4c296450da0823d748518a53213914268ba8f8d232241d4529915487a33dac1e890da868b0c741a24111812202744d689b1022112462488a6889f740b40bd90ba89f33dac86d905121e6294c87544918922125c7cb44ef99962782276c127075a0722228d627024e1ca422844cda0a643b487a90dd14a63db2099c9950f6204cc7d2449d874e589c45a838528461d8c36d88368937101c7e4448d891a36f414688c32095123682288c31f8d114e2298ed702fa3efa229c18702f63bd21afc35f1d9605f47d9435f830e05ec775416582ca0d7a00bd0d12192005c3964437a17205ec8154377a14e306c877413f86ee04fc21b4451916a0fa2176d0fd05da42ba1b2c72906c9113680f8183216903d639496e306ca1b9c07a40838e52571404183e8886f43c409b813b1fa90dd675e83751ed1106e1fb84071fe2090c7f2440791863b8c0c3904687ef09343b5824111863f9a113c22721f90fa68f58837024a05e21cfcf09031a3f521bac1871e8d0d96093944f24d50d7e4f890fa86b702445ec8b6f003e2e021abc05f00ba0d4a176c17d1e4d0b466e6818313190b161488f6e857b1c34154428b830a3c1a0f9c1f304fd09c6a5a8404844f40540c38f2682cb05940bf81891f79059684681831fa504767c2837520e104462168796821b043c086944b02390406216854481eb14cc9ef84ee81db46c42899072815f44e47bb40a58d425c2a00ac0af014a03b43328014814b02bc18c80a4816b4b145de40a5816a03d4052888d18f9029605780b501ea2efc0768d2502061bfc2e78d6f19f2152c1bd82bb020204446a984eb2daa0584052876105d9044622c857b058a4dcc81b86d30bc256ec7eb410181da02bc05a80f51ade33e42cb8bbf06f60e4c16892291ace37fc3898d09167d03d605780ed016a03d4332811119fa040462b41118b9e1de45e18d290bbe033c6ab40f5815e16ac05a8111015e173c05a854b0ef234a464085df01ea040c0078c21075a0e4c80a951b079d047e03680a082231de45e140f58cca2f0c1bd8c80816b03b405a8271023e03d40b28bcb179221fc43e8879109622ac43488911756044448896e9044d04465e5844f09e2164c2e78be90b9a1a5438a8a1f0a32255c1cb811108062f8434d93b30bca12740e6963682cb02bc07a811f016a09c45da828b172e16e49338bda81eb047c05a82710b2602bc29d870f02ca03d40bb89112dd20af44ab84031766023c0078b70857b2eb45bf800f16d903d605a811f02ca02bc2e7854b0e1e14ec13885930e9203b42e691db1d5e3ab475887790cca2e2c5e79457177251540078161179232d45bb90c310fa2f941d68727118e1a6c8df835701ea1d548d8416585160fcc05780b5023e03b41c992290ef2234a08fc0af063202bc33280af016a09c42c985cf01da0af42e6854b023e0d7c1bd81650e2a26141ad435f98de1144643435b8b9e152c1c991b1245237fc705411f8b2614ec3878ead1d621de422983e9023d0af605782bd05160b4634d86130e920e4c35b922905d6083c13c8276857b02bc05a85cf0a9609c42c982bd011e39cc168876d10be216442588ef06b636ac66d86950e2a2614424844916be0e5c381435b8a6e0dec3a38e0d11350b466a187791a8d0af605780b504e20a2c38c8593080610dc15e8c6f0ef231ca15ec7190b26100c21b82bd1a9632ec4c288bd1cfe2cda15ec7190b26100c21b82d1057a))))) (q (q (q (ReplayFast.packedGroup 6 0x31c40491ea8287005400281b7035e06741d383ad036623040a19543055a032405c83a3031e040c0e785db1a66376a0e7cfc91f963f1c79f8a531f49072e99281f682c727b44fe82cb1b6a294c4bf4143874e00140ce83ad036e0054460814301aa027c2c485d482870014aa183a7033a0f5c13e83ad036606bc0db8015118251d40648015055a058c40495e10285058e2c184f9055a0e8c0c785db2d99050e4d283a3028613342eb89d88287176c2f18dd682772f745124027a54a022a002c015000a03d4013410b8ef22cec57a8aff02060cfc192406780ce1d6207ac1df03ce50ac1c983cf0356068c033c9af0a25009e00281e303be079c00a81cf0276009c0d480670216562c0fc808701ea0232085d343008e078c0ef8087019a12c408581f92dc61b543154067802a00140f3813b004e06840e788c10a16088403340a9988a310c3bd8c3280f32f4c1a28afb20c60a3482c4067865e0f3c1bc9207288e019c6db831c80cf0cbc3f89075232217bc8aa40558aaa14aa013c13b079e0de40e78015000a079c0f181df11820154025802700f24d8c03381cb240e09f4093808b011a008c64b8c0d015101e602a813b039e005400281df004e01e2085c281091610fc4ee4027804e021e98492a50886058a03cc0792c65019e00281a5002a171c02a820102760f3c0e781e703c6077c9b1827d02160284013824f0046021c03386850d36323c11a86b9027f01cc272410b802a00140ef813b00aa4d8c01381a50b8e079c10083cf06f2073c460920704f609f412780671ba21a6c05487290c5a01cc12b85550d7211fc075c979002a230428583a3031e250cb178103054a0d147d640a98c1e36dc1d187f11285009e085802701d649ac046c3350465015609d83cf039e005400288c105420884046848f0b8e35640e584d5024e486c1d48143047a0154b2180a9150101561bc81e7240e09f430783291b6e0152046c13b0542073c00a800503ce078c09b88c1011a04fc0e5921b12560ea42f2413f800a073c09d808d034a551c2d59632811b0054002822102760f3c0e781e703c604dc460813f0396049c90d920706f209f415083a90c1e179404642218d3615a49f7413f8276073c00a800503ce078c09b88c10b160694903832f05420ea42848007027e1fc209dc005078e04ec31281cf027600141e381e7002a078c09b81a70356077c11082870d3e4f64117413b876200141e383ad034e06ac0e7801503ce078c09b81df02760bac05094b3010e088434f822f897a18ec359413b82760ec400283c7075a073c00a81e703c604dc0ef934309b6088402594b3181a09fc11d422187620f1c0d183a7034e06ac0f380151182088428b89990f5a3862110d1b31942179209dc3b1000a0f1c1d681a3074e069c0d581cf03ce005446086b90aba1adc34d85171406175c09d41cf802a00140f38bdc837f12b404841b9827e01545b2413f8ef21dec5b4413b8122266418e4137a96e49c48fb81259af24ffc96d408d874636dc3f88de480ab1ddc5b340419f523d145298fea800f241c329400587ae0e4c00a8041000a0f541d883ad074e230402a804b2966022c25880d51c820494090921b037258d417f824d011a260ca80891d181a08ec01195890142131c26e85df151e26fc39c8425012254dc003408da966005446085ff1bee04fc5a9813680ab0f5c1ea83a7002a010400283ad011a01544c1813b00920494090921b0a3e149c253827d01aa01d412f865b27be228c050870705b610744ae86e88277015402080051c82390a02ac3d5074e00540208005075a23042ff8054826f0b941ad408d87ae0f541d38015008200141bc83b1075a230435b869f0d36023409b85af04fa0334092921b2a02093cb1a82ff0bbe2be42488c9f16a60f4209bc601158a327c321408d8c020f541d683a7002a230402acdf7055901061ea83b1075a0f5c00a805500820e4c046808b096215242af404187aa0ec41d68055000a0f5c00a804102420e4c046c04b011612c42af955d01aa13840118c0d0475022e35b86b90d3608ba020c3b1075a0e9c0e1852b00821d24045932f0c06138c046405587ae0e4c0e7944b130600141ea83b1075a0f5c00a81bf0b9e52642a4932f0be619f433d869b24e2161c23381f70b5e09f4066809f09060124092950111e2269403a89c9047a04dc09d82b50ff21fdc42b87d903b60154265882a827704ec5eb81db0fa21f5c3d280511ef210dc850849928b5014641d95ad00a2131209dd167230245f48bc813b083e1ffa09bd10b002e0ad497b87f910ae132c1bb81371fa5005e55a801683ef1ae436786270501073e1eb8393039d07ae2ed85d30a51022e0e1852b03d60edc1b0824b08ee022c48141eb9182074648c82ac839f00541ea800507ae0e9c020921b0372049402483ad039e06fc30184dd0b0d073e00a927108c611946ad8d7925b600b412d827d03ee110c0f584b30172117c506835f1b92197c12682b50c621fcc3fb87e50fb2088430f828f1ea906fe5ee801480830ec40e1852b17ba180c997836104960334011826d0e4a25ec34d82d7050100161ea83b1075a0e9c1cb83d7002a23042c585bd0b66171c0df864d055e0dbc002820129660e4c4c18653049e001c0e78bd10746178ca25963509f6150415a87f3119a257423f84c71baa) (ReplayFast.packedGroup 6 0x20c0b18087002a001c0058079011204ec0d6852b0366230401b808b076e0742045c82d055a022c48c4037800a00540038083001601e4044813b132e16240d6852b0366011c9a196fb006e216c0454163811204ec0d988c105de05f40b1816e82fb06b4075416fab4203d20b1c6370b050556883876511d901e60028015000e052403c812106a6097412c814f8106450a03cc015000e0524002800b020e230404181c9074e0f1448682ad0ba6176c1cf8226806f1b3c1ef80d8801700540418007000a053c02381550c060344005843300f20f140e28121014e00dc39b80050866117c1e2892d000e0afc0e280151182527c1af828d26122d9a005d21b03d2002a0aac083000e001400a81551b9210cc03c81eb078a02440e28737024e0484217803682ab020c0a78015000e001490d938d02960714295802101760ec412e83610d71053e0038005038e070c1e2840a8277049c39495c52e3e053a041c007000a005404186030bfe5784240958b0292071c1e28015000e070c090931b0009020e00380150276011cac58155035a144ca1588c102c637dc404809111da020c24e87e082c72304af08583123218dcb8f82ac82ab04ecac580151182001c0aa848129c237dc4bc4155a40e00544608007123205540e283ad055905560028015024e04841a9825d0d71053e8f585188287050c0e3413b802a001c09d8149ab8a0eb42ad971f08a1050e1e28a24827722340028015000e04ec46082ac827737dc48c95e10abe156c0e1839302424c6a086c153135d042e0dc8ccf012103d607a890681770eb41a94007800e06dc0cf8d0d0216001405d834d06960054ae28007036a06dc0cf81070b6616f42e49363021a16144f6910712fe0a440dc809112ee2d545ab410d9b9e004420484db0395042e00a85bd000e02ecae28005036a06dcb3d801b06961ca49b191f10d36102435b80d51c1103d63f887790ef6377205dc007036e4f0c00381b5036e067c00280150b6616f42e4858307a60e148f582ad0a1a02ea04fc6e709ea07e42984051a45209da003c007002a001402881e306960f2c0d581a9029e16cc01e9363013e10244c186450dce14c40f98234813f38242aa829d0c89014600a8007000a0d2c1a683ad0216343409383ad0382572c2e385b30b7a04346fd92a50d6e03340284007800e0014038c3cb26c1001e00a8005000e546c2d985bd07265384219858109020e4c91492210d721adc1a9869b00e2197a003d207002a027c0de81bb0b6616f42e4858b000a527c150800717ba02ee15083a90371027e00a85b301ea0704002951b07a62f7404f895d083a09ec05d410d8b0a0fe2085d51b000903d600283c5002a16cca8d813a81d7144c3ac40e58e2215aa06cc6b90d6e10e434d8414801716cc00540c9ab1650e49a180cc8177562c9a18e4f1ba102de18d89e920d60c7c8a3409f97ba129a045c0292c4e22d40e4852b07d212a421a854e8017486c087837328960434a69800b0a55021e0b9928e80f3114c29440418bc6178479b817d0eb900de50489ee80171c941254005800a002c99f800b006e005407a83d4807b01340f181df101e23fc21a86b8806f00dc00583d52676260cad34037802a00dc002800b2a8614ac1ea81e70336021caca858906ca230401e83a5008252cc12780ea8083001401b80150a56013401e816f00160f3c1b5954307aa066c1d281730e9e079c04395950b120d944608509075201046ac84a3293a09144bc80151182142c085818f00f258ba043c037000a0054005852b2a8605541ea819b2696079c0268365118200f40b983a50b06010404588d9041e37ea020c3a90bca145a01ec00b079e0de401b8005002a550c1ea819b03ce0d944608087055a07dc11083a3031e36dc08187f1200601047fa403780165cfc00240318e86045408c80e301ca007c0a4808e80170014005819d0ca9005e0c38f3a80170ec41d68005036606bc0db83a7033a00540fb81430b9e005caa1809f016e155c00584e309c200c42f981628063032405c89c30a1614ac0aa804d2b2a01d4017823d00620ad497b87f30fee1ef43ec81db0176073c21485228063032405c803103b61f443dc84071ffa3fc47fb873b25c900c606480b9138602ec871956f0935002e2e7809f019202e44e1850b0d72534c99280d9050251ac31d802f001600dc0ed87d10faa1f5c3dc87f5083600c201bc0c9138627442a2400b8172002c6ed803d006e1f6a05bc58702c5027e96584dd00a31a6c0e54017836e06bc1d383ad076206741eb81f70366550c064827d0b9e270c285805128ea031c036806b016e180435b86030c42161c30c8557013e565400b81db0fa21f4c3eb87b90fba1fd410083f70569080610087db0412230c83084971ea108267f2823f1fb9005e05b89cd039e005c15a82090fe5005e05b922f21c6109c00b409f8c3203242e789c30a16118431783f507b2027c0ed87d10faa1f5c41a87b9110a1fd4018824707ee230c10090612b26417a018c2b504021f6c4db803111861e54830842120bd080680088c320c9027e26681cf09de1684104888680a34cbc2e7850b08ce379c96584dd1146027cb3d80290d361ae4a6989a50c06252c00d80db0cb6260c478865f082a08f42a281db0fa21f5c3dc87f500a254e415a906083ef022c258808d2bc2)) (q (ReplayFast.packedGroup 6 0x4766f78e228233000c1f58d3e81d3562c25b409f84b60c2a045c6d70dc60fea01ec2f90501009eab58586802b38446e381811be5002e00280fd015600543ac80130362170c2e4800b2dd2056a00ac013036202ac09780131bc2005400981b1037a02ac0028a25004e120c23d848101fa1d641e68bdd028a0d241a080ad0e560c4434d8b34804f00540558013036228940de800501fa1d641e68585028a0d242b285bd015a0d0401e831080270054009800501fa02ac3ac80270b861d2c2c1808b013e274a045ca250e9604640e04027800a02ac34e80270116525a013c69d0e96170c074967b05be09e435b4013800a0484b268121015604bc00280270242004c5ee80ab28410426048809d05a5004e08e80a30a96049401380150212120409080ab000a03f41a886b700261a6c3959580823b00141a481248213009c055800501fa04242de87590b09042601380ab02420054ac581c1000a03f43ac83ad0b0a15942b183d705d655fc01ece552b61009e0558121144a031c01e85c7002a009c066809fa822099c04f4027824200140558a25018e00f409d87eb055a0424013811c8213048400280ab144a005406a8108827700540558121144a031c01e85c7027600149e2958b03821fac1d882ad0b72047608e89e2827703543529552818f006c063411d8a1602ac512800501fa27546dd851d1b820bd4501833d092605fc08e412f8e921d342c1812e82670354240963a825f2b0c714412d9306154a090c0ab29d900269228009065e1c9cb7f40eb8c6a271a06cc1bf01b21dec3bb8a0a81b3283c3bc8a04802b02ac1e980ab01d6280406c800501fa1d642c4858308b21d3408c8121090e36ec00a412581560f5a090c0ab01b203ac500800501fa1d642c484df0213136c1eb814b069e560c08441198ed20c0c1eb410d86920022083c075081208da075c0d90156593c1eb40d98156001407e87590866568c4a0400d81b200346f0841c81b3378401b40c980c2017c40540c780ba0422060c459024902e63bb853c815f1de46ca40ad81fa1b6c16480f0815302a43bb8779188102ae1c78004813f19ec2078d7881171d3c063826b066d021e3bb8d1a80830ce41994037aa2e389a010c02300320084136845c802705948d6803709761774009401592f200548d6804119aa177414540858d6e1ae434d957881075afc3ab40798902544a038c41f08523a6202bce0719c9014e1d4810a807b152c255403782f612ea00ac2ed0686062c0bf8ef48027060c847400b8b062892003c1d32349001600580050792079c00a80070026049c394834b2e4e0a7447f8031930600f4295402f858a02ba009c00500e2002e00994e1002a0014003800b00261d240a980310a8e17cc2bc857d005e00dc09395c5075a0d2cb4288b50022589c1e9802923d605e427a969b0eaa09c2017c7492b1613b44cb8353014209641c9956b2bba0212009c0050016054c003803100ae00bc3008945002609640419142805f00dc1d68015000e0014005803100ae011c0418127038a22d42a38e09015a57141e98079010e161c92a85f301b200ac05586b70c7a53fc29882b7264a0a040ff834b0c4218641ec951b0e520f8c017855706f2055c18a80c10b9e2304285809f0116032405c891b14761d942d18887111622143de87f70fa20ad4158805303b61232064c0052a36001c00a850b2112032429f87650b46222c44287f70fa20ad402981da8193435c8898fd1051a1d9459d810315e902e6234842701720324075812f026a3b0a075c1db0fa21f5c3dc87f502320ad41208ee08193275c77e8ec71dbe04b471840b99e263b947828043048204bca9b408b800e001419d80eb0172022c48d8765147502e605c853f0eca0322075cc5319ca2e6c59097232a7e0ba2064cf2d030e406a05cd10321ae444c14687651641027e060896f013e022c4e0846912ca0c8c77f409f9fee3134871408b884e20a42654087ab8a1ca40938a170052027c563840480f3002c03c8030810700c40648057800a002c00a800702a613b4a72835304b2015c8a140798be61ae202bc005002a001c27680312a3600dc300814309ba031a01bc005001600c42f994e50d7100c6002810d001700c40058037000e06b400a86030a5602241b0813b036613740f74031806234340188015000e001400583c5035e03aa018c00500620054003814902420d4c12c899706ae00dc30180a7029d00c600a8007006e17fc0e48005078a020c00581071432180c0a483b109ba161c279852d0e4a14ac21a84d7082a00ac9e989c32b2a00bc05c81330a2612bc143959d0c9600c41138551062e090421492f68063001c0e483b1002a052400280370bfe0e9c1e280830016041c50c860309ba161c279852d0e4a4f4c4e1852b2b2a02e409985cf0a1600c402b8e0107022bc202bc02f00ae021c147807906e9021e335818d1df901e6120828f2b6a10a47b14031800e07241d38015118238641d88149000a00dc2ff83c50106002c0838a190c0613742c384f30a5a1c949e9852b2b2a02e409985cf0a161dd41948d9b00ae00c4716837480af062c0c48eb7051e3b2a018cc3b00621f043e187f710ee0ad402b82410a8619ac27f90d6806f002c03c81b3000a041c00a88c10106001c01b8df702aa183201bc007002a002c03c8005020e) (q (ReplayFast.packedGroup 6 0x3ae50d8a15001e284a074caaf149e2a640078a6480ef14441e080ec8077016403b803b02122aec56d888102ea138c27080ea8077016426e84e109c603ac084810f0b0e1dd444084dd150629bc022868b01e2290401d80e9144d043e084805909c613840758077157a22046e1410980b20014078c06f17a903ae70488dc81d30ec40f740218c16098c66e400180020082073c0010265004e0008012815b0004056400b8002002a072c00105ed037600080f081b7000418440d3800258ea065c00115d5032600094108187000441e40bf80021ba203bc05909ba155c2c3406f869e0d444374059828a15dc0378077157601642bb8abd0eea2ae203bc05900de0514446807714e2180c56d8ad70e162a94275943914520e7450f85b5152901de446806f028a01dc30184eb017e1dd4a1c85b3008600fc2da8a1f152502fe2d98ad915661c3c29c85b5152e003420183b880ef01dc55340b99492007c541409b8736244a045c5a5099102062e785b3032d0096012802b08c6206203bc775154501c64c08dac80df173c941819680b316dc301404594de0e6c52c404394de0e74513403f8e161c54557403986920c3201bc8950ae900d61aa83be804f1c2c07240158df61922006c59912ad000e37d85be80030004030805d001a1554001400d8002032401c800381d6000699080270002000c00681510dae1b943088613187a11144d49579123a54346ef95fb2dc61f8c0068027021603d40a181a71d09000e00080152642000c1f5802704ea121436b81931b2e54343f195fb019a050c0854015a642009c7548001001a1b5c00a8df32a8e37841ca95fb1bbe2e6403b82ad01721b5c371808b0a59005601380151b8e000c7548429027200d42348ea313fe064c72b823d018600da01ac0271d52000c27f80151b8e29dc0c680ab1ced005600180271d5210a400680352b16034c6ec80bf1be6395c01f813925ee09346588e648003009c00183eb00023ad401c801509ba121201cc00d0cf217e43584015800610ac2e7800d004e3aa40218dc7002a528407380db1c0601142348ea30be2045c01c873707cd0116013800d28c63844aa3800307d6184408881851cee0bec182873d161a335a00ac0271d52003400186d70cfe1b8c6f984ff00e211a475185f109ae4a8c2b68eb32b9a01ba000c02700060fac00a8059090a000200ac00d0bf230ba000c5cf001a009c0018ea90852010c6e380591d4611a406284cb10a62144417879f002a000404d8df300f6518c7084015804e010c6e380031d5210a40068035002a5284aa3946301ce384470181852bd639dc17d83051cca092471a4015804e371c75480031be6005427f8139031a011202cc00d004e1b5c33f86e30be2135c4a792a30ada3accae6810f1725011601386d10c2618443ab85cf0c2a32e465b8cbb197a1bbc343875311d222ac02283fd2b3e22ec9c18076808b009c754800d00063a6c1ed83ef03320eea021c003004e3aa43688757001a1b5c06995971be6384427f804303062a8c5528775109a01da021c0272b16376401f8ea9001a034c6f98139000610a401a8e7704fa395c05f88231c690036006805d00c201142aa80ea806f009c72380431cae000c01a92f6801b009c7138081001a011400183eb0a9655f49ef850b00b2037403a8441090a01143098611004e4f7c63d8eb502123a8c00180cb006e082c1f684c108d22a440748dc681bb000c0138c7b1d6a10ac01a86130c2e04ac0a68153028e37cc7328e0301ba09442dd8315063e08dc72340cb806e000c3088a8307da2b2a01bc0452afa009c01b8e2680b3009c006804527be31ec75a8e270102000c1f586130c2a032c23384851bf6136c6cb812b02a610547328e9b04a20162065c00d0196011401393df18f63ad4abe8e27023a00de01b95850231032e013800d008a4f7c63d8eb50c261844001842b2afa0fac36b86e30dba1b446a18d3d161a193c06582dd1376009c7138081154600dc979813a823b184430995348233009c05584168223082c541400d804e01143098611001a37f4084400d801a009c75a400d804e01140068cd11bfa0244087c0271d521cec732400d808a009ca9881210c26184430a8e271d523a8c040813d001a567c21c92a90a1655e4723812f022100360138045012202747138ea9027a020436b86e3021e348c297800d0d05043e0228091013a009c7138ea9027a3a6c04086131a6a0eec201800d03aa1322075c3a1019201340258049004e184c75a8e471d360eec07540458cf230bc2e784d70d66000c01386071d36107c0228e27006a334472b87731cc901c630886132a8900de013841d28ea00da027c90b0ef62422013c6790d6630bc4ff825b00e2009c02740718d020a02037c7371725009e6178679004e1acc270880b00de01c4a0d810e80e330bc01386790d661384405806f0bd24b2c33f86e30b0e51e42ba4027985e17a42f985f7000600d433c86e5023a138435992cb265e32c440581930c0e08f42bf825b00e20f7401381250f2a1f5461785f30bee04742e780050231009e36b86e30dca1b44af085c5004d04660ee8118828b180c2d685868287395c723828f1bb104ee00180351c4e27d4732412f8486090472641198dca0c3c08c8e14824b020470b80c31b7101c603880028243000c21384291d41) (ReplayFast.packedGroup 6 0x15646d813280a3004c004877501ce024200bc04f0102005a00dc0090eea004a00bc04f002e16f4051401781ce004e0099627072e007405b805102e6263c0278009002e266c345815714161bb49b6817a8027013c00d804900250146027800500b602dc02e805f00c200446f4805b00ba017c05b806100aa004200bc0b700ba016c02f8061002e00440288055874e589a028c04f016e005c02d805d00be01840088de90009005e00e8459016e006c22a89ab002e013c0248013003a4aec4e7804f001202dc0b9898f06fe589c1cb83ad138a5ab44b3401793d6013c2b380c7138a01544e787810b26014429b95e12246005c81c401b803605be2e780b7009e017402d805f00c202040cb9627142e0e9c008401b8b9e02dc00e80090ea2013c02d8019008e01240508081032e282c06389c50036259c007898f06d205cc139401b809e001400d80192b8a036c0bc40e78eee002205bc04f0092011c0e180810025012e0638940803b5ba4a6a94df0b161a8c004804f0092004c05580050b92067c0b7811b027a00741f983b501ce012c0ba808f12e225b423989748097013c025804906fe0b0405b833b0fce05844dc93d480ab0174026804900c216f402a4009801204ec027401da536013c02480052c9a16dc0cf80128013060c0c089291316013c00e8049000a06141c7800912c605fc1cc8a0f023605dc4d34185876a0eb40bf8a0e8307044402741818762133a0bfc9631316007c502417d86f23422073c6a30236039a0a9c68902a505ee1d8893082ef133c494804d00961a8cae896e913f6272c4b18403042905d60478947043a247a073c95f143a25344a4895b12aa2544006c4030a760032028c9eb0a160174026804700c215346f589c4809f013c48780bf00a20e9c1d6820480a3013c487801b003205dc07380bf00a2245c48595cb02f216b40ba40e7ac4e0146030805f02ee013c48780bf040a249c1a48749079648a49a394e100a25774073808482ef013c332890e82eb1de4484404f809e245c3ba890a809f1a748f7804e82df5ba434e86a3008e017c1d9939282cb1c6c33840b7859a02da0b1c005014905666bf8e2082ab1dec0a740d384c6034a0a9c4eb08964eba0a7c0051481053635c92db0be64b1a03cc25109410006aae800100f1052e1cd871700ca1e2cafe86750cda20941b34149a44621f442e82d505ce16a20a3c71b0d26087431c41458ef62c220a1c03b0bfd0276048809d026504fe34586f705760df427381e4827b17240594133826634ec46080b282671d7c099875112f104ce69c813328362eba099c2dd0265034e38c80d28267001454e412b89e60dc49384007800e173c0cb8a78800f001c0998cc719860fcc095400794f200140998cc70b0a04f4624837f027e0e3c00391b2827f3304661858b0b22537c664413d94f204ee33b80048267044453c412b8eee3322090c0ab000d047e11492a5075608c46fd81df069a303a08ec69b023d034e201860b0e8e13c422788c52aea5324423822b23b902fe05f869d2dd20474069811fa8561c04a0d87490726538435b820f01ce09da08ec17701be50aa05fc69d017e03a68f784b8817f173c305941b2dd205dc05f80df14de291c5178a630eae1c3415c86f3067e35fc1f98a670b02598427388d110fa1cfcb6a864b263a298205fc60b28365ba405f8a5914822a8c38d80e901d70fcc55c40e98582139c43e96d502362a4a05fc60b28365ba438680bf149a0fcc52880e90236292a05fc00f017e0fcc54d40bf801e02fc08d8a88817f123c38686310d3a5ba490480be81d3163c0078a2d01cb0aec15440d395a2295c0078aa0817f0d5470980e9001a100c211800f14ad02968f38053add203ac5134035a7ea535a003c11f03560294002819f27ce06940d480812836078c9e28009017e00d4072869f0b82161473c805301a6001a072c0a5025603d42b0810a817f1a742e588cf292d00d6002811f0356069405293c5001202fca0d837f006a067c9f3832903c604740d4808102661d342e085bd0276158c09581210e5604f407282d11fea060c84f413d850e5774069413b814a014c1d494b30ae504ce2c2830102c242da05fc005023e06aca0d819f27ce020405f8c93025f32943bc8ca8824b16141d440bf800a047c0d5819f27ce020409280bf13f10496002811f0356069405293c5001206a404085c1024900261a48008824b506c2c28053079d02fe00293c5023e078ca0d81ab014a067c9f381a9010202fc2c285cd0fd6049409583a8824b2c3c3bc8b1280a74f14a0d80a50a1a014a05fc005278a047ca0d811d035602940d4808101fa1d342de812506921434175812105e61cac05f856300a504ae10c813f0b710496ad9811e8243078c002869b01a60a1c10888ff0cae1ad421a8646823b047c0d58005033e4f9c0d48081283604742e180d8823b012c15085850752248c48f811d1251001e2c28006823f0204005403f807e2acc3878ad8823b0dfc0b090b08233179c01d4117ab361ae2078c09b145624dc539409b8136291c1ce8a12807700ec2be80f08223506c00240b98172297a087ca63149a007c5514109a8362e1a078d41b28560e4c38083d705d6085c91087e90046557408f808480b3363c1f5873b02b100ee02c85e929be00ea044c0892bb103b6525896114c1)))) (q (q (ReplayFast.packedGroup 6 0x1a1c22b82fd0e1a00fc54b8ad50b8e53ba00cc88d00064d0c2ab81690cde370ca1c81e7001e00ec00c4041807617f200ac87924265a0402040038176000c00a8033800a29ca00ac08f07da112c27580cb0dfa09ac019887f10fa1e2c44f885d11d613f4031850705ce146c00a8ada8067023c1539640802b0e34b1f400380f6032c001861d002a21640198cbf150e018e27589528067005442c883f00f6000c30e80cb0406186c01982bb0dfa112c05d84eb286a254c2d480c70a0211ac06282e7086224543c8879f2ac2026403e9672802b02ec06582bb0dfa18243a284eb0ff601ec001801510f243e4911844b0c36192c031878f0c662b540458ab328522a5c24a8ad90e66054a045c50b007d018e0658003002a21e415d86fd0c121d1427587fb21f20984275807b0c3a032c30d81ff0dfa018c280885f108650d404a828080c71ccc56c4015a42621e465f8a87094a19d40204003800619d40458879002a32fc543804189d65b2200ac08b000619d433480cb057601ec37e80bb10f218243a284eb07da00543d984fd0f6a0b5487c87fb00c622842878733108a218423580c7018a0104080408b8196226404584fd0175000e00184eb0175000e06582bb0dfa18243a2809300061fea049c0cb1132022c27e8aa727424b14252408b8ffa0aec65f8a8706f6084a001c0cb2426129454380cb2426129403d86090e8a112c344878f154e0fb400a84fd0f6a0b5400188a10862143c422846b018a1254045407b8176023c27580cb0dfa18243a2844b07da1efc39783e5064e081c44c88a1085a174443c88612c8216a4063895300f603fc06c80d110ea1f24049850f1636059a06cc0cb07ca228443087bf113221e4b20807b07da13ac4a9872f064e112c37e82070ba212fc29a858b0aae034447e85fb0ea21df2068c0c50f460262065c0051489031e27583ed0b5204e428040bb800a2a9a02cc6f10de61bbc5d840098bd60022029c16300a6506c5884053961e05142e780bb018e2c44088805900a62c4a02cc0591606032c9978b0881971de45874059961e01643bc8b0880b3031c5888059018e2c443ab80fd02c501665878b050de215f42bc8b01014a2c1c224859d2e0a13ac651887d16162174400941b15be040c02c8952818f2c3c3bd877516124e0c58940bb82260292051c5b301b1026e04e8159104d023e0028a86810b09a414240638df6188c280404181ee21c201ac2e30d6500ae002893480531a6c2708062804f4c9403a89dc80431c8c8d7400f82da003a00cc5b303ce0eb409384ed0c020344464400f801e083c2a48547001e1a6c96c8010801f02142a485350b9e4e0c01086f10056006414494390d42028c11e80271b86003c05c844b254a135c2f985f90bda31b42ce91871b1e449409a83fe804f0eac350834b07aa17e435b4019805600842a49383010a00a435c84d70bf200640138db1001d009e6d884eb1b86009c04d8a1f18d900a6014802b00424e0c042933b072e0eb46e18027001e13ac50f932f01d9003e533800f14a100a6020802900424e0c1e583c52d0a00d2020c54700820f3c1e9825d00b90106010854727060eb46e181e707ae55e49148040805300842a3938303ce00a41eb83d32af20eb491480e480831dd407c402983ce00a41ea83ad270600846e18775072603e2014c02b23d6323c01480212706151c1e2932f082a19cc01acdc329ca1dd4a0d80f88057021401086f10a92151c9c18535029a169c50b84f30c961e74065932f0cba01740638019014600d46bc868d0aea055c06d80bb06f204641ea833b29ca0c543949255024e0ff420a802b00820adc0478a7315aa041c5438a9704c6182c3458888811f1c2c39f88d711a222ac40e83f106c6023a08cc3ad01c902ee32e83d701760f4a06dc0db01cb03e43ba8dc2819713cc50b85a7029a54cc035825b019617cc9928d790aea51d414040cb89e6285c2d392490ada51d4b52402195a203943ce938315b21c4c08c8a83004211249978a9280434e0c56c871302322a0c56b868b01ca0534325860b14de02142a4802113ee4fec64888e915962e5432e80c7014900860a6864b0e9a4e0c56c868f0e8e152406d8a59004202941c780ca81cb4e0c56c871302322a0c3058a6f010a2ae427581e701ca2b5c2c3813f14f6053c54987eb008a287a072d32f28362a4c520859d01c904669c18ad9010a50e450b934300862ae43548a92820f296c0a08ada81cf2a1405f8a86810b02149c18aa6810b2a8c073854728560e4ca7087010be617d404283d681cf1dd4552407980f2205a004c009023103660048142818f002414f40b7801204aa053c009023d01be004806e81470024238403b801200ea01bc009006d009600480248143002443940758012253a030c009020d017e00488fe80bb00240f0405b80123032028c00910cd013e0048dfa809b0024053404b8012088a024c00906e1011e004876e805b0024155401d80120c1a00dc00911510066004886e802f002441c4013801200b2008c075001300240f3801080130074004875101b10046028805b00ba017c05b804f00c2004c008801900121d440238049010205bc1b480a10b0e012a009c0510b9e013c0cb8051002e004c05b81570012013c0268049142e13cc29987290036264c4de895f0d1605cc37b81ed130d) (ReplayFast.packedGroup 6 0x294002801303ce0084029810c802f005c041802a802f00b400981a3033206940f381df002e0014056802f006f056c18883cb061d00be0f381a50332068c0168017000a0684013801303c604341c88072805b079c0598027034606940ef86d30dbe1b9c36c80dd066246bc1e5800505e21d646e2401383ce02cc0d081a3004e0a840008199034a00b401c8013014a00940418935002e134401b86d9000e0cc42ca83cb14e60d640174083834a0bc200bc0b3126a1344a378016802700e4016812303ce02cc0d081a3004e0a840008199034a0014b268021235e1b640418013125e00941ac838f005d00966e69097052a3d62009c005004a15d423281fd0025020e041946f012a2d0c2c98b2e812b16542cb8b24807300b40d081a3004e0a8400081a501d60294002834900720c141e74039805a068c01381a10542069400080eb014a001401081e70072014e1c8810a805b06840d18027054200040cc81a503ce077c0ad802b01d60294002964d00a600b404a8d49214a09f41ac916e812b029409480f302b6025413e839101de24aa04ac0fd014a026c3ac80948137452c859824105c100b67af8ec106b209f47c3402b83be04a407981e7000206640d2802d000a1d94a6f802b156500b60cc81e70342068c0138001034a00b4a6f964d01fa02cc150809b0fe100b60cc964d03ce06840d18027000206941c894df054203d2013c02d071e009a015c005005612e2013c1a529be068c0d0936303ce0014013802d000203c41c380c2804f00b40d281e705e2009c1c980c2805b068c016832d079d00b60d181a103e614341e7402b805616542c9946f152d00060588001000a009e0f1802d01da027c0d181a1069e0d246f081fb004e10240ae95ec8163000400281e3005a03b40cc80fd013e068c0d081a503ce378404e929905421d640dc80db0ac2260c2e9844c81371d64057409580a60dfc94c8328805b027c0d183ce802f001c2ca846e8003068c0d292990342068c04f80b1014a078c0ef819903ce030404d809f016202940d081a303c6077c0d2819903ce12e406080db0752175c2e983cf02d224d44c4848f005a02546e98f8b1f12149422095e30002005a016d17327be00b204acdcd051e02f48a9915128b6025429287a7229a13dc8a740c1879e095440a832d04721024af640b183460f3c0f384b9034206940ef937b054209541968dc528360d4a04fc393013d026e09b809b0a96454c8b9828f1f15027e0d181a52532079c1c780c281034d2c00c85970b1e36343bd8d8a80e70a84059807328de4d0c092808280e702c4060857480d701cc61b806b0ef630d2035cc2b00d6020452a406b986a537c61c806b00e7506c0028a5480d71dd461b404b80e601ac2bf80110096027a07bc3c9004e491a076c351069e0042075ce3d1eea0a347bf408381061654a3340e9843e48a4074875b007601ec35c825d1c9503a60f3821e819b38fc06640e5800a0032071cdcd213d01d61e597350d6601d435b4097a0fe458418f91a081072d3c2c68b4280fb00ec302400d946a0034522807d1472025c519859d09d6113c2ac878b11f2020c0718a2f029e1c2c00f840d145a01a405240e3829e003452287750cca290a04bc0e9265e12e203ec00d148a053c3ba807d1486025c041c00d148a087c0a7407d829e0034522821f01ca290c03e8a31001a29142bc87570d9a1bac3808a35147a020c23180e301d628bc00f8093145903ae07285b11485038e1f686890c120034522870b1466112434a8743146e167c2748539106228fc01484132b7a192c1f28899114223bc42a878f0ff6218442496d106ba0c8407181f1058e14143db81048107039452185790b5a334a03ec0e51486053c2bd84590eae342c03e808281d3053c0068779148903960068a450eea053a006c0e5146e5ba4516871d01d2046c51980eb014a48b41e186ab0e3e170c0a78a3f001a28e2075c0e901ca28dc08d8a330b265ba4516871d122228fc2018195115a21b490b8a3481d31a7407440e5a70612e405f8155148501f6072807d148503962b394e080fb1b4c3ba8a45295a01f206dd15722ee0a3c7c740d981b246ec2e991b881b317742eb91be802b058400a40d18b22052a03dc5f300f500861d78020819716dc09e40378dce00da056c6e10159016602c84b4818f163c21e40c58b8e05aa02ac05511d9030e00280879b8a12e200cc0190ef2021a05dc12f0eee35ca054c0a918621764619407180e236a2050c0fd0e9a030c05040998eb2160a04ac47d2db248a42c44093801e5c7a047cacf00062af2044c07d0111022e13180a48113001c488809101160224b748a5905822b4407587410b1a13c49f4875310fa238a045c6f90dea053ca398aca81135ba452c82c10e3a1004075407d8ef612e2003c007155601f45574007800e5354559400794ca001c5588775155d001e0038aaf0ef24cbc5554007955e2a2c3af8007014a0d5415980690435001e5598aaf04360d545598aaf056600fc1ce8699091e0a2454c8089155219bc53a822d000d02260f385ad0af224f46af86010112229203ec7790ef62acc05f8ab080f717dc01d406397be4e8c5f540199a3a1dec68f4003800a00644468a73148a0aec05d80030c122b6403d8a73148a2b6c707806280f704749a18ad5057a2a5a031cad90576)) (q (ReplayFast.packedGroup 6 0x23c0128b3e811f044c1d88065011e116c6a9408f822601941b68cf9008631f41bf8005177a1e2c44988eb1b22358a046c37d0df20aec0694087810e41f424f907e810f021c8ed8515239d021e24f93d0808f16b402340098012021a038c00900e1022e0048dc48107002405d401980120062040c00901f101fe0048da080af002402b407980120e0a03ac009021501ce00480a880d700241944067801203d2032c0090779018e004856e80c300240af405f8012367a02cc009015d0156004897680a700244fb404580122b5a021c0091ad901060048aba807b0024538403980122b4a01bc009152900ce0048d8c806300242c4402d80121612015ca9715aa100c55940258b9e00ac013802d118200941cc9329104222ac018811b11821dec2e783f3076a4b0c01981611aa609946814033a53202ac005819f215500c61aa8088804b009c015877b0512296400283f3076a537c61280ab25860f4c0b082cd0352067c01280e2805b1dec013837f2616192c0158a5906fa0ed401692c315a100be07683ce804f00ac3bd87770b9e0a241aa87510152281c07a80271b56372c56c871b043a1dec131837f000a4ca4161829706560b74410824d026200b43f688ab005d009e3a885cf005602a4160828906aa03d43bd877704c625ec6d286870dea009a017c29b02ca0d1c05e8078805b0e64160877b04c61a4ca5493ed2e6e051c10e9339026209341a380e1114e22bc409881d0f1a1e943dc87c526520a6c08a837f017a516c35d807e80575ba43bd877715b20eb4b608004804f194456c4009a8360022001c00315b5008645c92c529e5007e38c80c68023110c06b8010802f19f401e828280130014004801f014a005c001870b2836003433280212e12342c9b983790b16342406f402180121994a0d800d003e029400b80030e161d7c01087570eb64d0c06f83791a1200bc0b44021802e000c004857d043d002633283930006005c07483cf00120eb405c401f802e000c10f8009000650e494980690171002600b80030e1650ac07e800d004200242bc928d0eb6037c1bc801f1a12029498485ad0055007e00b8003285600840048579251a037c00f875b06f200b407e800d0e02162c49e8cd302ae111c01380a5261200ae0f3806928da53942ff4027873a232c4108ba3152201ac2368093155900260168021002e50ac38080030e161d7c33280df00621d6c004807b254a029401580270cdd00ae20688f711e6227c93f802b08222a7c9998ab68063005c001942b0cca037c00f802d004203f400687010e161d7c1bc8755005e342405293090c9601a40878a510e5e2952017c58b0cde079c00785fe805b4cbc010402b88ce2a445448ac909f9008600b821f0007506c08883190006119c5539267011e2b3c3ce84b9023a07d44ef83e1152d0056009811280070c640108003005600b400b8751005e49bca47857d06f2018c9d182bb1a822b3c00a87350ffa1cc43d4402f800600b400b805524ce35045678d7f28364d0c5ef80cf1a2500b60888abd2e9e2b3a015c0030cca3274a8786650065000e18c941b00420014a0d80031ce62af2010d41b0ea200140734017a836001400b839324de02449a18020802f00ac00b86650056001416e8108805704440158ab929c215e404881f5004100ae933941b005a00ac017816109d6155c0a780590576040c00a87cb10b2064428181cd0a6a0e4ca70803b05b100be2ab80bf15062b2c56c839329c22e3416c807b1ab22a4a016c111154500ae017802b005a2a8a017cacb005b0dec016402b805600b6a0d814e80570de42ab835506f602fc5418ad9029253842c5859b05b201ec003802783ce003c0204021802e00840138e731505009e54980bf15b21a543a18aa32836119c1c982eb24520c4c5658b9101160a62010d41b029e005c15d86650b9e2a4c05f8ab915462b64b6a887d0f1601940218045014e248456840178cca29ba009c01303ce078c00b85bd004e008409b4027802e16f446080130002079c0ef80670185005e00b88c10026079c0ef81e3004e030c312922929c20b6418984810985009e3f593c500c20234129951c802f004c460802b0002079c01680271b860014a0d80a9005e0f240ce81a70356005c108828705d6130c240833d012e0204642402f80262304015802d03ce009c6e18005283603f41e7944700ea042c0668099075100b6460801303ce1fac1d685310712030a015c1e7074e19941e780f70185009e04e87790eee009c6e280a9017603446c44027a8360014072810f157229640228224804306741e7834f002d004e1c98012802f0004018805e8027079c05584b9078e57446e2400183ce06940cc81a10346000401382a10026049c00b80212ba200ac002964d072203d2015c2a1014a00ac078863702d2134c1d44021802e004c09381a10346009c1508001033206940f3802129be03c431b80c502d100ae05f866501e100860cc80052c9a004c09381a10346009c150800103ce5744a0d80f4802f004c09381a10346009c1508001033206940f380eb014a001407e964d002e57443ac80f4802f06640d081a3004e0a840d2800101d60294002964d0026049c0f383912ba203d2009c1a10346009c1508001034a077c009801701d6029400280ad006e06840d1802705420694000801701d6) (q (ReplayFast.packedGroup 5 0x484005801d01b24a94033400b800a005448c8351135d0006000800b001e0f4a005c011000a000400a8351069e013c005802b00e60e5c1e283b100ea007c03680d509b200a40418019004e098c0068079000a0d44a398085002e1acc00d9579006e154a014c02b002201cc048805f00aa2fec1bf82a2803f004403a8005002a0d441a7804f001600ac03980fd01da0134220843b0c52006c048805f00aa3234377837f18960e2a00dc0311bed005600783d68003003c00880130036005403281e3000200ac0398005005e007c01480ed086a00c40434029802200ac00a8023002601940418073079e0ec40ce8075004e00840148078804305842c6844b0041007e002802f002a004c032808303c6077c000934309b6016c00c841901da1cac03b83cf06fe0ec40ce806b00e2028400f87ef006500be0f181210356136c0174011800a1a74a6f800b015603ec0ef86b30db6004435b402b95820012011c05700461482012c02b004900a603186d90051000e4468002806f13cc3a680fd0d361c943cc80b700920b3c0b880c9116500a60508004801f0e3c1c2800480130e3ca3983d7244201bc725807c800b0014001c003118200a4001800f0011007e348801e802b005401440118096004201ac71d032a087445388af103a20440ec402780ea009c041402b8e2a1654206401f8806007a014c0130005008e3ba826e800f327c003401d8026006e0f381510259003605a8366800f44942f191d88007001c00d803500062b64376850b007e00f401c932f152e00dc052869900462af433784f1089e00ac52e801d15aa0234560800c803b006c2858039265e008c3378035157a000c56c86ed0d3600a410792cb00ba2a1c00e807f26b100ae54b869904c6000c3a382c100561a6c4bd92cb159e29fc0eb402b952e1a6456a802b14d5008e01c81e7006e00d400d850b1b862374011807b022e00ea01bc293007100d601b801b007a00e499781e705260294131808118da1dd452c80350fde014c568869b003900e600d8008806f1c5400d803d011612e499780370eea00e454940378036022c25c932f0e2a00f401b80398b3e0eb40348ac129d602940be800c804716b40f38a7b008e18046af80232bb2229201ac39b08ea496200dc01b023600e41da94df07e64b0c065877b15262ae456886bd1505006e34e80390a1600f41da91ef01120de41be83cf001a00d400d4039823600dc1da92c30072100c34884890972164c1f98045008214ec27888d523da12fc360400f801e028a01eca6f011e12e401e877529aa29ca047ca6f0ef600f2021c0310ae10096557819700ca08340218c7d0226) (ReplayFast.packedGroup 3 0x3027600140f38000800b000444680090009000604e801100160ec403a8001005601cc0418027001a0484011800f00f200b4010800700260192007c02b002201cc000800b076201d4013800d0242020c35c864b1af200140218157033a05c4b9b8015123201c41a889832df201442a9400d8106098c1cb86b90c964d0c35b80190d36003403880792e6e4ce40ab926900b20184a5b88f50049002e00880010d72192c6bc802b00e60274041800b26864a9435b801900ea019c013869b04c601c400680352e6e01e4b7880648017027400880010056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33934 : (runProg 6 (evenMask 217) (s33934,get4 s33934 0) p33934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h86 h96 h106 h120 h124
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u96 (R u86 Z1223 86) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33934 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R Z7115 u88 88),(R u1 Z4 1)⟩,⟨Z873,(R Z4722 u124 124),Z873,Z873⟩,⟨Z1776,Z5453,Z1776,Z1776⟩,⟨(R Z2504 u128 128),Z6214,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3739,(R Z7288 u46 46),(R u65 Z202 65)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z4844 u78 78),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z1965,Z5558,Z1965,Z1965⟩,⟨(R u117 Z2748 117),Z6582,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z453,(R Z3992 u78 78),Z7450,Z453⟩,⟨Z1329,Z5223,Z1329,Z1329⟩,⟨(R Z2157 u46 46),Z5727,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2977 121),Z6782,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z657,Z4402,(R Z7675 u88 88),Z657⟩,⟨Z1519,Z5333,Z1519,Z1519⟩,⟨(R (R Z2396 u78 78) u106 106),Z5827,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3317,(R Z6988 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3594,(R Z7141 u46 46),(R u65 Z28 65)⟩,⟨Z940,(R Z4777 u78 78),Z940,Z940⟩,⟨(R u4 Z1825 4),Z5480,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2582,Z6326,Z2582,Z2582⟩⟩,⟨⟨(R Z276 u78 78),Z3782,(R Z7337 u88 88),(R Z276 u78 78)⟩,⟨(R Z1176 u88 88),(R (R Z4863 u78 78) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2003,Z5579,Z2003,Z2003⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6654,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4214 u106 106),(R Z7479 u46 46),(R u79 Z526 79)⟩,⟨Z1353,Z5257,Z1353,Z1353⟩,⟨Z2220,(R Z5753 u106 106),Z2220,Z2220⟩,⟨(R u121 Z3037 121),(R Z6835 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4543 u124 124),(R Z7727 u46 46),(R u79 Z736 79)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5365,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R Z2423 u15 15),Z5855,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3375,(R Z7031 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3674,(R Z7184 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4796 u78 78) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),(R Z5506 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2658,Z6418,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z345 4),Z3830,(R Z7388 u46 46),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),(R Z4884 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2032,Z5672,Z2032,Z2032⟩,⟨(R u57 Z2921 57),Z6728,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4308,Z7578,(R u68 Z574 68)⟩,⟨Z1410,Z5283,Z1410,Z1410⟩,⟨Z2258,(R Z5778 u106 106),Z2258,Z2258⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6888,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4584 u106 106),(R Z7791 u46 46),(R u79 Z752 79)⟩,⟨(R u79 Z1598 79),Z5388,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u79 Z2442 79),Z6002,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3428,(R Z7064 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3713,(R Z7232 u88 88),(R u68 Z163 68)⟩,⟨Z1023,(R Z4815 u78 78),Z1023,Z1023⟩,⟨(R u117 Z1913 117),(R Z5539 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2721 53),Z6506,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3873,(R Z7424 u88 88),(R u1 Z398 1)⟩,⟨Z1299,Z5196,Z1299,Z1299⟩,⟨(R u120 Z2073 120),(R Z5705 u124 124),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2941 121),Z6751,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z609,Z4362,(R Z7627 u46 46),Z609⟩,⟨Z1470,Z5305,Z1470,Z1470⟩,⟨Z2321,Z5801,Z2321,Z2321⟩,⟨(R u64 Z3218 64),(R Z6934 u88 88),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4663 u124 124),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u65 Z1692 65),(R Z5409 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2473 64),Z6114,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3493,Z7087,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,(R Z7124 u46 46),(R u1 Z13 1)⟩,⟨Z888,(R Z4726 u124 124),Z888,Z888⟩,⟨Z1799,Z5462,Z1799,Z1799⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6246 u88 88),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3754,Z7297,(R u65 Z212 65)⟩,⟨Z1129,(R (R Z4849 u78 78) u106 106),Z1129,Z1129⟩,⟨(R Z1974 u118 118),Z5564,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u53 Z2759 53),Z6594,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4024 u78 78),Z7458,(R (R Z488 u78 78) u106 106)⟩,⟨Z1335,Z5228,Z1335,Z1335⟩,⟨(R Z2162 u46 46),(R Z5735 u124 124),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2999,Z6788,Z2999,Z2999⟩⟩,⟨⟨Z664,Z4414,(R (R Z7683 u46 46) u88 88),Z664⟩,⟨(R u86 Z1531 86),Z5338,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5835 u124 124),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3331,Z7003,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7150,(R u65 Z32 65)⟩,⟨Z952,(R Z4782 u78 78),Z952,Z952⟩,⟨(R u4 Z1833 4),Z5487,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2607 u118 118),(R Z6336 u46 46),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R Z306 u15 15),Z3787,(R Z7349 u46 46),(R Z306 u15 15)⟩,⟨(R Z1180 u88 88),(R Z4868 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2010,Z5586,Z2010,Z2010⟩,⟨(R u117 Z2846 117),(R Z6674 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z543,Z4248,Z7490,Z543⟩,⟨Z1364,Z5261,Z1364,Z1364⟩,⟨Z2236,(R Z5760 u106 106),Z2236,Z2236⟩,⟨(R u121 Z3041 121),(R Z6844 u46 46),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4550,Z7749,(R u79 Z740 79)⟩,⟨(R u96 Z1583 96),Z5372,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2429,(R Z5866 u124 124),Z2429,Z2429⟩,⟨Z3386,Z7044,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3683,Z7191,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R Z4801 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),Z5523,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2665,(R Z6436 u46 46),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z352 4),Z3839,(R Z7399 u88 88),(R u4 Z352 4)⟩,⟨(R u121 Z1265 121),(R Z4889 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2055 u56 56),Z5679,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2928 57),Z6734,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4328,(R Z7593 u46 46),(R u68 Z583 68)⟩,⟨(R u96 Z1421 96),Z5287,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2275,(R (R Z5786 u106 106) u124 124),Z2275,Z2275⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6897 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z756 79),Z4614,Z7805,(R u79 Z756 79)⟩,⟨(R u96 Z1638 96),Z5392,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u79 Z2446 79),Z6018,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3446,(R Z7070 u88 88),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3719,(R Z7244 u46 46),(R u68 Z168 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4819 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1937,(R Z5543 u106 106),Z1937,Z1937⟩,⟨(R u53 Z2725 53),(R Z6520 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3877,(R Z7429 u88 88),(R u65 Z418 65)⟩,⟨Z1310,Z5200,Z1310,Z1310⟩,⟨(R u57 Z2086 57),(R Z5709 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2945 121),Z6764,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4377,(R Z7641 u88 88),(R Z621 u15 15)⟩,⟨Z1476,Z5312,Z1476,Z1476⟩,⟨Z2330,Z5809,Z2330,Z2330⟩,⟨Z3256,Z6941,Z3256,Z3256⟩⟩,⟨⟨(R u96 Z803 96),Z4670,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1706,(R Z5416 u124 124),Z1706,Z1706⟩,⟨Z2482,Z6130,Z2482,Z2482⟩,⟨Z3538,Z7097,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,Z7130,(R u65 Z20 65)⟩,⟨(R u86 Z901 86),(R Z4768 u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1808,(R (R Z5470 u106 106) u124 124),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6278 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3758,(R Z7303 u46 46),(R u65 Z219 65)⟩,⟨Z1137,(R Z4853 u78 78),Z1137,Z1137⟩,⟨Z1982,(R Z5569 u124 124),Z1982,Z1982⟩,⟨(R u53 Z2818 53),Z6611,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z493,(R Z4045 u78 78),(R Z7464 u46 46),Z493⟩,⟨Z1339,Z5233,Z1339,Z1339⟩,⟨Z2196,Z5741,Z2196,Z2196⟩,⟨(R u57 Z3003 57),Z6808,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4502 u124 124),(R Z7701 u46 46),(R Z675 u46 46)⟩,⟨(R u96 Z1539 96),Z5355,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2404,Z5841,Z2404,Z2404⟩,⟨Z3351,Z7009,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3637,Z7158,(R u4 (R u1 Z37 1) 4)⟩,⟨Z961,(R Z4787 u78 78),Z961,Z961⟩,⟨(R u4 Z1838 4),Z5492,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,Z6362,Z2613,Z2613⟩⟩,⟨⟨(R u79 Z322 79),Z3799,(R Z7358 u46 46),(R u79 Z322 79)⟩,⟨(R (R (R Z1206 u22 22) u32 32) u56 56),(R Z4874 u78 78),(R (R (R Z1206 u22 22) u32 32) u56 56),(R (R (R Z1206 u22 22) u32 32) u56 56)⟩,⟨Z2021,Z5661,Z2021,Z2021⟩,⟨(R (R u120 (R Z2906 u118 118) 120) u128 128),Z6679,(R (R u120 (R Z2906 u118 118) 120) u128 128),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4252,Z7536,(R u4 Z554 4)⟩,⟨Z1389,(R Z5268 u106 106),Z1389,Z1389⟩,⟨Z2240,(R Z5767 u106 106),Z2240,Z2240⟩,⟨(R u64 Z3059 64),(R Z6852 u46 46),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4563 u106 106),Z7760,(R u79 Z744 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5376 u106 106),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2433,Z5954,Z2433,Z2433⟩,⟨Z3413,Z7053,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3690,(R Z7198 u46 46),(R u4 Z154 4)⟩,⟨(R u4 Z990 4),(R Z4805 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),Z5530,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2681,(R Z6466 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z367 68),Z3859,(R Z7411 u88 88),(R u68 Z367 68)⟩,⟨(R u121 Z1274 121),(R (R Z4895 u78 78) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 Z2059 120),(R Z5690 u124 124),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2932 121),Z6738,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4340,Z7599,(R u68 Z590 68)⟩,⟨(R u96 Z1432 96),Z5292,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2292 u106 106) u124 124),Z5790,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3158,(R Z6905 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z773,Z4632,Z7824,Z773⟩,⟨(R (R u96 Z1655 96) u128 128),Z5397,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2459,Z6062,Z2459,Z2459⟩,⟨Z3469,Z7074,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3726,(R Z7253 u46 46),(R u68 Z172 68)⟩,⟨(R u117 Z1064 117),(R Z4824 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u46 46),(R Z5549 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2731 53),Z6542,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3881,Z7439,(R u65 Z427 65)⟩,⟨Z1314,(R Z5205 u124 124),Z1314,Z1314⟩,⟨(R u57 Z2095 57),(R Z5716 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2949 57),Z6769,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4388,(R Z7653 u88 88),(R u79 Z640 79)⟩,⟨Z1496,Z5322,Z1496,Z1496⟩,⟨Z2345,Z5816,Z2345,Z2345⟩,⟨(R Z3261 u128 128),Z6964,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u1 Z828 1),Z4686,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1735,Z5426,Z1735,Z1735⟩,⟨Z2489,(R Z6153 u46 46),Z2489,Z2489⟩,⟨Z3545,(R Z7107 u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3586,Z7134,(R u65 Z24 65)⟩,⟨Z917,(R Z4773 u78 78),Z917,Z917⟩,⟨Z1816,Z5474,Z1816,Z1816⟩,⟨Z2560,Z6306,Z2560,Z2560⟩⟩,⟨⟨(R Z249 u22 22),Z3775,Z7322,(R Z249 u22 22)⟩,⟨Z1153,(R (R Z4859 u78 78) u106 106),Z1153,Z1153⟩,⟨Z1995,(R Z5574 u124 124),Z1995,Z1995⟩,⟨(R u53 Z2822 53),Z6634,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z518 u15 15),Z4190,Z7471,(R Z518 u15 15)⟩,⟨Z1344,Z5250,Z1344,Z1344⟩,⟨Z2212,Z5746,Z2212,Z2212⟩,⟨(R u57 Z3013 57),(R Z6821 u88 88),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4510,Z7715,(R u79 Z732 79)⟩,⟨Z1564,Z5361,Z1564,Z1564⟩,⟨Z2412,Z5846,Z2412,Z2412⟩,⟨Z3357,(R Z7023 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,Z7164,(R u68 (R u65 Z63 65) 68)⟩,⟨Z968,(R Z4791 u78 78),Z968,Z968⟩,⟨(R u68 Z1854 68),Z5498,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2635,Z6394,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z335 4),Z3806,Z7377,(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),(R (R Z4880 u78 78) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2027,(R Z5667 u106 106),Z2027,Z2027⟩,⟨(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128),Z6716,(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4290,(R Z7568 u88 88),(R u4 Z561 4)⟩,⟨Z1393,(R Z5275 u106 106),Z1393,Z1393⟩,⟨Z2245,(R Z5772 u106 106),Z2245,Z2245⟩,⟨(R u64 Z3070 64),Z6871,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4578 u106 106) u124 124),Z7782,(R u79 Z748 79)⟩,⟨(R u79 Z1591 79),(R Z5381 u106 106),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2438,Z5970,Z2438,Z2438⟩,⟨Z3422,Z7058,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3707,(R Z7223 u46 46),(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),(R (R Z4810 u78 78) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1905 117),Z5534,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2699 120),(R (R Z6480 u46 46) u88 88),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z384 u88 88),Z3863,Z7418,(R Z384 u88 88)⟩,⟨(R u121 Z1280 121),(R (R Z4902 u78 78) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2066 120),Z5697,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2937 121),(R Z6744 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z605,Z4350,Z7603,Z605⟩,⟨Z1450,(R Z5300 u124 124),Z1450,Z1450⟩,⟨(R Z2316 u46 46),Z5796,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z6920 u88 88),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4646,(R Z7837 u46 46),(R (R Z782 u15 15) u32 32)⟩,⟨Z1659,Z5402,Z1659,Z1659⟩,⟨Z2463,(R Z6086 u46 46),Z2463,Z2463⟩,⟨Z3473,Z7079,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3733,(R Z7279 u46 46),(R u1 Z176 1)⟩,⟨(R u86 Z1108 86),(R Z4840 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1954,Z5553,Z1954,Z1954⟩,⟨(R u117 Z2742 117),(R Z6556 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z436,Z3885,Z7445,Z436⟩,⟨Z1325,Z5215,Z1325,Z1325⟩,⟨(R u121 Z2126 121),(R Z5722 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),Z6776,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4394,(R Z7664 u88 88),(R Z650 u78 78)⟩,⟨Z1500,Z5328,Z1500,Z1500⟩,⟨Z2377,Z5821,Z2377,Z2377⟩,⟨(R u64 Z3270 64),(R Z6976 u88 88),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4702,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u106 106),Z5445,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2498,(R Z6186 u88 88),Z2498,Z2498⟩,⟨Z3551,(R Z7111 u88 88),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,Z7119,(R u1 Z5 1)⟩,⟨Z879,(R Z4723 u124 124),Z879,Z879⟩,⟨Z1782,(R Z5454 u106 106),Z1782,Z1782⟩,⟨(R Z2505 u128 128),(R Z6218 u46 46),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3741,Z7294,(R u65 Z206 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z4846 u78 78) u124 124),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z1968,Z5559,Z1968,Z1968⟩,⟨(R u117 Z2751 117),(R Z6585 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z459,(R Z3993 u78 78),Z7453,Z459⟩,⟨Z1330,Z5224,Z1330,Z1330⟩,⟨(R Z2159 u46 46),(R Z5729 u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2979 121),Z6783,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z658,Z4404,(R (R Z7678 u46 46) u88 88),Z658⟩,⟨(R u96 Z1527 96),Z5334,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5829 u124 124),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3319,Z6992,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,Z7142,(R u65 Z29 65)⟩,⟨Z941,(R Z4778 u78 78),Z941,Z941⟩,⟨(R u4 Z1827 4),Z5481,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2585,Z6330,Z2585,Z2585⟩⟩,⟨⟨Z281,Z3783,(R (R Z7339 u46 46) u88 88),Z281⟩,⟨(R Z1177 u88 88),(R (R (R Z4865 u78 78) u106 106) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2004,Z5580,Z2004,Z2004⟩,⟨(R u117 Z2843 117),(R Z6658 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z531 79),Z4224,Z7480,(R u79 Z531 79)⟩,⟨Z1355,(R Z5258 u106 106),Z1355,Z1355⟩,⟨Z2221,(R Z5754 u106 106),Z2221,Z2221⟩,⟨(R u121 Z3038 121),Z6839,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4544 u124 124),(R Z7728 u46 46),(R u79 Z737 79)⟩,⟨(R u96 Z1580 96),Z5366,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2424 u15 15),(R Z5860 u124 124),(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3376,(R Z7032 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,Z7188,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R Z4797 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),(R Z5507 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2660,Z6422,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z346 4),Z3833,Z7389,(R u4 Z346 4)⟩,⟨(R u57 Z1250 57),(R (R Z4886 u78 78) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2034,Z5673,Z2034,Z2034⟩,⟨(R u57 Z2922 57),Z6731,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4310,Z7580,(R u68 Z577 68)⟩,⟨(R Z1415 u32 32),Z5284,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2264,(R (R Z5780 u106 106) u124 124),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6889 u88 88),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4586 u106 106),Z7797,(R u79 Z753 79)⟩,⟨(R u79 Z1599 79),Z5389,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u79 Z2443 79),Z6006,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3430,Z7065,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3715,(R (R Z7234 u46 46) u88 88),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R (R Z4816 u78 78) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),Z5540,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2722 53),(R Z6517 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3874,(R Z7426 u88 88),(R u1 Z401 1)⟩,⟨Z1300,Z5197,Z1300,Z1300⟩,⟨(R u120 Z2076 120),(R Z5706 u124 124),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2942 121),(R Z6752 u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z618,Z4364,(R Z7628 u46 46),Z618⟩,⟨Z1471,Z5306,Z1471,Z1471⟩,⟨Z2322,(R Z5804 u124 124),Z2322,Z2322⟩,⟨(R u64 Z3219 64),Z6938,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4664 u124 124),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u65 Z1694 65),Z5410,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2474 64),(R Z6122 u88 88),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3495,(R Z7091 u46 46),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,Z7125,(R u1 Z14 1)⟩,⟨(R Z890 u22 22),(R Z4728 u124 124),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1802,Z5463,Z1802,Z1802⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6254,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3755,Z7298,(R u65 Z213 65)⟩,⟨Z1130,(R Z4850 u78 78),Z1130,Z1130⟩,⟨(R Z1975 u118 118),Z5565,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u53 Z2761 53),Z6602,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4040 u78 78) u124 124),Z7461,(R Z490 u106 106)⟩,⟨Z1336,Z5229,Z1336,Z1336⟩,⟨Z2189,Z5736,Z2189,Z2189⟩,⟨(R u57 Z3000 57),(R Z6789 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z666,Z4416,Z7688,Z666⟩,⟨Z1533,Z5339,Z1533,Z1533⟩,⟨Z2401,(R Z5836 u124 124),Z2401,Z2401⟩,⟨Z3337,Z7004,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,Z7152,(R u65 Z33 65)⟩,⟨Z954,(R Z4783 u78 78),Z954,Z954⟩,⟨(R u4 Z1834 4),Z5488,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2608 u118 118),Z6337,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u79 Z315 79),Z3789,Z7353,(R u79 Z315 79)⟩,⟨Z1181,(R Z4869 u78 78),Z1181,Z1181⟩,⟨Z2011,Z5654,Z2011,Z2011⟩,⟨(R u117 Z2847 117),(R Z6676 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z546,Z4249,(R (R Z7508 u46 46) u88 88),Z546⟩,⟨Z1367,(R Z5265 u124 124),Z1367,Z1367⟩,⟨Z2237,(R Z5761 u106 106),Z2237,Z2237⟩,⟨(R Z3050 u124 124),Z6845,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u79 Z741 79),Z4552,Z7751,(R u79 Z741 79)⟩,⟨(R u96 Z1584 96),(R Z5373 u106 106),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2430,(R Z5867 u124 124),Z2430,Z2430⟩,⟨Z3388,Z7048,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3684,Z7193,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R Z4802 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),Z5525,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2666,Z6442,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z353 4),Z3840,Z7400,(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),(R (R Z4891 u78 78) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2056 u56 56),Z5685,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2929 57),Z6735,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4330 u106 106),Z7594,(R u68 Z586 68)⟩,⟨(R u96 Z1425 96),(R Z5289 u124 124),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5787 u106 106) u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6898,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z757 79),Z4616,(R Z7812 u46 46),(R u79 Z757 79)⟩,⟨(R u96 Z1644 96),(R Z5394 u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u79 Z2447 79),Z6042,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3451,Z7071,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3721,Z7248,(R u68 Z169 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4820 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1945 u46 46),(R Z5544 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2726 53),Z6526,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3878,(R (R Z7430 u46 46) u88 88),(R u65 Z421 65)⟩,⟨Z1311,Z5201,Z1311,Z1311⟩,⟨(R u57 Z2089 57),(R Z5710 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2946,Z6766,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z637 79),Z4379,(R Z7643 u88 88),(R u79 Z637 79)⟩,⟨Z1481,Z5316,Z1481,Z1481⟩,⟨Z2334,Z5810,Z2334,Z2334⟩,⟨(R Z3258 u128 128),(R Z6942 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z811,Z4672,Z811,Z811⟩,⟨Z1712,Z5417,Z1712,Z1712⟩,⟨Z2484,Z6138,Z2484,Z2484⟩,⟨Z3539,Z7098,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,Z7131,(R u65 Z21 65)⟩,⟨(R u86 Z903 86),(R Z4769 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1813,(R Z5471 u106 106),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6280 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z225,Z3759,Z7304,Z225⟩,⟨Z1140,(R (R Z4856 u78 78) u124 124),Z1140,Z1140⟩,⟨Z1984,Z5570,Z1984,Z1984⟩,⟨(R u53 Z2819 53),(R Z6614 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4046 u78 78),Z7465,(R Z514 u15 15)⟩,⟨Z1340,Z5234,Z1340,Z1340⟩,⟨Z2198,Z5742,Z2198,Z2198⟩,⟨(R u57 Z3010 57),Z6809,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4504 u124 124),Z7702,(R Z676 u46 46)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5356,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2406,Z5842,Z2406,Z2406⟩,⟨Z3352,Z7010,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,(R Z7159 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z964,(R Z4788 u78 78),Z964,Z964⟩,⟨(R u68 Z1848 68),Z5493,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2618,Z6370,Z2618,Z2618⟩⟩,⟨⟨(R u79 Z327 79),Z3801,Z7359,(R u79 Z327 79)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4875 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2024,Z5662,Z2024,Z2024⟩,⟨(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),(R Z6690 u46 46),(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4254,(R Z7542 u46 46),(R u4 Z555 4)⟩,⟨Z1390,(R Z5269 u106 106),Z1390,Z1390⟩,⟨Z2241,(R Z5768 u106 106),Z2241,Z2241⟩,⟨Z3060,Z6860,Z3060,Z3060⟩⟩,⟨⟨(R u79 Z745 79),(R Z4564 u106 106),(R Z7763 u46 46),(R u79 Z745 79)⟩,⟨(R u96 Z1588 96),(R Z5377 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u79 Z2434 79),Z5958,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3415,Z7055,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3691,Z7199,(R u4 Z155 4)⟩,⟨(R u68 Z999 68),(R Z4806 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),Z5531,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2691 u56 56),(R Z6470 u88 88),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u68 Z371 68),Z3860,Z7412,(R u68 Z371 68)⟩,⟨(R u121 Z1276 121),(R Z4896 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2060,Z5691,Z2060,Z2060⟩,⟨(R u121 Z2933 121),Z6739,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4342,Z7600,(R u68 Z592 68)⟩,⟨(R Z1444 u124 124),(R Z5295 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2293 u124 124),(R Z5793 u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3183 u46 46),Z6910,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4638 u124 124),(R Z7827 u46 46),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z5398,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨(R u64 Z2460 64),Z6068,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3470,Z7076,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3727,Z7254,(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),(R Z4825 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1949 u46 46),(R Z5550 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2732 53),Z6549,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3882,(R Z7440 u46 46),(R u65 Z428 65)⟩,⟨Z1316,Z5206,Z1316,Z1316⟩,⟨(R u121 Z2121 121),Z5717,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2950 57),Z6770,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4390,(R Z7655 u88 88),(R u79 Z641 79)⟩,⟨Z1497,(R Z5324 u124 124),Z1497,Z1497⟩,⟨Z2346,Z5817,Z2346,Z2346⟩,⟨Z3263,(R Z6967 u46 46),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z840 65),Z4688,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,(R Z5428 u124 124),Z1750,Z1750⟩,⟨Z2491,(R Z6154 u46 46),Z2491,Z2491⟩,⟨Z3547,(R Z7108 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,Z7137,(R u65 Z25 65)⟩,⟨Z922,(R (R Z4774 u78 78) u106 106),Z922,Z922⟩,⟨Z1817,Z5476,Z1817,Z1817⟩,⟨Z2573,Z6310,Z2573,Z2573⟩⟩,⟨⟨Z250,Z3776,Z7323,Z250⟩,⟨Z1155,(R (R Z4860 u78 78) u106 106),Z1155,Z1155⟩,⟨Z1998,Z5575,Z1998,Z1998⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6638 u46 46),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z519 u15 15),Z4194,Z7474,(R Z519 u15 15)⟩,⟨Z1346,Z5251,Z1346,Z1346⟩,⟨Z2213,(R Z5750 u124 124),Z2213,Z2213⟩,⟨(R u57 Z3014 57),(R Z6823 u88 88),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4512,(R Z7719 u46 46),(R u79 Z733 79)⟩,⟨Z1566,Z5362,Z1566,Z1566⟩,⟨Z2413,(R Z5850 u124 124),Z2413,Z2413⟩,⟨Z3359,Z7024,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,(R Z7167 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z969,(R Z4792 u78 78),Z969,Z969⟩,⟨(R u68 Z1857 68),(R Z5500 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2639,(R Z6402 u88 88),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z339 4),Z3808,(R Z7379 u46 46),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),(R Z4881 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2028,(R (R Z5669 u106 106) u124 124),Z2028,Z2028⟩,⟨(R u57 Z2916 57),(R Z6719 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4294,(R (R Z7574 u46 46) u88 88),(R u4 Z563 4)⟩,⟨Z1394,(R Z5276 u106 106),Z1394,Z1394⟩,⟨Z2248,(R Z5773 u106 106),Z2248,Z2248⟩,⟨(R u64 Z3071 64),Z6875,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4579 u106 106) u124 124),Z7784,(R u79 Z749 79)⟩,⟨(R u79 Z1593 79),Z5382,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2439,(R Z5982 u88 88),Z2439,Z2439⟩,⟨Z3424,Z7059,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3708,Z7225,(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),(R Z4811 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1907 117),Z5535,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2704 120),(R Z6482 u88 88),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z387,Z3864,(R Z7419 u46 46),Z387⟩,⟨Z1282,(R Z4903 u78 78),Z1282,Z1282⟩,⟨(R u120 Z2068 120),(R Z5699 u124 124),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2938 121),Z6745,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z606,Z4352,(R Z7619 u46 46),Z606⟩,⟨Z1455,Z5301,Z1455,Z1455⟩,⟨(R Z2318 u46 46),Z5797,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3208 u118 118) u128 128),Z6923,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4648,(R Z7843 u46 46),(R (R Z783 u15 15) u32 32)⟩,⟨(R u1 Z1663 1),(R Z5405 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2464 64),(R Z6088 u46 46),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3475,Z7080,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3735,Z7280,(R u1 Z180 1)⟩,⟨(R u86 Z1110 86),(R Z4841 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1959,Z5554,Z1959,Z1959⟩,⟨(R u117 Z2744 117),Z6562,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z440,Z3886,Z7447,Z440⟩,⟨Z1326,(R Z5219 u124 124),Z1326,Z1326⟩,⟨(R u121 Z2128 121),Z5723,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2954 57),Z6777,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z653,Z4395,(R Z7667 u88 88),Z653⟩,⟨Z1506,Z5329,Z1506,Z1506⟩,⟨Z2382,Z5822,Z2382,Z2382⟩,⟨(R u64 Z3276 64),(R Z6977 u88 88),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4704,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u106 106),Z5447,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2501 u128 128),Z6194,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3560,(R Z7112 u88 88),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3569,Z7122,(R u1 Z9 1)⟩,⟨(R Z885 u22 22),(R Z4724 u124 124),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1787,Z5457,Z1787,Z1787⟩,⟨(R Z2506 u128 128),(R Z6220 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3750,(R Z7295 u88 88),(R u65 Z207 65)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z4847 u78 78),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R Z1971 u118 118),Z5561,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z6586 u46 46),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨Z461,(R Z3995 u78 78),Z7455,Z461⟩,⟨Z1331,(R Z5225 u106 106),Z1331,Z1331⟩,⟨Z2160,Z5730,Z2160,Z2160⟩,⟨(R u121 Z2981 121),Z6784,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z660,(R Z4410 u124 124),(R Z7679 u88 88),Z660⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5335,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R Z2398 u78 78),Z5830,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3321,(R Z6997 u46 46),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R Z7148 u46 46),(R u65 Z30 65)⟩,⟨Z945,(R Z4779 u78 78),Z945,Z945⟩,⟨(R u4 Z1828 4),(R Z5485 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2601,(R Z6333 u46 46),Z2601,Z2601⟩⟩,⟨⟨(R Z302 u15 15),Z3784,(R Z7340 u88 88),(R Z302 u15 15)⟩,⟨(R Z1178 u88 88),(R (R Z4866 u78 78) u106 106),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2007,(R Z5584 u124 124),Z2007,Z2007⟩,⟨(R u117 Z2844 117),Z6666,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4242 u124 124),(R Z7483 u46 46),(R u79 Z532 79)⟩,⟨Z1358,Z5259,Z1358,Z1358⟩,⟨Z2224,(R (R Z5758 u106 106) u124 124),Z2224,Z2224⟩,⟨(R u121 Z3039 121),Z6840,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4546,(R Z7737 u46 46),(R u79 Z738 79)⟩,⟨(R u96 Z1581 96),(R Z5370 u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2426 u15 15),(R Z5861 u124 124),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3382,Z7038,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3677,Z7189,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),(R Z4798 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),Z5508,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2661,Z6430,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z347 4),Z3835,(R Z7392 u46 46),(R u4 Z347 4)⟩,⟨(R u57 Z1253 57),(R Z4887 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2051 u56 56),(R Z5677 u124 124),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2926 57),Z6732,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4314,Z7586,(R u68 Z580 68)⟩,⟨(R Z1419 u32 32),Z5285,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2267,(R Z5781 u106 106),Z2267,Z2267⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6892,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4588 u106 106),(R Z7799 u46 46),(R u79 Z754 79)⟩,⟨(R u96 Z1633 96),Z5390,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2444,Z6010,Z2444,Z2444⟩,⟨Z3441,Z7066,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3716,(R Z7235 u88 88),(R u68 Z166 68)⟩,⟨(R u53 Z1043 53),(R Z4817 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1917 117),Z5541,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2723 53),(R Z6518 u46 46),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3875,(R Z7427 u88 88),(R u1 Z402 1)⟩,⟨Z1302,(R Z5198 u106 106),Z1302,Z1302⟩,⟨Z2078,Z5707,Z2078,Z2078⟩,⟨(R u121 Z2943 121),Z6755,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z619,Z4366,(R (R Z7639 u46 46) u88 88),Z619⟩,⟨Z1472,(R Z5310 u124 124),Z1472,Z1472⟩,⟨Z2323,Z5806,Z2323,Z2323⟩,⟨(R u64 Z3221 64),Z6939,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u79 Z793 79),Z4666,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u65 Z1698 65),Z5411,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2476 u46 46),Z6125,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3501,(R Z7095 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z7128,(R u1 Z15 1)⟩,⟨(R u86 Z895 86),Z4730,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1803,(R Z5464 u106 106),Z1803,Z1803⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6258,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3756,Z7301,(R u65 Z214 65)⟩,⟨Z1134,(R Z4851 u78 78),Z1134,Z1134⟩,⟨(R Z1976 u118 118),Z5566,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2806,Z6606,Z2806,Z2806⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4042 u78 78),Z7462,(R (R Z491 u78 78) u106 106)⟩,⟨Z1337,Z5230,Z1337,Z1337⟩,⟨Z2194,Z5737,Z2194,Z2194⟩,⟨(R u57 Z3001 57),Z6790,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z669,Z4418,(R Z7693 u46 46),Z669⟩,⟨(R u86 Z1535 86),(R Z5353 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2402,Z5837,Z2402,Z2402⟩,⟨Z3339,(R Z7005 u46 46),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7154 u46 46),(R u65 Z34 65)⟩,⟨Z956,(R Z4784 u78 78),Z956,Z956⟩,⟨(R u4 Z1836 4),Z5489,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2609 u118 118),Z6350,(R Z2609 u118 118),(R Z2609 u118 118)⟩⟩,⟨⟨(R u79 Z316 79),Z3791,Z7356,(R u79 Z316 79)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4870 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2013,Z5655,Z2013,Z2013⟩,⟨(R u117 Z2848 117),Z6677,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4250,(R Z7518 u46 46),(R u4 Z548 4)⟩,⟨Z1375,Z5266,Z1375,Z1375⟩,⟨Z2238,(R (R Z5765 u106 106) u124 124),Z2238,Z2238⟩,⟨(R u64 Z3057 64),Z6848,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4561 u106 106),Z7754,(R u79 Z742 79)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5374 u106 106),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u79 Z2431 79),Z5868,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3390,(R Z7049 u46 46),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3686,Z7194,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4803 u78 78) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1881 53),Z5527,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2668,(R Z6450 u88 88),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z361 68),Z3854,Z7405,(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),(R Z4892 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2057,Z5686,Z2057,Z2057⟩,⟨(R u121 Z2930 121),(R Z6736 u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4336,Z7597,(R u68 Z587 68)⟩,⟨(R u96 Z1426 96),Z5290,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2290 u106 106),(R Z5788 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6902,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z758,Z4618,(R Z7819 u46 46),Z758⟩,⟨(R u96 (R Z1653 u88 88) 96),Z5395,(R u96 (R Z1653 u88 88) 96),(R u96 (R Z1653 u88 88) 96)⟩,⟨Z2448,Z6050,Z2448,Z2448⟩,⟨Z3456,Z7072,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3722,Z7250,(R u68 Z170 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4821 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1946 u46 46),(R Z5546 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2728 53),Z6534,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3879,(R Z7431 u88 88),(R u65 Z422 65)⟩,⟨Z1312,Z5202,Z1312,Z1312⟩,⟨(R u57 Z2091 57),(R (R Z5714 u106 106) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2947 57),(R Z6767 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4380,(R (R Z7648 u46 46) u88 88),(R u79 Z638 79)⟩,⟨Z1487,Z5319,Z1487,Z1487⟩,⟨Z2342,(R Z5814 u124 124),Z2342,Z2342⟩,⟨(R Z3259 u128 128),Z6943,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4682 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z5420,Z1729,Z1729⟩,⟨Z2485,Z6149,Z2485,Z2485⟩,⟨Z3540,(R Z7103 u46 46),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3583,Z7132,(R u65 Z22 65)⟩,⟨(R u86 Z908 86),(R Z4770 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1814,(R Z5472 u106 106),Z1814,Z1814⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6294,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z228,Z3760,Z7305,Z228⟩,⟨Z1146,(R Z4857 u78 78),Z1146,Z1146⟩,⟨Z1985,Z5571,Z1985,Z1985⟩,⟨(R u53 Z2820 53),Z6618,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4047 u78 78),Z7468,(R Z515 u15 15)⟩,⟨Z1341,Z5247,Z1341,Z1341⟩,⟨Z2207,(R Z5744 u124 124),Z2207,Z2207⟩,⟨(R u57 Z3011 57),(R Z6814 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4506,(R Z7708 u46 46),(R Z677 u46 46)⟩,⟨(R u86 Z1544 86),Z5357,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2407,(R Z5844 u124 124),Z2407,Z2407⟩,⟨Z3353,Z7013,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,Z7160,(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,(R (R Z4789 u78 78) u106 106),Z966,Z966⟩,⟨(R u68 Z1851 68),(R Z5496 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2623,(R Z6386 u46 46),Z2623,Z2623⟩⟩,⟨⟨Z330,Z3803,Z7365,Z330⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),(R Z4876 u78 78),(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨Z2025,(R Z5665 u106 106),Z2025,Z2025⟩,⟨(R u120 (R (R Z2908 u88 88) u118 118) 120),(R Z6694 u46 46),(R u120 (R (R Z2908 u88 88) u118 118) 120),(R u120 (R (R Z2908 u88 88) u118 118) 120)⟩⟩,⟨⟨(R u4 Z557 4),Z4258,(R Z7553 u46 46),(R u4 Z557 4)⟩,⟨Z1391,(R Z5270 u106 106),Z1391,Z1391⟩,⟨Z2242,(R Z5769 u106 106),Z2242,Z2242⟩,⟨Z3062,Z6866,Z3062,Z3062⟩⟩,⟨⟨(R u79 Z746 79),(R Z4566 u106 106),Z7777,(R u79 Z746 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z5379 u106 106) u124 124),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u79 Z2436 79),Z5962,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3417,(R Z7056 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3692,Z7216,(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),(R Z4807 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1900 117),(R Z5532 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2693 120),(R Z6474 u88 88),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z373 68),Z3861,Z7413,(R u68 Z373 68)⟩,⟨(R u121 Z1277 121),(R Z4897 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2062 120),Z5692,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2934 121),Z6740,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z595,Z4344,(R Z7601 u46 46),Z595⟩,⟨Z1447,Z5296,Z1447,Z1447⟩,⟨(R (R Z2294 u106 106) u124 124),Z5794,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3203,Z6917,Z3203,Z3203⟩⟩,⟨⟨(R Z780 u15 15),Z4642,(R Z7833 u46 46),(R Z780 u15 15)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),(R Z5400 u124 124),(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨Z2461,Z6070,Z2461,Z2461⟩,⟨Z3471,Z7077,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3729,(R Z7261 u46 46),(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),(R Z4838 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u46 46),Z5551,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2735 53),(R Z6553 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3883,Z7441,(R u65 Z430 65)⟩,⟨Z1317,Z5207,Z1317,Z1317⟩,⟨(R u121 Z2123 121),Z5718,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),Z6774,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z644,Z4392,(R (R Z7656 u46 46) u88 88),Z644⟩,⟨Z1498,Z5325,Z1498,Z1498⟩,⟨Z2347,Z5818,Z2347,Z2347⟩,⟨(R u64 Z3265 64),Z6968,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4690,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u106 106),Z5429,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2493,(R Z6156 u46 46),Z2493,Z2493⟩,⟨Z3548,(R Z7109 u88 88),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,Z7139,(R u65 Z26 65)⟩,⟨Z935,(R Z4775 u78 78),Z935,Z935⟩,⟨Z1818,(R Z5478 u124 124),Z1818,Z1818⟩,⟨Z2576,Z6318,Z2576,Z2576⟩⟩,⟨⟨(R u86 Z264 86),Z3778,(R Z7328 u46 46),(R u86 Z264 86)⟩,⟨Z1172,(R (R Z4861 u78 78) u106 106),Z1172,Z1172⟩,⟨Z2001,Z5576,Z2001,Z2001⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6641,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z523,Z4198,(R Z7475 u46 46),Z523⟩,⟨Z1347,(R Z5255 u124 124),Z1347,Z1347⟩,⟨Z2216,(R Z5751 u124 124),Z2216,Z2216⟩,⟨(R u57 Z3015 57),(R (R Z6825 u46 46) u88 88),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4541 u124 124),Z7720,(R u79 Z734 79)⟩,⟨Z1568,(R Z5363 u106 106),Z1568,Z1568⟩,⟨Z2415,(R Z5851 u124 124),Z2415,Z2415⟩,⟨Z3372,(R Z7027 u46 46),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3651,(R Z7168 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,(R Z4793 u78 78),Z970,Z970⟩,⟨(R u68 Z1859 68),Z5501,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2645,Z6406,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z340 4),Z3809,Z7380,(R u4 Z340 4)⟩,⟨(R u57 Z1244 57),(R Z4882 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2029,(R Z5670 u106 106),Z2029,Z2029⟩,⟨(R u57 Z2917 57),Z6726,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4302 u124 124),(R Z7575 u88 88),(R u4 Z564 4)⟩,⟨Z1397,Z5277,Z1397,Z1397⟩,⟨Z2254,(R (R Z5776 u106 106) u124 124),Z2254,Z2254⟩,⟨Z3072,(R Z6878 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4580 u106 106) u124 124),(R Z7787 u46 46),(R u79 Z750 79)⟩,⟨(R u79 Z1595 79),Z5383,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u79 Z2440 79),Z5994,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3425,Z7062,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3710,(R Z7230 u88 88),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R Z4812 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),Z5536,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2705 120),Z6494,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u1 Z389 1),Z3866,Z7420,(R u1 Z389 1)⟩,⟨Z1288,Z5193,Z1288,Z1288⟩,⟨(R u120 Z2070 120),Z5700,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2939 121),Z6746,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z607,(R Z4358 u124 124),Z7620,Z607⟩,⟨Z1458,Z5302,Z1458,Z1458⟩,⟨(R Z2319 u46 46),(R Z5799 u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3209 u118 118),(R Z6928 u46 46),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4661 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u1 Z1668 1),Z5406,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u64 Z2471 64),Z6106,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3489,(R Z7083 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3737,(R Z7283 u46 46),(R u1 Z181 1)⟩,⟨(R u86 Z1119 86),(R Z4842 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1961,(R Z5556 u124 124),Z1961,Z1961⟩,⟨(R u117 Z2745 117),Z6570,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z446,Z3890,Z7448,Z446⟩,⟨Z1327,Z5220,Z1327,Z1327⟩,⟨Z2138,Z5724,Z2138,Z2138⟩,⟨(R u57 Z2955 57),Z6780,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z654,Z4396,(R Z7670 u88 88),Z654⟩,⟨Z1507,Z5331,Z1507,Z1507⟩,⟨Z2388,(R Z5825 u124 124),Z2388,Z2388⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),(R (R Z6978 u46 46) u88 88),(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩,⟨⟨Z859,Z4706,Z859,Z859⟩,⟨Z1765,(R Z5451 u124 124),Z1765,Z1765⟩,⟨Z2502,Z6202,Z2502,Z2502⟩,⟨Z3563,(R Z7113 u88 88),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3570,Z7123,(R u1 Z12 1)⟩,⟨(R Z887 u22 22),(R Z4725 u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1796,(R Z5461 u124 124),Z1796,Z1796⟩,⟨Z2507,Z6222,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z208 65),Z3753,Z7296,(R u65 Z208 65)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R Z4848 u78 78),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R Z1973 u118 118),(R Z5563 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u53 Z2758 53),(R Z6588 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3996 u78 78),(R Z7457 u46 46),(R Z487 u78 78)⟩,⟨Z1332,Z5227,Z1332,Z1332⟩,⟨(R Z2161 u46 46),Z5731,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6787,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z663,(R Z4412 u124 124),(R (R Z7682 u46 46) u88 88),Z663⟩,⟨(R u96 Z1530 96),(R Z5337 u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z5831,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3323,Z6998,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3606,Z7149,(R u65 Z31 65)⟩,⟨Z948,(R (R Z4781 u78 78) u124 124),Z948,Z948⟩,⟨(R u4 Z1831 4),Z5486,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2602,(R Z6334 u46 46),Z2602,Z2602⟩⟩,⟨⟨(R Z303 u15 15),Z3786,Z7347,(R Z303 u15 15)⟩,⟨(R Z1179 u88 88),(R (R Z4867 u78 78) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2008,(R Z5585 u124 124),Z2008,Z2008⟩,⟨(R u117 Z2845 117),(R Z6673 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z538 79),Z4246,(R Z7484 u46 46),(R u79 Z538 79)⟩,⟨Z1363,Z5260,Z1363,Z1363⟩,⟨Z2225,(R Z5759 u106 106),Z2225,Z2225⟩,⟨(R u121 Z3040 121),Z6843,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z739 79),Z4548,Z7746,(R u79 Z739 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5371,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2428,Z5862,Z2428,Z2428⟩,⟨Z3385,Z7042,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3682,(R Z7190 u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R Z4799 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,Z5521,Z1871,Z1871⟩,⟨Z2662,(R Z6434 u46 46),Z2662,Z2662⟩⟩,⟨⟨(R u4 Z351 4),Z3837,(R Z7393 u46 46),(R u4 Z351 4)⟩,⟨Z1256,(R Z4888 u78 78),Z1256,Z1256⟩,⟨(R Z2054 u56 56),Z5678,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2927 57),Z6733,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4316,Z7588,(R u68 Z581 68)⟩,⟨(R Z1420 u32 32),Z5286,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2273,(R Z5782 u106 106),Z2273,Z2273⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6896,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z755 79),Z4604,Z7800,(R u79 Z755 79)⟩,⟨(R u96 Z1635 96),Z5391,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u79 Z2445 79),(R Z6014 u46 46),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3443,Z7069,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3718,Z7238,(R u68 Z167 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4818 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1924,(R Z5542 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2724 53),(R Z6519 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3876,(R Z7428 u88 88),(R u65 Z415 65)⟩,⟨Z1305,Z5199,Z1305,Z1305⟩,⟨Z2083,(R Z5708 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2944 121),(R Z6760 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4368,(R Z7640 u88 88),(R Z620 u15 15)⟩,⟨Z1473,(R Z5311 u124 124),Z1473,Z1473⟩,⟨Z2325,(R Z5808 u124 124),Z2325,Z2325⟩,⟨Z3237,Z6940,Z3237,Z3237⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4668,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u65 Z1700 65),(R Z5415 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2481,Z6129,Z2481,Z2481⟩,⟨Z3503,Z7096,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,Z7129,(R u1 Z18 1)⟩,⟨(R u86 Z897 86),Z4732,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1805,(R Z5466 u106 106),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6262,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3757,Z7302,(R u65 Z218 65)⟩,⟨Z1135,(R Z4852 u78 78),Z1135,Z1135⟩,⟨Z1977,Z5567,Z1977,Z1977⟩,⟨(R u53 Z2817 53),Z6610,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4044 u78 78),Z7463,(R (R Z492 u78 78) u106 106)⟩,⟨Z1338,(R Z5232 u124 124),Z1338,Z1338⟩,⟨Z2195,(R Z5740 u124 124),Z2195,Z2195⟩,⟨(R u57 Z3002 57),Z6791,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z674 u46 46),Z4420,Z7700,(R Z674 u46 46)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5354,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2403,(R Z5840 u124 124),Z2403,Z2403⟩,⟨Z3341,Z7006,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3635,Z7155,(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,(R Z4785 u78 78),Z958,Z958⟩,⟨(R u4 Z1837 4),(R Z5491 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2611 u118 118),Z6358,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u79 Z321 79),Z3792,Z7357,(R u79 Z321 79)⟩,⟨(R (R (R Z1204 u22 22) u32 32) u56 56),(R (R Z4873 u78 78) u124 124),(R (R (R Z1204 u22 22) u32 32) u56 56),(R (R (R Z1204 u22 22) u32 32) u56 56)⟩,⟨Z2014,(R Z5660 u124 124),Z2014,Z2014⟩,⟨(R u120 Z2891 120),Z6678,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z551 4),Z4251,(R Z7535 u46 46),(R u4 Z551 4)⟩,⟨Z1388,Z5267,Z1388,Z1388⟩,⟨Z2239,(R Z5766 u106 106),Z2239,Z2239⟩,⟨(R u64 Z3058 64),Z6850,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4562 u106 106),(R Z7759 u46 46),(R u79 Z743 79)⟩,⟨(R u96 Z1586 96),(R Z5375 u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2432,(R Z5872 u124 124),Z2432,Z2432⟩,⟨Z3412,Z7050,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3689,Z7197,(R u4 Z152 4)⟩,⟨(R u4 Z989 4),(R Z4804 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),(R Z5529 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2670,(R Z6462 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z365 68),Z3858,(R Z7407 u46 46),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),(R Z4893 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2058,Z5687,Z2058,Z2058⟩,⟨(R u121 Z2931 121),Z6737,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4338,Z7598,(R u68 Z589 68)⟩,⟨(R u96 Z1431 96),Z5291,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5789,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6904,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z771,Z4620,(R Z7823 u46 46),Z771⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5396,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2454,(R Z6054 u88 88),Z2454,Z2454⟩,⟨Z3458,Z7073,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3725,Z7252,(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),(R (R Z4823 u78 78) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1947,(R (R Z5548 u106 106) u124 124),Z1947,Z1947⟩,⟨(R u53 Z2729 53),Z6538,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3880,Z7438,(R u65 Z424 65)⟩,⟨Z1313,Z5203,Z1313,Z1313⟩,⟨(R u57 Z2093 57),(R Z5715 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2948 57),Z6768,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4382 u106 106),(R Z7649 u88 88),(R u79 Z639 79)⟩,⟨Z1495,Z5320,Z1495,Z1495⟩,⟨Z2344,(R Z5815 u124 124),Z2344,Z2344⟩,⟨(R Z3260 u128 128),Z6961,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4684 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1734,Z5424,Z1734,Z1734⟩,⟨Z2487,Z6150,Z2487,Z2487⟩,⟨Z3543,Z7104,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R Z7133 u46 46),(R u65 Z23 65)⟩,⟨Z914,(R Z4772 u78 78),Z914,Z914⟩,⟨Z1815,Z5473,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6302 u88 88),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z243,Z3763,(R Z7320 u88 88),Z243⟩,⟨Z1151,(R Z4858 u78 78),Z1151,Z1151⟩,⟨Z1986,Z5572,Z1986,Z1986⟩,⟨(R u53 Z2821 53),Z6622,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z517,(R Z4048 u78 78),(R Z7470 u46 46),Z517⟩,⟨Z1342,(R Z5248 u106 106),Z1342,Z1342⟩,⟨Z2210,Z5745,Z2210,Z2210⟩,⟨(R u57 Z3012 57),(R Z6819 u88 88),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4508,(R Z7714 u46 46),(R Z678 u46 46)⟩,⟨Z1553,(R Z5360 u124 124),Z1553,Z1553⟩,⟨Z2409,Z5845,Z2409,Z2409⟩,⟨Z3355,(R Z7018 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3644,(R Z7163 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z967,(R Z4790 u78 78),Z967,Z967⟩,⟨(R u68 Z1853 68),Z5497,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2634,(R Z6388 u46 46),Z2634,Z2634⟩⟩,⟨⟨Z334,Z3805,(R Z7366 u46 46),Z334⟩,⟨Z1235,(R Z4877 u78 78),Z1235,Z1235⟩,⟨Z2026,(R Z5666 u106 106),Z2026,Z2026⟩,⟨(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128),Z6713,(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4274 u106 106),(R Z7567 u88 88),(R u4 Z560 4)⟩,⟨Z1392,(R (R Z5274 u106 106) u124 124),Z1392,Z1392⟩,⟨Z2243,(R (R Z5771 u106 106) u124 124),Z2243,Z2243⟩,⟨(R u64 Z3069 64),Z6869,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4570 u106 106),Z7779,(R u79 Z747 79)⟩,⟨Z1590,(R Z5380 u106 106),Z1590,Z1590⟩,⟨(R u79 Z2437 79),Z5966,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3418,Z7057,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3696,Z7217,(R u4 Z157 4)⟩,⟨(R u68 Z1006 68),(R Z4808 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),Z5533,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2698 120),(R (R Z6478 u46 46) u88 88),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z378 68),Z3862,Z7415,(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R (R Z4901 u78 78) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2064 120),(R Z5695 u124 124),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2936 121),Z6743,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z599,Z4346,Z7602,Z599⟩,⟨Z1448,Z5297,Z1448,Z1448⟩,⟨Z2295,Z5795,Z2295,Z2295⟩,⟨(R (R Z3205 u118 118) u128 128),Z6919,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4644,Z7834,(R (R Z781 u15 15) u32 32)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z5401,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u64 Z2462 64),Z6078,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3472,(R Z7078 u46 46),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z175,Z3732,(R Z7274 u46 46),Z175⟩,⟨(R u117 Z1069 117),(R (R Z4839 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1952,Z5552,Z1952,Z1952⟩,⟨(R u53 Z2736 53),(R Z6554 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3884,Z7444,(R u65 Z431 65)⟩,⟨Z1322,Z5214,Z1322,Z1322⟩,⟨(R u121 Z2125 121),Z5719,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),(R Z6775 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z645,Z4393,(R Z7657 u88 88),Z645⟩,⟨Z1499,Z5326,Z1499,Z1499⟩,⟨Z2376,(R Z5820 u124 124),Z2376,Z2376⟩,⟨(R u64 Z3267 64),(R Z6972 u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4698 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u106 106),Z5430,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2495,Z6182,Z2495,Z2495⟩,⟨Z3550,(R Z7110 u88 88),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,Z7140,(R u65 Z27 65)⟩,⟨Z938,(R Z4776 u78 78),Z938,Z938⟩,⟨(R u4 Z1822 4),Z5479,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2581,Z6321,Z2581,Z2581⟩⟩,⟨⟨(R u86 Z270 86),Z3780,(R Z7334 u88 88),(R u86 Z270 86)⟩,⟨Z1174,(R (R Z4862 u78 78) u106 106),Z1174,Z1174⟩,⟨Z2002,(R Z5578 u124 124),Z2002,Z2002⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6642,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u79 Z525 79),Z4200,Z7476,(R u79 Z525 79)⟩,⟨Z1349,Z5256,Z1349,Z1349⟩,⟨Z2219,Z5752,Z2219,Z2219⟩,⟨(R u121 Z3036 121),(R Z6826 u88 88),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4542 u124 124),(R Z7723 u46 46),(R u79 Z735 79)⟩,⟨Z1571,Z5364,Z1571,Z1571⟩,⟨Z2418,Z5852,Z2418,Z2418⟩,⟨Z3373,Z7028,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3671,Z7178,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R Z4794 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),Z5502,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2649,Z6410,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z341 4),Z3823,Z7383,(R u4 Z341 4)⟩,⟨(R u57 Z1245 57),(R Z4883 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2030,(R Z5671 u106 106),Z2030,Z2030⟩,⟨(R u57 Z2920 57),(R Z6727 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4306,(R Z7576 u88 88),(R u4 Z566 4)⟩,⟨Z1398,(R Z5282 u124 124),Z1398,Z1398⟩,⟨Z2256,(R Z5777 u106 106),Z2256,Z2256⟩,⟨Z3076,Z6886,Z3076,Z3076⟩⟩,⟨⟨(R u79 Z751 79),(R Z4582 u106 106),Z7788,(R u79 Z751 79)⟩,⟨(R u79 Z1596 79),(R Z5387 u124 124),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2441,Z5998,Z2441,Z2441⟩,⟨Z3427,Z7063,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3712,(R Z7231 u88 88),(R u68 Z162 68)⟩,⟨(R Z1018 u88 88),(R Z4814 u78 78),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u117 Z1911 117),Z5537,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2716 u124 124),Z6502,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z392 1),Z3868,(R Z7423 u88 88),(R u1 Z392 1)⟩,⟨Z1294,Z5194,Z1294,Z1294⟩,⟨(R u120 Z2072 120),Z5701,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2940 121),Z6749,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z608,(R Z4360 u124 124),(R Z7623 u46 46),Z608⟩,⟨Z1469,(R Z5304 u124 124),Z1469,Z1469⟩,⟨(R Z2320 u46 46),Z5800,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3211,Z6929,Z3211,Z3211⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4662 u124 124),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u65 Z1689 65),Z5407,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z6110,Z2472,Z2472⟩,⟨Z3491,Z7084,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3738,(R Z7287 u46 46),(R u1 Z186 1)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R Z4843 u78 78),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z1963,Z5557,Z1963,Z1963⟩,⟨(R u117 Z2747 117),Z6581,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z450,(R Z3987 u78 78),(R Z7449 u46 46),Z450⟩,⟨Z1328,Z5221,Z1328,Z1328⟩,⟨Z2151,Z5725,Z2151,Z2151⟩,⟨(R u57 Z2956 57),(R Z6781 u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z655,Z4398,(R (R Z7674 u46 46) u88 88),Z655⟩,⟨Z1510,Z5332,Z1510,Z1510⟩,⟨(R Z2395 u106 106),Z5826,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),(R Z6979 u88 88),(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨Z864,(R Z4721 u124 124),Z864,Z864⟩,⟨Z1773,Z5452,Z1773,Z1773⟩,⟨(R Z2503 u128 128),Z6206,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3564,(R (R Z7114 u46 46) u88 88),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33934 ok33934)
