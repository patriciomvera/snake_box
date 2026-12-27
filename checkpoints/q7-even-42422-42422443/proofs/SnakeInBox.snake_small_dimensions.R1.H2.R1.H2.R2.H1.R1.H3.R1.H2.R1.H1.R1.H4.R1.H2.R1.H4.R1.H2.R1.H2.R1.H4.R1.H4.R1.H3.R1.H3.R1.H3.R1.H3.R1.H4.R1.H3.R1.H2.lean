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
private def s25290 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 90117) (lf 90117)) (node (lf 15369412773) (lf 981883680853491740) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 8486511192379956658252) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 6936696424625011425292) (lf 2056431) (lf 2056431))) (node (node (lf 1646761) (lf 138546786828293) (lf 1646761) (lf 1646761)) (node (lf 855780147877691534) (lf 1144052852273938460) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206729) (lf 9298185957018279116896) (lf 15101206729) (lf 15101206729)) (node (lf 7852564533) (lf 990893083023835156) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 1135007170581987382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 7600896326860307644468) (lf 1515577) (lf 1515577)) (node (lf 12765696388194831515674) (lf 137998776008726) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3514795) (lf 999889283538354212) (lf 3514795) (lf 3514795))) (node (node (lf 33537319477261) (lf 1026938371710943318) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819292335) (lf 9298140897932261146678) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179345) (lf 138001997414448) (lf 123710025179345) (lf 123710025179345)) (lf 3178809))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 918836583665713180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124496039062568972) (lf 9371909873022863589454) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735119) (lf 6124994650483552600078) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155085) (lf 1008901983103090734) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 7600896323561772761134) (lf 12148170915) (lf 12148170915)) (node (lf 12544182333624451366932) (lf 1022420478901846028) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023655) (lf 990879889018322966) (lf 2023655) (lf 2023655))) (node (node (lf 14429659287) (lf 1026922978548154426) (lf 14429659287) (lf 14429659287)) (node (lf 1515673) (lf 9298122882434240004148) (lf 1515673) (lf 1515673)) (node (lf 138553499295962) (lf 138003474497562) (lf 138553499295962) (lf 138553499295962)) (node (lf 3178773) (lf 999920074696146982) (lf 3178773) (lf 3178773))) (node (node (lf 10403111055) (lf 1026943867054456837) (lf 10403111055) (lf 10403111055)) (node (lf 14161600707) (lf 9298077849736501100602) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 1022424880169648188) (lf 1892579) (lf 1892579)) (lf 3260743))) (node (node (node (lf 1613957) (lf 95666571689989) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 963883575726948380) (lf 15637749925) (lf 15637749925)) (node (lf 43435743043599) (lf 1135026961187029076) (lf 43435743043599) (lf 43435743043599)) (node (lf 1900752) (lf 936826793187737614) (lf 1900752) (lf 1900752))) (node (node (lf 1187857) (lf 837768495797583924) (lf 1187857) (lf 1187857)) (node (lf 93091568007182266614972436) (lf 8043708253324154880046) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038939215151126) (lf 124804099604494) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135256306548920) (lf 990883187821690906) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10268893333) (lf 1035940071326973957) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 7896044233139708969014) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913288357932668993614) (lf 1022408385884373028) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3440925) (lf 8191327249606954909756) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 1144039658134208517) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 8265105217603160948794) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 124809335308356) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359063))) (node (node (node (lf 598057) (lf 102263641554972) (lf 598057) (lf 598057)) (node (lf 12684976269) (lf 1035945568885194780) (lf 12684976269) (lf 12684976269)) (node (lf 1712209) (lf 8486511197877514797142) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 990874391325884436) (lf 2056439) (lf 2056439))) (node (node (lf 14027071633) (lf 1135006071070359604) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930775) (lf 9298140893534214635566) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 1022407285298987028) (lf 1777753) (lf 1777753)) (node (lf 139105000128700) (lf 990896382364074016) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10404368996933625331722) (lf 117653516222469) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 69823216705591) (lf 7896134305132256542774) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587343) (lf 1022425978204897318) (lf 17114587343) (lf 17114587343)) (node (lf 3522863) (lf 990910679236673616) (lf 3522863) (lf 3522863))) (node (node (lf 2617548835) (lf 918829986595848220) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 9298194943326812946490) (lf 5973286981) (lf 5973286981)) (node (lf 15638241481) (lf 124809469722718) (lf 15638241481) (lf 15638241481)) (lf 3277151)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 1135006070465789980) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893214411) (lf 9298194953222417596492) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 120955674689548) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 139646432673799) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176664227982) (lf 9371756733043346669614) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 9372081019704308629600) (lf 5839167571) (lf 5839167571)) (node (lf 2007221) (lf 990896381558767636) (lf 2007221) (lf 2007221))) (node (node (lf 83417800140907063963435012) (lf 918836583665713157) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1405154423310975000) (lf 9371783757939645825076) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 121510733439131) (lf 1130512368188047382) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211529) (lf 999890383049981990) (lf 3211529) (lf 3211529))) (node (node (lf 10478020865789331144716) (lf 1135024762902249558) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819308705) (lf 9298167919530025418806) (lf 12819308705) (lf 12819308705)) (node (lf 123709890961569) (lf 16846127152) (lf 123709890961569) (lf 123709890961569)) (lf 3359035))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 981886979388424220) (lf 3825541159) (lf 3825541159)) (node (lf 114912724033677) (lf 8412724217184495861838) (lf 114912724033677) (lf 114912724033677)) (node (lf 2089199) (lf 7010456380421731205134) (lf 2089199) (lf 2089199))) (node (node (lf 13758505101) (lf 1035923580867362862) (lf 13758505101) (lf 13758505101)) (node (lf 12282388627) (lf 8264979110216524578862) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486509076) (lf 1022431474018287628) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17114783927) (lf 7969840199041750106134) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026202252887867526) (lf 1135009369000722437) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576115755) (lf 9371927873127721943092) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826911) (lf 137999447097376) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 972881979022753840) (lf 3293461) (lf 3293461))) (node (node (lf 14966546575) (lf 1035951068523839584) (lf 14966546575) (lf 14966546575)) (node (lf 55531042086981) (lf 8043708259921224646714) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930430971941) (lf 1044959920737026108) (lf 59930430971941) (lf 59930430971941)) (lf 3490125))) (node (node (node (lf 319495) (lf 119855827861509) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 1135020364117164060) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929432590) (lf 1135030259721961556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 974947) (lf 990895281644470286) (lf 974947) (lf 974947))) (node (node (lf 5435957263) (lf 98961684070405) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447573) (lf 963865983540953134) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 1022421578547707918) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024123) (lf 990896381961420826) (lf 1024123) (lf 1024123))) (node (node (lf 10805780629) (lf 1144026464598868044) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860061) (lf 8486340043499488362550) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321435) (lf 1022424878559035428) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 8191246185913173721150) (lf 3178785) (lf 3178785))) (node (node (lf 10625756950164750401552) (lf 1135033558861054054) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 127008023109831) (lf 9371909862027747311674) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394310) (lf 1044959921273897028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178841))) (node (node (node (lf 1253511) (lf 5637373957) (lf 1253511) (lf 1253511)) (node (lf 12617859212) (lf 1035947767908483100) (lf 12617859212) (lf 12617859212)) (node (lf 123709085573325) (lf 9371972927815693402198) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056419) (lf 6051252713483388846100) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 1144013270459334708) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 9371954891426951331886) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691792317210304249880) (lf 1130506870495608852) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 115457101795695841518534718) (lf 7969885240535582031904) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550627467) (lf 125351037140997) (lf 12550627467) (lf 12550627467)) (node (lf 12819325111) (lf 9298086854736732602422) (lf 12819325111) (lf 12819325111)) (node (lf 6510338137) (lf 124809335062566) (lf 6510338137) (lf 6510338137)) (node (lf 3260721) (lf 1044957174105440350) (lf 3260721) (lf 3260721))) (node (node (lf 11476983971) (lf 981880382318559260) (lf 11476983971) (lf 11476983971)) (node (lf 7047159881) (lf 9298086866831360507980) (lf 7047159881) (lf 7047159881)) (node (lf 1908905) (lf 990869992742436876) (lf 1908905) (lf 1908905)) (lf 3424613)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 927841584031383580) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698537163) (lf 1008919572671791182) (lf 14698537163) (lf 14698537163)) (node (lf 1126030763894587562) (lf 8191210129628363997196) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 10403029131) (lf 819750798618968110) (lf 10403029131) (lf 10403029131)) (node (lf 1369121227842846736) (lf 7896026214343152943150) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14698602707) (lf 9372081023002843512934) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 990906277163565076) (lf 2023543) (lf 2023543))) (node (node (lf 98966046916740) (lf 927843786880041018) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416639129) (lf 9298086853637220974644) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029609626) (lf 1022439171270885398) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 7305766428382346068006) (lf 3195149) (lf 3195149))) (node (node (lf 12819112091) (lf 1026940568519524357) (lf 12819112091) (lf 12819112091)) (node (lf 12752224416) (lf 9298194941127789690934) (lf 12752224416) (lf 12752224416)) (node (lf 1013431976714764448) (lf 1022424879901212728) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 1144016568389681180) (lf 7046766629) (lf 7046766629)) (node (lf 936861435992506508) (lf 9371972923417646891086) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911023) (lf 7674566188674247294990) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961593089371192508422) (lf 1144009971319816197) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482805) (lf 9371783754641110941742) (lf 1482805) (lf 1482805)) (node (lf 65427317923927) (lf 1022439170599796748) (lf 65427317923927) (lf 65427317923927)) (node (lf 16577798361) (lf 990906277297782806) (lf 16577798361) (lf 16577798361))) (node (node (lf 3825410071) (lf 1144016568994218042) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 9298185932829023305780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690001999) (lf 1130507970812559392) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277079) (lf 122060555403312) (lf 3277079) (lf 3277079))) (node (node (lf 14966841495) (lf 1135030260460388448) (lf 14966841495) (lf 14966841495)) (node (lf 918844288368394372) (lf 9371873833230728282170) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678058756990325784612) (lf 1130522266477199422) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490127))) (node (node (node (lf 1368199) (lf 139647037456389) (lf 1368199) (lf 1368199)) (node (lf 1532075) (lf 123151745450012) (lf 1532075) (lf 1532075)) (node (lf 114912858267791) (lf 1135033558256894036) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 990896381156114446) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 1008905281503756340) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 1135002771931168814) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 1130512367651176462) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072827) (lf 1044956070164627482) (lf 2072827) (lf 2072827))) (node (node (lf 14563942553) (lf 1026933971449659397) (lf 14563942553) (lf 14563942553)) (node (lf 16980091067) (lf 918834385179476022) (lf 16980091067) (lf 16980091067)) (node (lf 15101321423) (lf 137999849750566) (lf 15101321423) (lf 15101321423)) (node (lf 3195173) (lf 7674737355146901635140) (lf 3195173) (lf 3195173))) (node (node (lf 1319065) (lf 1144040758250029158) (lf 1319065) (lf 1319065)) (node (lf 8486466157489772093574) (lf 9371927876426256826426) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1908841) (lf 1022439174492110918) (lf 1908841) (lf 1908841)) (lf 3342681))) (node (node (node (lf 1253509) (lf 119855827861532) (lf 1253509) (lf 1253509)) (node (lf 34637904994343) (lf 1035951066443415580) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206735) (lf 8412724223781565628506) (lf 15101206735) (lf 15101206735)) (node (lf 1859763) (lf 990879888884105236) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 963870384875814966) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 9371981913024715604014) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384921) (lf 120956211978260) (lf 14564384921) (lf 14564384921)) (node (lf 1148555359906676926) (lf 990906277968871456) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 18143888236565) (lf 138547525812308) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819292335) (lf 1144014369366638646) (lf 12819292335) (lf 12819292335)) (node (lf 6510338081) (lf 1044959919260631078) (lf 6510338081) (lf 6510338081)) (lf 3424565)) (node (node (lf 55528894275619) (lf 1135002771930857500) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638012103) (lf 1135019264605585484) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 7010429357724455305228) (lf 892971) (lf 892971)) (lf 3359079)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 1026920777309929500) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679437) (lf 8043744299713359953998) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 999920072951316492) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 927837189810274350) (lf 11476787339) (lf 11476787339)) (node (lf 3959857203) (lf 8486322024702932336686) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1022399588180606988) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 1044956069761974292) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546404981246148614) (lf 981886982408585274) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622761) (lf 1135006070466052148) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218715) (lf 1022420479841370138) (lf 139103322218715) (lf 139103322218715)) (node (lf 3211535) (lf 8191210143922015158310) (lf 3211535) (lf 3211535))) (node (node (lf 14966595735) (lf 1135026961187028997) (lf 14966595735) (lf 14966595735)) (node (lf 5570601027) (lf 918836584202731578) (lf 5570601027) (lf 5570601027)) (node (lf 1859683) (lf 138003474743352) (lf 1859683) (lf 1859683)) (lf 3547567))) (node (node (node (lf 565253) (lf 3539327) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 1026932871938015260) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784583) (lf 981902372551442516) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040927441) (lf 7305658328797149446158) (lf 16040927441) (lf 16040927441))) (node (node (lf 11745222795) (lf 819754091852234757) (lf 11745222795) (lf 11745222795)) (node (lf 33538661720085) (lf 9298077843139431333934) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641470487) (lf 1022405085873045518) (lf 52232641470487) (lf 52232641470487)) (node (lf 16443449529) (lf 747682203760377882) (lf 16443449529) (lf 16443449529))) (node (node (lf 5972893717) (lf 1008918473160097797) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029098) (lf 9372080995515052818484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 124809335013408) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 990910677626060856) (lf 3195163) (lf 3195163))) (node (node (lf 999903581619568790) (lf 1035953267681312868) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1630279) (lf 1035930175722389562) (lf 1630279) (lf 1630279)) (node (lf 1099005867797004452) (lf 1044959920871243838) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391829))) (node (node (node (lf 335877) (lf 98959536390151) (lf 335877) (lf 335877)) (node (lf 11745452171) (lf 139646433132572) (lf 11745452171) (lf 11745452171)) (node (lf 8781587041621250719886) (lf 8412697199984778100822) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056437) (lf 8191237152325639897102) (lf 2056437) (lf 2056437))) (node (node (lf 10805715087) (lf 1026919680147488820) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424645268) (lf 8412679163596036030510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 138003474399246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 7969822190140798730272) (lf 2072701) (lf 2072701))) (node (node (lf 32437539397651) (lf 1135020364855738446) (lf 32437539397651) (lf 32437539397651)) (node (lf 16980091061) (lf 8486421108292781178934) (lf 16980091061) (lf 16980091061)) (node (lf 14967070927) (lf 1130506871703568422) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 999920076709412932) (lf 3260711) (lf 3260711))) (node (node (lf 1843361) (lf 1144052852877934716) (lf 1843361) (lf 1843361)) (node (lf 5436416071) (lf 9371954898024021098554) (lf 5436416071) (lf 5436416071)) (node (lf 1908967) (lf 1044959922079203408) (lf 1908967) (lf 1908967)) (lf 3473755))) (node (node (node (lf 1384593) (lf 125351036682245) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 1135032458745249820) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432137) (lf 9371972930014716657754) (lf 14027432137) (lf 14027432137)) (node (lf 8389566565) (lf 8191102047635353419796) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013723795) (lf 1026920779659116598) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 7600878312461798129716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1130525562193559572) (lf 1794139) (lf 1794139)) (node (lf 25770819680) (lf 999920074293493792) (lf 25770819680) (lf 25770819680))) (node (node (lf 33537051025429) (lf 981902372551442437) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 9298122883533751631926) (lf 17114325167) (lf 17114325167)) (node (lf 6510223393) (lf 138001460478000) (lf 6510223393) (lf 6510223393)) (lf 3408183)) (node (node (lf 12148056227) (lf 918833285130780700) (lf 12148056227) (lf 12148056227)) (node (lf 14564335817) (lf 8412679180088710447180) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 5903651734897633214476) (lf 811051) (lf 811051)) (lf 3506535))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 1008905279020367900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 9298167931624653324364) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 990879888347234316) (lf 1958091) (lf 1958091))) (node (node (lf 7379454317793767374980) (lf 138547525812252) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071961176664260774) (lf 6715425586424339398702) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206673) (lf 9371972933313251541088) (lf 15101206673) (lf 15101206673)) (node (lf 7852433461) (lf 990895282047123476) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 1135007170716205110) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 7896044232040197341236) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825607806998102042) (lf 1022420479572934678) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3547567) (lf 999920074561929252) (lf 3547567) (lf 3547567))) (node (node (lf 33537050976269) (lf 1035945568885194757) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325175) (lf 9371927874227233570870) (lf 17114325175) (lf 17114325175)) (node (lf 123710025179297) (lf 124808529051696) (lf 123710025179297) (lf 123710025179297)) (lf 3227961))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 927843783054671900) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531337228) (lf 8265123242996786741326) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735087) (lf 990874390923231246) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887580933094851559428) (lf 1026916381478387758) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12148170899) (lf 837765193840148526) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623764) (lf 1022421578413490188) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023639) (lf 7231862349700968775702) (lf 2023639) (lf 2023639))) (node (node (lf 12282159251) (lf 1026922978682372154) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 9371909858729212428340) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520908) (lf 1130525562596212762) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3195157) (lf 999900278654697520) (lf 3195157) (lf 3195157))) (node (node (lf 12819062935) (lf 1026943869269082208) (lf 12819062935) (lf 12819062935)) (node (lf 8338874188302428700867) (lf 9371864826031473524794) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 1130511271226540092) (lf 1859779) (lf 1859779)) (lf 3375437))) (node (node (node (lf 1105927) (lf 100064618266629) (lf 1105927) (lf 1105927)) (node (lf 15637881001) (lf 981897974504865820) (lf 15637881001) (lf 15637881001)) (node (lf 52232104501263) (lf 1144034160575987796) (lf 52232104501263) (lf 52232104501263)) (node (lf 958563) (lf 120955808907278) (lf 958563) (lf 958563))) (node (node (lf 1140973581) (lf 918833285130780677) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025196665124454420) (lf 8265069182209072152622) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511405016791359471638) (lf 137998239137806) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 135255501242552) (lf 120956614213658) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 10805780631) (lf 1135019264605519877) (lf 10805780631) (lf 10805780631)) (node (lf 1548349) (lf 8043618185729653817398) (lf 1548349) (lf 1548349)) (node (lf 123710025195735) (lf 124805575999524) (lf 123710025195735) (lf 123710025195735)) (node (lf 3473693) (lf 999920076172542012) (lf 3473693) (lf 3473693))) (node (node (lf 53328528777241) (lf 1144039658604183652) (lf 53328528777241) (lf 53328528777241)) (node (lf 127008023060679) (lf 8412679170193105797178) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 138003474841668) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408215))) (node (node (node (lf 79791760605869320014184452) (lf 112155286536197) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12684927117) (lf 1135024762163740700) (lf 12684927117) (lf 12684927117)) (node (lf 53331750412365) (lf 9298167937122211463254) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023651) (lf 5903651739295679725588) (lf 2023651) (lf 2023651))) (node (node (lf 936836693155233932) (lf 1135006071204577332) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772698647) (lf 9371927869829187059758) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 1022408384810631188) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104999932092) (lf 7969876233336327274528) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10404369013426299748362) (lf 117656804573268) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 69823216705583) (lf 8043708257722201391158) (lf 69823216705583) (lf 69823216705583)) (node (lf 9371954918371161194702) (lf 1130512369261789222) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3178801) (lf 8191327260602071187536) (lf 3178801) (lf 3178801))) (node (node (lf 11208532131) (lf 927837185984806940) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 9371981919621785370682) (lf 7047028805) (lf 7047028805)) (node (lf 15638241449) (lf 138003609256030) (lf 15638241449) (lf 15638241449)) (lf 3318163)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 1144013269854748700) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 9372081008709192351820) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 990895281510252556) (lf 2056395) (lf 2056395))) (node (node (lf 2885787659) (lf 139647037456412) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 7527091332868290822190) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107603027) (lf 9298194966416557129828) (lf 6107603027) (lf 6107603027)) (node (lf 16980549861) (lf 990899680093700116) (lf 16980549861) (lf 16980549861))) (node (node (lf 810731505810817156) (lf 918836587491065914) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639157) (lf 8265060178308352278580) (lf 12416639157) (lf 12416639157)) (node (lf 121510733373595) (lf 1022435872735952918) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227913) (lf 990895283255083046) (lf 3227913) (lf 3227913))) (node (node (lf 10478020867438799912972) (lf 1144031962022789206) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12685090977) (lf 9371954895824997842998) (lf 12685090977) (lf 12685090977)) (node (lf 123709890896033) (lf 124809468690480) (lf 123709890896033) (lf 123709890896033)) (lf 3391803))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 1008908577555300380) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301325) (lf 9298167932724164952142) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958095) (lf 990876589946519566) (lf 1958095) (lf 1958095))) (node (node (lf 918813498284261508) (lf 1135002771930857477) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824099) (lf 8412553062806469427246) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1022435872064864268) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 990895282181341206) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 1135009369605242938) (lf 1253401) (lf 1253401)) (node (lf 34638576115739) (lf 8412724202890844700724) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690034775) (lf 1022420480244023328) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 120959030247472) (lf 3162391) (lf 3162391))) (node (node (lf 14966841499) (lf 1035951068658057312) (lf 14966841499) (lf 14966841499)) (node (lf 97926090784102505085681668) (lf 8412643141396086767674) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 1022424880303865918) (lf 57731139018789) (lf 57731139018789)) (lf 3408207))) (node (node (node (lf 581639) (lf 125353386082309) (lf 581639) (lf 581639)) (node (lf 3959775243) (lf 1144027563506122780) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644899552838074382) (lf 1144037459110920276) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974931) (lf 8191201123528620867598) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 963869282075574277) (lf 2214731789) (lf 2214731789)) (node (lf 101716973625493) (lf 981880382318870574) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 1130507969604599822) (lf 135804653084887) (lf 135804653084887)) (node (lf 1040507) (lf 8191246166121964421146) (lf 1040507) (lf 1040507))) (node (node (lf 12416393365) (lf 113255335444485) (lf 12416393365) (lf 12416393365)) (node (lf 68723570810909) (lf 9297996782744185028662) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025162959) (lf 138003474579492) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211553) (lf 990906279982137406) (lf 3211553) (lf 3211553))) (node (node (lf 1297089471455658008) (lf 1135033558995271782) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 7896134315035445444742) (lf 8265123232001670463546) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394278) (lf 1022435875957178438) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211609))) (node (node (node (lf 1384583) (lf 9060384796) (lf 1384583) (lf 1384583)) (node (lf 103365502861452) (lf 1135026961187029020) (lf 103365502861452) (lf 103365502861452)) (node (lf 14027448525) (lf 9298194958719975735382) (lf 14027448525) (lf 14027448525)) (node (lf 2056403) (lf 6789122476433113088020) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 837769595174993974) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 9298185929530488422446) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272279) (lf 1022421578950361108) (lf 15101272279) (lf 15101272279)) (node (lf 1148555360443678942) (lf 990900780410650656) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14698111115) (lf 125353251864660) (lf 14698111115) (lf 14698111115)) (node (lf 12819325103) (lf 9371873831031705026614) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018337) (lf 138003474595878) (lf 53332690018337) (lf 53332690018337)) (lf 3309873)) (node (node (lf 12013854883) (lf 1008901980485435420) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 963882476215369804) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 5682263784414951669772) (lf 909421) (lf 909421)) (lf 3457381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 963870381587218460) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893197963) (lf 1035941170838667342) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 990900779068473356) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 819750798753185838) (lf 11476770955) (lf 11476770955)) (node (lf 167129056083984) (lf 8043600166933097791534) (lf 167129056083984) (lf 167129056083984)) (node (lf 14430134467) (lf 1022395190134030348) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 8191291198819703324692) (lf 8523800679) (lf 8523800679))) (node (node (lf 98966248267908) (lf 102260219002885) (lf 98966248267908) (lf 98966248267908)) (node (lf 1515703) (lf 9371873829932193398836) (lf 1515703) (lf 1515703)) (node (lf 9224362949183415074970) (lf 1130525562327777302) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244301) (lf 7674701309857208188966) (lf 3244301) (lf 3244301))) (node (node (lf 14966595739) (lf 1026940570734198874) (lf 14966595739) (lf 14966595739)) (node (lf 12752191648) (lf 9371981917422762115126) (lf 12752191648) (lf 12752191648)) (node (lf 1013431976714698912) (lf 1022425979412856888) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522875))) (node (node (node (lf 106501) (lf 3441023) (lf 106501) (lf 106501)) (node (lf 3825606697) (lf 112155823800348) (lf 3825606697) (lf 3825606697)) (node (lf 990906280989769868) (lf 9298194954321929224270) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114718415) (lf 990879888481452046) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593105863934074886) (lf 1144009971790233646) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 33538930286629) (lf 918829987132964910) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775720983) (lf 1130525561656688652) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577667257) (lf 999920073622405142) (lf 16577667257) (lf 16577667257))) (node (node (lf 5972893719) (lf 112155823800325) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 9371972909123995729972) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701911) (lf 1022424878290599968) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 990895284463042616) (lf 3293463) (lf 3293463))) (node (node (lf 14966841487) (lf 1144037459715145824) (lf 14966841487) (lf 14966841487)) (node (lf 8412634141899923931268) (lf 963872580610719802) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 124809335259198) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178833))) (node (node (node (lf 1630343) (lf 95666437472284) (lf 1630343) (lf 1630343)) (node (lf 1400971) (lf 125351037141020) (lf 1400971) (lf 1400971)) (node (lf 122609573945487) (lf 1144040757645852756) (lf 122609573945487) (lf 122609573945487)) (node (lf 679987) (lf 8191210130727875624974) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 1008905281637974068) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759956) (lf 1144009971320127534) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068439) (lf 1022431474152505358) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089211) (lf 990883188224344096) (lf 2089211) (lf 2089211))) (node (node (lf 14564139161) (lf 1026933973664432206) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 7896125297933001785398) (lf 12685107381) (lf 12685107381)) (node (lf 17114603743) (lf 1022418281623388198) (lf 17114603743) (lf 17114603743)) (node (lf 3227941) (lf 8191246189211708604484) (lf 3227941) (lf 3227941))) (node (node (lf 15100813465) (lf 1144052852273938437) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 8412724206189379584058) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621353596925313064) (lf 1130525565549002822) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3359067))) (node (node (node (lf 1384581) (lf 123151744991237) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 1135030259721961500) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573265) (lf 9298167939321234718810) (lf 123709085573265) (lf 123709085573265)) (node (lf 1728691) (lf 8191075026037589147668) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 1008906381149601846) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 9372080992216517935150) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 124809334915092) (lf 15101272265) (lf 15101272265)) (node (lf 9408965512754617893054) (lf 8191291205416773091360) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 18143888236557) (lf 139646433132549) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564855) (lf 8043744286519220420662) (lf 1564855) (lf 1564855)) (node (lf 6510288977) (lf 124806918242352) (lf 6510288977) (lf 6510288977)) (lf 3473717)) (node (node (lf 55528894308389) (lf 1144009971319816220) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027399365) (lf 1144026463994544204) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 990873291277369356) (lf 909387) (lf 909387)) (lf 3408231)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1035927976698888220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386436) (lf 8265105228598277226574) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735143) (lf 1044956069225103372) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476885643) (lf 95663149137925) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 9297978763947629002798) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369477) (lf 1022401787203895308) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798647) (lf 8560289130689348747284) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044238889312262) (lf 1008908580038639674) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416622745) (lf 1144013269855010868) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218701) (lf 1130507970409906202) (lf 139103322218701) (lf 139103322218701)) (node (lf 3244303) (lf 8191237165519779430438) (lf 3244303) (lf 3244303))) (node (node (lf 12819112079) (lf 1135026961925505114) (lf 12819112079) (lf 12819112079)) (node (lf 13356277955) (lf 7896125300132025040954) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 1130525564609478712) (lf 827491) (lf 827491)) (lf 3195205))) (node (node (node (lf 1155205) (lf 3211649) (lf 1155205) (lf 1155205)) (node (lf 12416524455) (lf 1135019264605519900) (lf 12416524455) (lf 12416524455)) (node (lf 44535523106831) (lf 1008923970718318676) (lf 44535523106831) (lf 44535523106831)) (node (lf 15973810384) (lf 990883187016384526) (lf 15973810384) (lf 15973810384))) (node (node (lf 13892706443) (lf 819754097153851444) (lf 13892706443) (lf 13892706443)) (node (lf 93089501971846011145191444) (lf 9371864819434403758126) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 47834326425623) (lf 1130491476929937422) (lf 47834326425623) (lf 47834326425623)) (node (lf 15638143161) (lf 6789149501329412243482) (lf 15638143161) (lf 15638143161))) (node (node (lf 3825475609) (lf 1008918475777507404) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029082) (lf 7527109351664846848054) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451407) (lf 138003474546720) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 999920075904106552) (lf 3244315) (lf 3244315))) (node (node (lf 999903581619568782) (lf 1135032458745249797) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 56630687899719) (lf 1135009369000935482) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099004218327990436) (lf 1022425980218163268) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424597))) (node (node (node (lf 598021) (lf 100064618266652) (lf 598021) (lf 598021)) (node (lf 12550758563) (lf 981902372551442460) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092566125297806) (lf 9298140915524447191126) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007267) (lf 990900779202691086) (lf 2007267) (lf 2007267))) (node (node (lf 14026940559) (lf 1035926877187244037) (lf 14026940559) (lf 14026940559)) (node (lf 1499191) (lf 9298122879135705120814) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 1130525561790906382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389500989) (lf 990893083829141536) (lf 8389500989) (lf 8389500989))) (node (node (lf 32437539397643) (lf 1144027563506122757) (lf 32437539397643) (lf 32437539397643)) (node (lf 2072765) (lf 9298077847537477845046) (lf 2072765) (lf 2072765)) (node (lf 17114587355) (lf 1022421580158320678) (lf 17114587355) (lf 17114587355)) (node (lf 3408175) (lf 990906280519008326) (lf 3408175) (lf 3408175))) (node (node (lf 15100813465) (lf 810743593928343580) (lf 15100813465) (lf 15100813465)) (node (lf 5973286983) (lf 8486529196882861523002) (lf 5973286983) (lf 5973286983)) (node (lf 15638257865) (lf 124809335472216) (lf 15638257865) (lf 15638257865)) (lf 3490139))) (node (node (node (lf 1646737) (lf 125353386082332) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 1144039658134208540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206733) (lf 9298194960918998990938) (lf 15101206733) (lf 15101206733)) (node (lf 8389566549) (lf 120956211560468) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161207443) (lf 1035927976698888197) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 8264961099116549947444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696389844703002698) (lf 1022408384944848918) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227907) (lf 1044956070567280672) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025421) (lf 981902375571374166) (lf 33537051025421) (lf 33537051025421)) (node (lf 2089151) (lf 9371909859828724056118) (lf 2089151) (lf 2089151)) (node (lf 123710025212121) (lf 124807723647024) (lf 123710025212121) (lf 123710025212121)) (lf 3424567)) (node (node (lf 15369281699) (lf 927840484519739420) (lf 15369281699) (lf 15369281699)) (node (lf 15638077641) (lf 9298122895628379537484) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 6936669403027247153164) (lf 614443) (lf 614443)) (lf 3539303))))) (node (node (node (node (node (lf 548869) (lf 3506539) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 1026919677798285340) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 9371954907919625748556) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 8191075021639542636556) (lf 1958059) (lf 1958059))) (node (node (lf 1138699) (lf 139646432673797) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 6862999539014284247086) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8265082710607389065360) (lf 9298194964217533874272) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2072821) (lf 8191201126827155750932) (lf 2072821) (lf 2072821))) (node (node (lf 46732801122323) (lf 1144014369836744758) (lf 46732801122323) (lf 46732801122323)) (node (lf 11511025036863824265240) (lf 8264979113515059462196) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610379350227) (lf 1022424877619511318) (lf 122610379350227) (lf 122610379350227)) (node (lf 3383707) (lf 846767993437683750) (lf 3383707) (lf 3383707))) (node (node (lf 10478020867438799962132) (lf 1135024762163740677) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12819341497) (lf 8412724203990356328502) (lf 12819341497) (lf 12819341497)) (node (lf 123710025113761) (lf 124809065988144) (lf 123710025113761) (lf 123710025113761)) (lf 3277113))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 102260219002908) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 9298140911126400680014) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 6125012664882062114830) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000833945388945089052676) (lf 1026916381612605486) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550856883) (lf 7896044228741662457902) (lf 12550856883) (lf 12550856883)) (node (lf 102762974708232082422267924) (lf 1022424876948422668) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023607) (lf 990893083158052886) (lf 2023607) (lf 2023607))) (node (node (lf 14429642899) (lf 1035930177802911802) (lf 14429642899) (lf 14429642899)) (node (lf 34638710399027) (lf 8265123228703135580212) (lf 34638710399027) (lf 34638710399027)) (node (lf 138553297944780) (lf 1022408385615937568) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227925) (lf 120958896013360) (lf 3227925) (lf 3227925))) (node (node (lf 14966546583) (lf 1026943869403299936) (lf 14966546583) (lf 14966546583)) (node (lf 1613893) (lf 927843783457488954) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 1022425979681292348) (lf 1859747) (lf 1859747)) (lf 3440973))) (node (node (node (lf 122887) (lf 113258757996549) (lf 122887) (lf 122887)) (node (lf 1044936279962468516) (lf 1008919572671741980) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929465414) (lf 1026943867054456916) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958547) (lf 999877188910448654) (lf 958547) (lf 958547))) (node (node (lf 2214731791) (lf 918833288956182580) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740197) (lf 9298086850338686091310) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110882003) (lf 1130504671069667342) (lf 122610110882003) (lf 122610110882003)) (node (lf 134155989614776) (lf 990893083426488346) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 12416393367) (lf 1135019265344110668) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504349) (lf 8264979114614571089974) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025195727) (lf 1022418281489170468) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490077) (lf 990899682912272446) (lf 3490077) (lf 3490077))) (node (node (lf 53328528777233) (lf 1144039658738401380) (lf 53328528777233) (lf 53328528777233)) (node (lf 118211393151171) (lf 8486466146488078221370) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 1022439174357893188) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424599))) (node (node (node (lf 1106053) (lf 112159246352412) (lf 1106053) (lf 1106053)) (node (lf 12617859236) (lf 1144031961552699420) (lf 12617859236) (lf 12617859236)) (node (lf 12396644407632502259728) (lf 9371954913417183887446) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 6936669407425293664276) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 1144013269854748677) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 8412724199592309817390) (lf 34638307680295) (lf 34638307680295)) (node (lf 12691760790363645214744) (lf 124804502257684) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089087) (lf 990899680899006496) (lf 2089087) (lf 2089087))) (node (node (lf 12550627475) (lf 119852807913477) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672815) (lf 8265069186607118663734) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 1022435873809694758) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 999920077514719312) (lf 3211569) (lf 3211569))) (node (node (lf 11476967587) (lf 95663149137948) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 9372080998813587701818) (lf 5973352521) (lf 5973352521)) (node (lf 15638241449) (lf 5903597691702104670220) (lf 15638241449) (lf 15638241449)) (lf 3514795)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 837769590141796380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698520779) (lf 963883575726997582) (lf 14698520779) (lf 14698520779)) (node (lf 2056363) (lf 8191201122429109239820) (lf 2056363) (lf 2056363))) (node (node (lf 1812062219) (lf 810743593928343557) (lf 1812062219) (lf 1812062219)) (node (lf 1369121227842846736) (lf 7600878309163263246382) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 5704933395) (lf 9371981942711529554020) (lf 5704933395) (lf 5704933395)) (node (lf 16980549813) (lf 8191237155624174780436) (lf 16980549813) (lf 16980549813))) (node (node (lf 83572884127876) (lf 918836587625283642) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416639157) (lf 9298077846437966217268) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 124809334931478) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 8191201136722760400934) (lf 3260681) (lf 3260681))) (node (node (lf 10805797015) (lf 1144031962157006934) (lf 10805797015) (lf 10805797015)) (node (lf 12752224440) (lf 9298185933928534933558) (lf 12752224440) (lf 12752224440)) (node (lf 123709622460577) (lf 138003608223792) (lf 123709622460577) (lf 123709622460577)) (lf 3440955))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 1026922976333217820) (lf 3288670245) (lf 3288670245)) (node (lf 121509793800333) (lf 9371954909019137376334) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958063) (lf 6125039686479826386958) (lf 1958063) (lf 1958063))) (node (node (lf 1171471) (lf 1135002772535476270) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 8486340039101441851438) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721043) (lf 124809334849548) (lf 52232775721043) (lf 52232775721043)) (node (lf 16577781943) (lf 8191201127926667378710) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910037) (lf 1135009369739460666) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 9298167918430513791028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034767) (lf 1130506871300915232) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 999903577189630000) (lf 3211543) (lf 3211543))) (node (node (lf 12819030159) (lf 1135030259721961477) (lf 12819030159) (lf 12819030159)) (node (lf 97926681079912863791333380) (lf 8486430117691059191866) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 1130512370872401982) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440975))) (node (node (node (lf 1171591) (lf 126452897726469) (lf 1171591) (lf 1171591)) (node (lf 1433771) (lf 117653516222492) (lf 1433771) (lf 1433771)) (node (lf 114912858300615) (lf 1135032458745249876) (lf 114912858300615) (lf 114912858300615)) (node (lf 974899) (lf 7674701296663068655630) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 981883680853491717) (lf 3288473613) (lf 3288473613)) (node (lf 103915996881045) (lf 1008901980485746734) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881943) (lf 1022424877082640398) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007707) (lf 990906277566218266) (lf 1007707) (lf 1007707))) (node (node (lf 14563877013) (lf 963883579015348302) (lf 14563877013) (lf 14563877013)) (node (lf 12685107381) (lf 9371783759039157452854) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862871) (lf 1044959919126413348) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244321) (lf 990910678028714046) (lf 3244321) (lf 3244321))) (node (node (lf 1297089471455625232) (lf 1144040757645852677) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8486430125394151096454) (lf 8486484160886587736122) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076843046387410583718) (lf 124809335324742) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227993))) (node (node (node (lf 1646727) (lf 117656804573212) (lf 1646727) (lf 1646727)) (node (lf 12617810060) (lf 1144034160575987740) (lf 12617810060) (lf 12617810060)) (node (lf 123709085573321) (lf 9371981935014948159574) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056371) (lf 6936696429023057936404) (lf 2056371) (lf 2056371))) (node (node (lf 5570224147) (lf 837769595309211702) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855654) (lf 9371972905825460846638) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509721) (lf 1022424877485293588) (lf 123709622509721) (lf 123709622509721)) (node (lf 1148555360443678910) (lf 8191246169420499304480) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14698373275) (lf 126450682986501) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 1008906378532257846) (lf 1564859) (lf 1564859)) (node (lf 6510338129) (lf 1022439172344627238) (lf 6510338129) (lf 6510338129)) (lf 3375413)) (node (node (lf 8338730055520019054755) (lf 1026916379263352860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 1008918473160163404) (lf 14027399367) (lf 14027399367)) (node (lf 893027) (lf 5903624713299868942348) (lf 893027) (lf 893027)) (lf 3506533)))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 100617059360931) (lf 981884780365135900) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698504387) (lf 1135020364117213262) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 8191246158425383026700) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624254603) (lf 837765197128482862) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 8264961095818015064110) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1130481581190922252) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 990910675210141716) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256632912558071889926) (lf 102263641767994) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639145) (lf 1008905279020630068) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956382669815962) (lf 1022405086678351898) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 7969849215037097885734) (lf 3260685) (lf 3260685))) (node (node (lf 10805764239) (lf 1026940570868416602) (lf 10805764239) (lf 10805764239)) (node (lf 12617973920) (lf 9372080996614564446262) (lf 12617973920) (lf 12617973920)) (node (lf 1013431976446263456) (lf 1130512370469748792) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162431))) (node (node (node (lf 172037) (lf 3473791) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 963882476215304220) (lf 7046832169) (lf 7046832169)) (node (lf 990906280989720716) (lf 9371981930616901648462) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114718383) (lf 8191093037137563779086) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745239183) (lf 1144009971319816199) (lf 11745239183) (lf 11745239183)) (node (lf 33538930286613) (lf 7896125293534955274286) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 1130484879860072462) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443580633) (lf 6936696432321592819738) (lf 16443580633) (lf 16443580633))) (node (node (lf 2214797333) (lf 963882476215304197) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124557991190806554) (lf 9298194940028278063156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701903) (lf 1022431475360464928) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 8191237175415384080440) (lf 3326231) (lf 3326231))) (node (node (lf 855771900466610318) (lf 1035953265466703877) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1026930679425286276) (lf 1008908577555513402) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644005) (lf 138003474792510) (lf 134705812644005) (lf 134705812644005)) (lf 3260753))) (node (node (node (lf 139269) (lf 95666571690012) (lf 139269) (lf 139269)) (node (lf 11745452195) (lf 126450682986524) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125297862) (lf 1144052852273938516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111830139851395718072385586) (lf 7305793436785970806798) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 1026919677798285317) (lf 5436219409) (lf 5436219409)) (node (lf 9002839869819446395028) (lf 8043744282121173909550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 1130522263255973902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056411) (lf 936836688792387616) (lf 2056411) (lf 2056411))) (node (node (lf 7969822190145161576596) (lf 1035941170838618117) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091067) (lf 8043699250522946633782) (lf 16980091067) (lf 16980091067)) (node (lf 122610245099727) (lf 1130504672680280102) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211559) (lf 990906280384790596) (lf 3211559) (lf 3211559))) (node (node (lf 1319057) (lf 1144052852743716988) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 8486511182484352008250) (lf 1646665) (lf 1646665)) (node (lf 15638257893) (lf 1022435876628267088) (lf 15638257893) (lf 15638257893)) (lf 3391835))) (node (node (node (lf 1646725) (lf 123151744991239) (lf 1646725) (lf 1646725)) (node (lf 34637904994319) (lf 1144037459110920220) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448465) (lf 9371954915616207143002) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056518695862450) (lf 6789140490831622602772) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 1026920777309929477) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 6863008549512073887796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 138003474448404) (lf 15101272217) (lf 15101272217)) (node (lf 8523849825) (lf 990910676015448096) (lf 8523849825) (lf 8523849825))) (node (node (lf 33537319477275) (lf 139646903238740) (lf 33537319477275) (lf 33537319477275)) (node (lf 17114325175) (lf 8265105215404137693238) (lf 17114325175) (lf 17114325175)) (node (lf 53332287299617) (lf 138001057775664) (lf 53332287299617) (lf 53332287299617)) (lf 3506485)) (node (node (lf 10773132748219717271556) (lf 819754091852234780) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14564270277) (lf 8043744298613848326220) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 8191020978444014092300) (lf 909355) (lf 909355)) (lf 3424615)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 1135007169977434140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12248998395249496195084) (lf 8412679181188222074958) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449927759) (lf 990873291411587086) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624369291) (lf 963865986829303854) (lf 13624369291) (lf 13624369291)) (node (lf 12282405043) (lf 9371765740242601426990) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 1022405085738827788) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 6125012669280108625942) (lf 7986667575) (lf 7986667575))) (node (node (lf 118207768879251) (lf 1008908580172857402) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515701) (lf 8043744285419708792884) (lf 1515701) (lf 1515701)) (node (lf 1135030266232520908) (lf 1022424877887946778) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3260687) (lf 990900780813303846) (lf 3260687) (lf 3260687))) (node (node (lf 14966595727) (lf 1144034161046044762) (lf 14966595727) (lf 14966595727)) (node (lf 14161584323) (lf 8265060181606887161914) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 1044959920468590648) (lf 843875) (lf 843875)) (lf 3211591))) (node (node (node (lf 1220741) (lf 3244417) (lf 1220741) (lf 1220741)) (node (lf 15637749927) (lf 1144026463994478620) (lf 15637749927) (lf 15637749927)) (node (lf 61029271347279) (lf 1135024762163740756) (lf 61029271347279) (lf 61029271347279)) (node (lf 1949928) (lf 8191102044336818536462) (lf 1949928) (lf 1949928))) (node (node (lf 13892968591) (lf 837768490630152197) (lf 13892968591) (lf 13892968591)) (node (lf 93091568025198314593337380) (lf 927837186387722286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 1022408384407977998) (lf 52232641372183) (lf 52232641372183)) (node (lf 135256306680024) (lf 7010510430214329516058) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 5972959257) (lf 1026932871938015237) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150619963546) (lf 7600896327959819272246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364418639) (lf 1022439171941974048) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 7969885255928744820796) (lf 3277083) (lf 3277083))) (node (node (lf 999903581619536014) (lf 1135032459349426276) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 56630687948871) (lf 1144016568389894202) (lf 56630687948871) (lf 56630687948871)) (node (lf 65428391796839) (lf 1022431477776384068) (lf 65428391796839) (lf 65428391796839)) (lf 3473749))) (node (node (node (lf 204817) (lf 102258473926661) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 1008923970718318620) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 9371927891819419615318) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007251) (lf 8191327224318187470862) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 1035926879268028468) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 9371909855430677545006) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 1022401787740766228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050675347516) (lf 990895282852429856) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50031738724379) (lf 1144027563976278094) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 9371864823832450269238) (lf 1564735) (lf 1564735)) (node (lf 14967038159) (lf 1130507971215212582) (lf 14967038159) (lf 14967038159)) (node (lf 3440943) (lf 8191327255104513048646) (lf 3440943) (lf 3440943))) (node (node (lf 15100813457) (lf 819750793317302300) (lf 15100813457) (lf 15100813457)) (node (lf 7047028807) (lf 9298185936127558189114) (lf 7047028807) (lf 7047028807)) (node (lf 15638257833) (lf 138003475005528) (lf 15638257833) (lf 15638257833)) (lf 3539291))) (node (node (node (lf 1384601) (lf 126450682527749) (lf 1384601) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 1135033558256893980) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085556881) (lf 9372081016405773746266) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566517) (lf 999880487445331988) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013756563) (lf 1035927978913873974) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 9297978767246163886132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844703002650) (lf 1130494776001740822) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3416479) (lf 8560036937906308562980) (lf 3416479) (lf 3416479))) (node (node (lf 18143888187405) (lf 1008923973335646294) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 8265123229802647207990) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212113) (lf 138001863180336) (lf 123710025212113) (lf 123710025212113)) (lf 3473719)) (node (node (lf 12148088997) (lf 98961684070428) (lf 12148088997) (lf 12148088997)) (node (lf 15638143177) (lf 9371909871923351961676) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 990876589812301836) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3228009))))) (node (node (node (node (node (lf 155655) (lf 3539307) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 1035926877187244060) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107553867) (lf 9371972922318135263308) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 990883186882166796) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 139646903238684) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 9297969756748374245422) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 9371981940512506298464) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 7231979442191768993812) (lf 2007269) (lf 2007269))) (node (node (lf 46732801187861) (lf 1144014369970962486) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405154423445192728) (lf 9297996781644673400884) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 122610379350171) (lf 1022425977131155478) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 120957419520038) (lf 3178761) (lf 3178761))) (node (node (lf 10478020867438799962124) (lf 1135024762768031830) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819341473) (lf 8486511180285328752694) (lf 12819341473) (lf 12819341473)) (node (lf 123709890961617) (lf 15235514416) (lf 123709890961617) (lf 123709890961617)) (lf 3309881))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 963872580610506780) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301381) (lf 9371927887421373104206) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958119) (lf 693632411162066958) (lf 1958119) (lf 1958119))) (node (node (lf 13758472331) (lf 1035923578652311557) (lf 13758472331) (lf 13758472331)) (node (lf 12282388643) (lf 8043618181331607306286) (lf 12282388643) (lf 12282388643)) (node (lf 12544308434414017740820) (lf 1022425976460066828) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783959) (lf 7305757412386998288406) (lf 17114783959) (lf 17114783959))) (node (node (lf 14429905047) (lf 1035930177937129530) (lf 14429905047) (lf 14429905047)) (node (lf 34638710399003) (lf 9298140896832749518900) (lf 34638710399003) (lf 34638710399003)) (node (lf 138553499295948) (lf 124805307564064) (lf 138553499295948) (lf 138553499295948)) (node (lf 3277077) (lf 999902477677985840) (lf 3277077) (lf 3277077))) (node (node (lf 12819062927) (lf 1035951066443415557) (lf 12819062927) (lf 12819062927)) (node (lf 55531042054213) (lf 7896134307331279798330) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1130522266342981692) (lf 1876069) (lf 1876069)) (lf 3457357))) (node (node (node (lf 188423) (lf 117656804573189) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 1026933971449659420) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 1035951066443415636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958515) (lf 8191183109130111352846) (lf 958515) (lf 958515))) (node (node (lf 3288473615) (lf 927840488210939956) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995749) (lf 9371873826633658515502) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748119) (lf 1022420479036063758) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 990895282449776666) (lf 2056315) (lf 2056315))) (node (node (lf 14563877015) (lf 1144026463994478597) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 8412553067204515938358) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862875) (lf 1022420480512458788) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522845) (lf 8191237178713918963774) (lf 3522845) (lf 3522845))) (node (node (lf 1297054836503805968) (lf 1135033558256893957) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 127008023044291) (lf 9298122885732774887482) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 1130525565414785092) (lf 128108608413863) (lf 128108608413863)) (lf 3473751))) (node (node (node (lf 1187975) (lf 113258757996572) (lf 1187975) (lf 1187975)) (node (lf 11409850508) (lf 1008926169741606940) (lf 11409850508) (lf 11409850508)) (node (lf 114912858317001) (lf 9298185951520720978006) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023603) (lf 990876590349172756) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 1144013270325116980) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680279) (lf 9298167915131978907694) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691792317210438467608) (lf 1022420479438716948) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523604031) (lf 7674737335355692335136) (lf 8523604031) (lf 8523604031))) (node (node (lf 14698111123) (lf 123154362794068) (lf 14698111123) (lf 14698111123)) (node (lf 1432213954964668462) (lf 8412643139197063512118) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 53332690018385) (lf 1130522264866586662) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244337) (lf 999920078051590232) (lf 3244337) (lf 3244337))) (node (node (lf 12013838499) (lf 963865983540641820) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 7896134317226884448332) (lf 7047094345) (lf 7047094345)) (node (lf 1908937) (lf 639588116121894924) (lf 1908937) (lf 1908937)) (lf 3375461)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 88859811120682653817520134) (lf 918834384642424860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198019) (lf 981897974504915022) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 990896381021896716) (lf 1663147) (lf 1663147))) (node (node (lf 9597722763) (lf 810743599364210734) (lf 9597722763) (lf 9597722763)) (node (lf 167129056133160) (lf 819750795330633774) (lf 167129056133160) (lf 167129056133160)) (node (lf 6107619411) (lf 9372081021903331885156) (lf 6107619411) (lf 6107619411)) (node (lf 16443547829) (lf 8191246162823429537812) (lf 16443547829) (lf 16443547829))) (node (node (lf 810731505810817156) (lf 927843786745823290) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639145) (lf 9371864822732938641460) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 138003474464790) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 7231979452087373643814) (lf 3293449) (lf 3293449))) (node (node (lf 10805797007) (lf 1008926172358901850) (lf 10805797007) (lf 10805797007)) (node (lf 104466222612640) (lf 9371972910223507357750) (lf 104466222612640) (lf 104466222612640)) (node (lf 1013431976714764496) (lf 1022420481854636088) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473723))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 1135009369000722460) (lf 3825541157) (lf 3825541157)) (node (lf 990906280989769924) (lf 9298185947122674466894) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040911055) (lf 720654008926339086) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961448974183116652550) (lf 1135002772669693998) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6863008549520194945170) (lf 9297996778346138517550) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775721031) (lf 138003474382860) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577650871) (lf 990900779739562006) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214797335) (lf 1144016568860000314) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 9371954894725486215220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701915) (lf 1022421579755667488) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 120959567183920) (lf 3227927) (lf 3227927))) (node (node (lf 14966513807) (lf 1135030260326170720) (lf 14966513807) (lf 14966513807)) (node (lf 125907840344261) (lf 9298086856935755857978) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 1022435875420307518) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457359))) (node (node (node (lf 1237127) (lf 138547525812229) (lf 1237127) (lf 1237127)) (node (lf 1400995) (lf 119852807913500) (lf 1400995) (lf 1400995)) (node (lf 122609573945543) (lf 1144039658134208596) (lf 122609573945543) (lf 122609573945543)) (node (lf 811091) (lf 7969849201842958352398) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 1008905279020367877) (lf 5435957261) (lf 5435957261)) (node (lf 6936804533563976614036) (lf 1035923578652622894) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 1130511268139532302) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 999920073890840602) (lf 1007675) (lf 1007675))) (node (node (lf 12416458905) (lf 1008919575289135182) (lf 12416458905) (lf 12416458905)) (node (lf 1548475) (lf 7600977392753112088630) (lf 1548475) (lf 1548475)) (node (lf 15101321431) (lf 124805710217254) (lf 15101321431) (lf 15101321431)) (node (lf 3277089) (lf 999920076306759742) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164750401552) (lf 1144040758115811430) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466154191170060422) (lf 9298140900131284402234) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 138003474858054) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277145))) (node (node (node (lf 1187973) (lf 119852807454725) (lf 1187973) (lf 1187973)) (node (lf 1433647) (lf 1026943867054456860) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 9372081014206750490710) (lf 14027448521) (lf 14027448521)) (node (lf 1859795) (lf 7969714097152671875092) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 100061195714565) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 9298194936729743179822) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384969) (lf 1022435872601735188) (lf 14564384969) (lf 14564384969)) (node (lf 1148555360443547838) (lf 7969930276531855818784) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 981886983751221386) (lf 138546787287045) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114325179) (lf 1135007169977679926) (lf 17114325179) (lf 17114325179)) (node (lf 53332689952801) (lf 1130525563401519142) (lf 53332689952801) (lf 53332689952801)) (lf 3391797)) (node (node (lf 1351717) (lf 1035923578652311580) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 1026932871938080844) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 6936642381429482881036) (lf 893003) (lf 893003)) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 1008906378532012060) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504331) (lf 1144027563506171982) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 990910674673270796) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403045515) (lf 837765197262700590) (lf 10403045515) (lf 10403045515)) (node (lf 3691421747) (lf 8412535048407959912494) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 1022398488668962828) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 999920073488187412) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777027746147745798) (lf 963872583899070522) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416639129) (lf 1026919677798547508) (lf 12416639129) (lf 12416639129)) (node (lf 123709890977997) (lf 124804904910874) (lf 123709890977997) (lf 123709890977997)) (node (lf 3162383) (lf 990896382766727206) (lf 3162383) (lf 3162383))) (node (node (lf 12819112087) (lf 1035947767908483077) (lf 12819112087) (lf 12819112087)) (node (lf 4765294659) (lf 7600977394952135344186) (lf 4765294659) (lf 4765294659)) (node (lf 1013430876934635680) (lf 124809335210040) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3350935))) (node (node (node (lf 303109) (lf 3506559) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 1008918473160097820) (lf 7046897705) (lf 7046897705)) (node (lf 1695823) (lf 9372081009808703979598) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 6936723447322287325198) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 1144009971924451374) (lf 13892722831) (lf 13892722831)) (node (lf 31339638464533) (lf 8265060175009817395246) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641470535) (lf 1130485979371716622) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443580601) (lf 990879889286758426) (lf 16443580601) (lf 16443580601))) (node (node (lf 3825410069) (lf 963882479503720524) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648923) (lf 9371981916323250487348) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909938767) (lf 1022435873407041568) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162395) (lf 990900782021263416) (lf 3162395) (lf 3162395))) (node (node (lf 999887088542466190) (lf 1035953267547095140) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1026932878649892996) (lf 1026922976333430842) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1099005867797004484) (lf 1130525565012131902) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3375445))) (node (node (node (lf 204805) (lf 98959536390149) (lf 204805) (lf 204805)) (node (lf 12550791339) (lf 138546787287068) (lf 12550791339) (lf 12550791339)) (node (lf 8191291231262545068174) (lf 8265123247394833252438) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023669) (lf 7674728318260832927758) (lf 2023669) (lf 2023669))) (node (node (lf 9731956877) (lf 1026919680013271092) (lf 9731956877) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 8265105211006091182126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 124809334865934) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 120957016866848) (lf 2056379) (lf 2056379))) (node (node (lf 1269787) (lf 1135020364117164037) (lf 1269787) (lf 1269787)) (node (lf 1548469) (lf 8265060179407863906358) (lf 1548469) (lf 1548469)) (node (lf 14967070935) (lf 1022420480646676518) (lf 14967070935) (lf 14967070935)) (node (lf 3227943) (lf 8191291225207982391364) (lf 3227943) (lf 3227943))) (node (node (lf 15100813457) (lf 1144052852273938439) (lf 15100813457) (lf 15100813457)) (node (lf 4899528773) (lf 9298167921729048674362) (lf 4899528773) (lf 4899528773)) (node (lf 15638257893) (lf 124809335406672) (lf 15638257893) (lf 15638257893)) (lf 3440987))) (node (node (node (lf 1253521) (lf 123154362794012) (lf 1253521) (lf 1253521)) (node (lf 61026184060943) (lf 1035953265466703900) (lf 61026184060943) (lf 61026184060943)) (node (lf 123709085556937) (lf 9298185953719744233562) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 990883187419037716) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 1026920779524898870) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 7527091336166825705524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905540248) (lf 1022439171136667668) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 25770836092) (lf 8191327234213792120864) (lf 25770836092) (lf 25770836092))) (node (node (lf 15944730714125) (lf 139647037456468) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564847) (lf 8486466144289054965814) (lf 1564847) (lf 1564847)) (node (lf 6510288929) (lf 124807320944688) (lf 6510288929) (lf 6510288929)) (lf 3522869)) (node (node (lf 10773348921001831055364) (lf 837768490630152220) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638012101) (lf 8265105227498765598796) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 990874390789013516) (lf 811083) (lf 811083)) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447494) (lf 1144014369366392860) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 100344827885064449117683724) (lf 9298122896727891165262) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927727) (lf 8191020979543525720078) (lf 7449927727) (lf 7449927727))) (node (node (lf 7453250302387237781643) (lf 1008901982968873006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550840499) (lf 7527109347266800336942) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486623812) (lf 124803965386764) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2089207) (lf 990876590483390486) (lf 2089207) (lf 2089207))) (node (node (lf 12282175639) (lf 1026922976333217797) (lf 12282175639) (lf 12282175639)) (node (lf 1515689) (lf 8265105214304626065460) (lf 1515689) (lf 1515689)) (node (lf 123160135155916) (lf 124809334964250) (lf 123160135155916) (lf 123160135155916)) (node (lf 3293455) (lf 990906278371524646) (lf 3293455) (lf 3293455))) (node (node (lf 14966841505) (lf 1144034161180262490) (lf 14966841505) (lf 14966841505)) (node (lf 13624729795) (lf 8486421110491804434490) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 1022421581634715708) (lf 1876195) (lf 1876195)) (lf 3227975))) (node (node (node (lf 1351813) (lf 3277185) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 113255335444508) (lf 12416524453) (lf 12416524453)) (node (lf 52232238784527) (lf 1144031961552699476) (lf 52232238784527) (lf 52232238784527)) (node (lf 1949904) (lf 846754799298150414) (lf 1949904) (lf 1949904))) (node (node (lf 7600842263877932630150) (lf 837768495663366196) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025198314593337364) (lf 7896134300734210031662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 1130494775464869902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135256306679992) (lf 7305658335394219212826) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 5973155865) (lf 1026932874152804428) (lf 5973155865) (lf 5973155865)) (node (lf 9224218816401005428890) (lf 837769591886659638) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913153249393756520526) (lf 1130525562998865952) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3375389) (lf 8191246184813662093372) (lf 3375389) (lf 3375389))) (node (node (lf 999903581216882830) (lf 1135032459483644004) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 98530627489893313900199942) (lf 8043744288718243676218) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 1022435875822960708) (lf 57731273252903) (lf 57731273252903)) (lf 3490133))) (node (node (node (lf 598033) (lf 102263507337244) (lf 598033) (lf 598033)) (node (lf 11476967565) (lf 1026938369496236060) (lf 11476967565) (lf 11476967565)) (node (lf 8781650092016033906830) (lf 8412724221582542372950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007219) (lf 999920073085534222) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 1135006070465789957) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 8265123225404600696878) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 1022405086275698708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105000128732) (lf 8191201133424225517600) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10404224881745549475850) (lf 1144027564110495822) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 34638576148527) (lf 927841584434233398) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587351) (lf 1022424878693253158) (lf 17114587351) (lf 17114587351)) (node (lf 3457327) (lf 999920076843630662) (lf 3457327) (lf 3457327))) (node (node (lf 1335331) (lf 837765192095219740) (lf 1335331) (lf 1335331)) (node (lf 5436416069) (lf 9371972912422530613306) (lf 5436416069) (lf 5436416069)) (node (lf 1908965) (lf 1022439175700070488) (lf 1908965) (lf 1908965)) (lf 3162463))) (node (node (node (lf 1646745) (lf 126452897726492) (lf 1646745) (lf 1646745)) (node (lf 105015105872015) (lf 1144040757645852700) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 8486529217773582450784) (lf 14027432081) (lf 14027432081)) (node (lf 7852564565) (lf 7969822183543728963604) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161240211) (lf 1135007169977434117) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 9371765743541136310324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844702937114) (lf 124804636475414) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3482023) (lf 120957285302308) (lf 3482023) (lf 3482023))) (node (node (lf 33537319477269) (lf 1026938369496236037) (lf 33537319477269) (lf 33537319477269)) (node (lf 17114325179) (lf 8412697182392592056374) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212065) (lf 124807857881136) (lf 123710025212065) (lf 123710025212065)) (lf 3522871)) (node (node (lf 15369314469) (lf 963869282075574300) (lf 15369314469) (lf 15369314469)) (node (lf 8560262142083443769540) (lf 8412724216084984234060) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958115) (lf 720652909414711308) (lf 1958115) (lf 1958115)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p25290 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c30686010dae0e14189863f138a1bd466a8fb9206e0a0c4c98921136e268c47b88a306c20924105893e99ab183430086d700ce120c06d9043050e35e4665821f15ca09cc6ae49c58da6183430089c52006120c06d8c83050e15dc10f8aed19aa36c413c8d66a08b0c8481c85e7048636dc63b86d30c1a180436b838507160c4c698863f208a2f7c8018b8f01b60d7c1438aeca08b34c418986d70dea1b9c69f90430afa34ea821cbd306c22e12820c7510e11254e65f8d5104ea357249fc6930c3611ec238893f12a6185c20286fea06f18043068283010640dc02688a5207b35e46ae8273199540ee7c08778a06f1b4c19090030dae3ea481b892306c6229281cc6010c7940de30686011f96020c81ac04d05151d4e40b8752a007270c4e280829b6f18046dac5df0c79346e06d808298ef1b5c5ee86d518ee1b4c64783430d8e19b43308a7902ba36dc68d8c670a721f6c691835d06c22e3418982f903320e4a68dcdb70daa31dc36b8bdd14f205743698c8f0cda36d468d8361171a0c4c3ad4db59b6e36d436a8c770dae2f7453c815d2006153c29050038daa31dc3698c8f1a4614bc29d8c81185e400c2758471032e16526dbcdb50daa31dc36b8bdd14f205743698c8f06861b1c81a8db70356068c3ed8c67200614823edc6950a72123c27e87db0fca1e4441b83310bea1ba2801c66b0cc240da6dbd035207240ec36a8c770da6323c30586011b6e14bc29d8c81200630ba81dcdb50c0240ec2be863ea0771b5429050398daa31dc3698c8f0cd619840d481a11b6e14bc29c8c8118ce40de27584d8a06b1b5c5ee86d3191e19b4330860d0c020d741b08363171a2bac189828703420be26dac6d518ee1b5c5ee8a7902ba1b4c647860d0c0240d4640852f1bc6348481b8db506c62bac0d48286a06f1b5463b86d717ba057469086d3191e14bc0d58de2a06b1b5463b86d717ba29e40ae89bd0da6323c3068601206a348481b8caf2076025c81c903d1b6a06ac2c985911bc611c42758539207f14ec60f503d86ba0d8c8188aeaa0771b5436b816f01e233d40be8d3b2073064c0c88de30dce36d281bc0910c7e120c05550358c0240ce23d863ea06318b4143502f8662140c816c7930f321f723e2c8190f891ec63f287b09f5f1b3c0ae8faea0571e643c9477d8efa40a640587f6a04f154c7bd4fe58d9e0d847f2502587921722811cf97103d4086247852b09f53fa62ce8fe8a03f181c3378512a03b0ef42e0501b8dae0a941b48340900311ac22c47ff8faa20043ff473790361cda80cc74f0e1b1c3403150178e9a405640b8782a027200441187aa8f0f1f8c3c3500b8dae402a808c62d0c7d200e40185fca01f18a43754ff58822104a410c6d70ce60aac1568ff50a291bf637e8820a01b02f422d47d3905e1f4a805c37f0de318a4378500986a21482803c6d702da3fba802c6af024e0bfa801c47108b51376238845c89af137433284d6882718ac308440f8826103c01845c58b3a1712800c23d047216e27ffc5a10b4a086a3ffc4fb0c9e17f2382c7050ffe17f27fec54f0b293fee36e85fd103e20bc3ff4ff98ba218f2380c7010fb53fde41187d49feb10540184f959f2a1f527f9cfed10653fc62d185a500613fbe24885570a291e9e40587a68eb71abc09382f88dff16742fe88010dfa1d6c3f9883104fa171422186e8888316743c5878f0dfa1bfc3ad87f3100609f422085c48ec319cc26f4441888217f2381c7030ec11d763ae8fed90321fd27f5c35b1f553fa61de85c48f8f1fdc40587c69fcf17f43ec880b10053e3e7c786e89fcb0a6c1964fe384920a6c19a4fe1891212fa7efc7d3105e207a3afc80b0ebd3f7610c863104393f6e02882190c623eea7ecc30700c61e14386c8090e193f5e1cd83cc85b300fc11c81e304050b3e167865f05b1072e09a80e90212072c3918fd5903a1d2a7e9c4910a1d03ce07a80f30ce93f4614f83389edf00f434481129dd31ab47b744cb8cce19cc26a44c5898a132c33a4ee79dce3ba41ec8eee9dcf0f6c1f28ee69f9f00f40a580829f9b0144126824f04353f2e028823b0105042e078810a9f9308cc1824fc781e2052c0854fc5849a3f0e20686109f83014c1f880829f7f03c4165810a9f7b208c3f94751903a1d427dbc0511f6d3eee11c805103c608727dcc05104763ede10e801901050de6369869f06f13ed623b80829f671c147d8c81f0db918d636487890f221c14380881f0fb613f427f86450bde1b721bcc63506f21bb27d7c3330ca614027d6c25104c93eae368868b0dc13ea618f832101053e9e33d86cb0d2a12247d2cfa50dba207c3828789101a0cb42fc86549f4b17b42f88655065a3e8e40888190f193e860b68f9186da3e427cfc0ef022101de03b84f69f3b1ea42fe870110093e6e24484e3097d3e660b3816b00613df624886d51efa145420a83cc9f2f20bc3c44f958dfa20c27c9c127037d3dc67b885149f231b5c128834f06793e3e7c183309f1b049c26c4f8b8b3e16da7c4c31d05a53e1e36a84910aaa10442864f858daa12442aa84110a293e0e4188f8190461e2a7bfc29906593df620884910a293dee369837b0de13de614d83329eef1b3424584fa9eeb0e6c1f5868707693dce417882c9ee3125c24c80309edf168431882170b9d3db61cf83d29ed714c420183bd0889) (q (ReplayFast.packedGroup 6 0x1b5436986c70cda19ac330860d0c021b5c235896b009e0134028805300d20bec14284f709be14a43ff898f0dea267a4d5c2e304e6224a3ffc8a10ffe26cc4d5894f123a23cc1b186230d26101c124820b0dfd1ffe37a89d1120e24c44af861f04161a6c12484070b863ef43ff48a1916e1bd44504c0781ce045a4b5c08309e21f5436a86d30ac61b542908de28fab1b4c3ea893f927e14ac296852f184124fe49f8c2d0a6e319249fc5390a76306a3eac6d50da61f5463a882d984614f462b47d58daa1b4c13b871198ba14c461342778a6614d460c40a5a07217642f485d103962364300863f12d635741bb86610cb21b04300860d0cda1b1c36986d51a6224fc6db87d504ee036c041812b09e205440a680a5186211ac28e87110ae234ea388c6d50da63224639853918c5029636a80a508d6114c28e8de2814b036c36a86d3017e12142b18085011e025c20c8d8d1a4634fc67c8cb301a205c401a80a5038e3f5438847d59b6e13845798ae115ce2bbc297861b0d261ba44168831105e208c3db87d515a219fc245849f09f60ea42038ab908d62b1213bc6610cb21b046ae86010c1a19b436386d30daa34c449f8c071b6e169c13b8d79196a020c06080df01c211d423f8c9504e635d46c685630362132468083b705c6355264ac0490daa1b4c65d8cc519b6325409d82290ac600cc0d884c9196e0edc66882e31aa2333a65ac0490daa1b4c3368661025613c40a88147029a0bec6948cbb198a330c65b8cdb196a034411482e30ac6113c01a8b9116f233441dd8fd89a531b5436982731aea34a46c68d01018a158c22782e308d60edc6aa4d798cc2196436086d50c16180436b85291af230c423a845f01060f3c0a88147005200b40b781b69af336dc36a84f1010611fc28e8cd904e636226aac0491aea34a46be8d81045204ec01c8d5187ae3f62603c373043d09de33086590d821804306866d0d8e1b4c36a8d31127e35546a88cbf046609dc0638d79180e1bda6bccdb70b361b543638d7918e631ec34985c30fea206441986e90a6a3ee46124d799b6e1b543638d79190a14bc6b79037010611fc7db50378daa1b4c27885631f7311ac7dbc51d1ad536de27a8da78906020a6bcc0c70b361a4c2e187f5103220cc374852f0df2301e41f88090ed20a4a49fc59b009e0134028899b13b2272c14282fb127e186c34988af120626c4105852f180e170a6aec6610cb21b04698860d0c0235e41c9815101c2020c0268051050e332c6ae8273115d34c61ae8da71a62020c0a883929a630d74070839292d7180431f88d91a620c4c6d3835d0c1a18044b5828701b63ea24b5c6d30dae25ac6db8be506ca2aba6dbc36106be2bca4b5c6d30dae2d2c4b58b949b4f0d74369866d0cc21b5c027805113b224b417f8361120534c681c86bb0c0217642f481cb0b4e2364306831d06420c4c6988fa91f96013401089cb12060a1410188af04ca082c1c28d5c9a63180431f860d01be038424180db04d2099c1c282d91af20a0c6d88d5d1a62332c2bb827315cd368e14c829b15f91dee40c877a9acf1a046acc819102219523b7c8230edd34b640b87cc8e2f206c38b4ce98f9a31de40b874c98631b543698c1d18fa30dc29b8c6e983b307481f8c5a983b14e429e8c24980f3fcc37448f986c623e24dfd0290f1d26e61af8b948f8f1a6425f87c70b81268e40e871093270d844b5c363153524fe01185a708f616042388587128a0ecc4ac8971075214ec7ac48f9841635720e5c6011b6a236430081cb0bd218f246cc6610c0219642f3863b114b0fe435e41cb932624fc0e5860d0c021b5c31f863d0bb21aec4df88a5180e0c7446c8fa912420d1c46b48d992460d1c46c48a58c1a18046d3831313463edc6ac896b009a26e447c8285041622924b5cda71f523f3c0208ce91b4612744b549a38da6038424183911a5a268c2bb8c82937f18344de89bf0106301e06f8268932b03840414993839624fc32c86610d7e17a42f386010c7e26544c981c1072926564de89bf010603841ca493f83960c8433086590d8205441ca41cb8daa1b4c33086591b6e31dc49f86bf0d8217640e58c0709ea13c40a88995183a1bd46388c5f0a7234fc69d856308d6147260ec6610cb21b040a886d3191a359c1ae8392980f072c49f8db718ee180431f89938cb2198435f85e70bd21b0436a899301c2120c23f851d1a75268e37a89a293271b54369900313261bd44e284eb0b1a160469f84711839072e0e086590cc224fc35f85d90bce17a43608db718ee0d0c36986c70dae072c5ef8c8d132a0e4c1ae8d67200611d423f8c31180e187430b837706e62bb45c7824905361a6c10584410659359e36b86d317be0d0c36384f118d2313c24486990cf63e9414c835716652656300863e8397070432c86610d7e17642f385e90d820d0c36a86010dea18fc1c9835d0396268c275858108e2161c2418993183a378a4c9c9951326020a60ec5390a7630724d1c35d0daa1b1c36b8bd318fe268c4d28c710c361a4c041847508fe30a45ff853b080e185c374883110461ffc1bb824915c9072e27086d50d8e1b5c27a84f117a631fc4d08c7118be311430d86930a72122433d86e91f4a1f6c416829902ba072c4178cd58f6e128a4e2c9a3134a020a49fcdb718ee40e412185e70bb21aec19090450daa) (ReplayFast.packedGroup 6 0x1454360845f133a13844ae848f127e072a475ccc511d6242c49748e18c2619f46628ccf0d9224044708ccf11d6242e48d831311bb07641c947898f16333c66d86c9008216dc032801900e60d743c482db04323344485888f11ae22fc46e859b0c26092414d832d04161a6c30f878f0882202c48788c692171e2c66d890b0f11243e3fb862b1ff2170a485c06500e6006416d821919a20d7466786c9008216dc48588a3124226dc65b859d04161a6c30f878f11e6202c2e887f70b85242e14b867d06ba333c364803b007e184c485889504ce22b612388ac9217184c33e806500e6006416d821919a20d7466786c9007600fc1bd86ff920223cc13385d1048e181431f89a908f611c447086230d2e2494485890f0416100c37f49a98c461a5c2cd86c9123632dc3c786f5101626a43fb8ce98416170a48dc6f51235336e01d803f068609b245dc1371fb11e263c4837311751e261ae8ccf0d9201042db867d06e61e22263c65d098e1b023c4c8eb11ee224465b86130f11240602085b71202270a667c03f0076333a66cc6790c261b247d84cd18b423252667c25104cd331634f897a9987101c7bb4cbf82ee345265dc03d007e339c6a382b71b1d137631584dc996f09247bf4c958bb21a8447849d58c562726238863e937b176447c47af90161eba4d7c92b1c0205dc75a492b82e205f46fd49018c2619f4364892f116623861248299115b0cb43c4cfb30f111e2e65a8c9511e61764032801900e622b410d878a8feb0abc33a478b91e617644e4861f0ba201042db89bd0b3600f401f87f512021a6c10585c30fe6208c3c589af11c21a2418e82cf05aa0a7c1a182951256261e3678249130d26be01d803f052e099c136824704a20d0c49586cf130f0d7c19647f591e617644e4861f007600fc05286a5062632dc17b82fd0cbe1b0413386050c7e1bb42c689d5135e1a4c3fa81270a66261a65bc03b007e0e1c1364c95992a32d601d803f196709341334c95915a00f401f8c9511c232be18e8357059d325647985d91392187c2e880410b6e26f42cd803b007e099c136824704a20d0c49586cf053223f4480869b04160d7c2e189bf065931de3af878e98af3e8c32a4c238bfe18f2600c62b08e218ea5abc31306d20bda4d5c62b08d618ea4bdc6290dd925ae189895386e60bda47ec31306e60e4a47cc6270c7923ce31e803b007e181413348f18c4e172a46cc55f201d2346316863c91530c4c35286be8b6f167c2db47f5807600fc136834306ae238413386cb048e094449583630dd20a644188f81065918363fa88190f5916de34385df0b6d0296052803b007e183413347eb90161faa300c8e70dea2342052c601014a18fa44cc61b0b811c2e40b870b00c5203e031904103e91e0e3f4881910491cae0a280828e47073467484e68cc31f2432cc81b0e5513a627a80828937208c407865483970ef43e340a58396029481c85d90bd2169c46c86610c1a19643c186c109361c8c010831d0626080c274838504c913a630080510c1a013414286d709d2249c45488fd06be40f2274c66b009e198402984db0c020144306804d050a1b4c36b889911e222dc44b88a111260d8427448f18c020144306804d050a19ac027866100a6136c44c86d30dae254c105890711da23cc1b184e988e236c42748dac9133014436986d7131a245c47888f911391c8e33086591f521b020e4c1c90d8f31dc397451d903a1c8a274c601009a1834142804f096a0ef46808cb719fa09cc44c449b8cc2196446c81cb207202943c186c10cf217642d386d50da61b1c36b80c101c2120c23f83b70a3a37746e18d3b0aee13a424d83a9180230145ce8693063a0c4c5858b5705320d1c1b08fa489d304f427487cd8f9a205c3ffc74d039913a61f084e88fab1d340e747838bb217a42d386d50d761ffc03380c101be038424180db08ea11fc3ea83b70a3a26ac6f18d891b32336469d8caf0466011409d8571010e25ec0e6826f12d61d3410f881705b61e0c18349ab899a26ac2648dce9357012c6e18d0f1b12366466c8caf00720f5c0988233010e3f644bd82db184609bc10f47d58182019c36a86d30ac60f443ea8cb31b3636346e98d3f19b600cc0438233009604ec4bd826f04e626ac6b74c318ed61f8c38f49ab8096087c10d82db005e3f641d983d71b8d25ee148876b0fc61c7c05747ff8d7617642f485d10c1a18043ff84f50b0211c42758db71f82013c0268051050a30c44bd8d011a2632dc6848273088622624bdc04d135633444bd8cda935730c402786610cda014417d86010c1a01341428c5712f6366c4d58d8c92f712f44bd4c57809e1984336805105f61804306804d050a36044d58d9492f71b54369894d131a14ec4bd4c3180a201340278cbf19fa358c6b784bd08862532479c8f30dea241a4b5cd8919b209cc6b547ff8c26166c36a87ff090a14742d383b712d6020c09584f102a2051c0a686d30cda198461886f51b86343c6c48d991a7633d401c80470466034462b82fb18462dc41d38fd89863370c6878d891b3234ec67a80d11862011c62bc23318ae09bc1488767102e1e0c183830905b60adc7dd8d4a98af00e410f821b05b600bc7ec83cf07ae373a618c66d0cc20bec6118b5707522db2611cd6b1a1e0b8c6cc496b8c161804026805300d2117c2ae84f68fff))) (q (ReplayFast.packedGroup 6 0x20d441990290f8a202425f85d11af313843614803880a200a6bac5ad1adf127c6b5c7bf0fd9206e231881a9ac709241a486dd20460cc26aec7af0fb135562c3850c9aa3123c6a5c40509f534fe28b850c9a631b2412483491ff534a620384fa9a47127c68ac7bb0fad344e031876b0525343e248850c996f0ea42d64c078c261b725abc249066918ce34f86330dd51eb63d687c5097d115e301845692570e6c1e74921880a3dda220c62508812386367902e91b31b247d248d78b3e235a44ac06911291f1e2ce87c6917f12046db4899880a3eba3edc6cf0fb520be36a8f7090471a6480e481d80a63df240dc61d1ed520662ce8920902f1b2c47048158d5e22fa263c665098d204e0bf892a901b1b3c65b480b808e301a404c59d11311b4e36988d8900f0a945ab48038d9a40823fec35f1fc51fc60a58fbe86631b3c19845ad8b3616b2084c035021117062ce85c083ef00dc0fb41f5806e07d21d6c03907590eae01c83aa814700cc0514119808e046208bc047022d046e023811a822b011c08a40af808a02ba058c045016102ce02280b2841f0124107420d809208323f4c6cf1ef10f0602583c0877f012c1df45c38b3a170a3dcc8230f711c3e417870e8fcb20bc3f847c1905e1f023acc8090eb11c5640487148ed320243b4471d90121c723dac8090f691e8640487a08027205c009479f902e1ff23abc8170ead1cbe40b872e8e4b205c3924799902e1e7a3bfc7990efd1dde3cc87768e8f1e643a347bf8fca1efa3d4c7e50f511d163f287448fc7202c401477190321dc23ddc8190f751f4640c87e88f2f1e5c3e8476b8fc61daa3cdc81d0f351ce640e87388fbf206c3ef479590361e5232ac8150ca9201640986548e1f203432a45fd900e17f2384c8050bf9018e38780628e0f1c2403146fb8e0e018a009c6fb002509ae1d486150cfe1084050826b03de16ca662c3630c461b2c0ae82491f1d1e4e3c9879910721ba2196c6cf06590cd63678334865f1b3c19743338d9e0cca36ec6c90db91ba636586e889ff1b3427f45038d9a140a27dc6cd09f513f636684fc8a031b3428045af8b3616ba2d8c59b0b6116ce2cd85b2873f014c1cf497b8da63312478c6d312f51fde2d088f08da311ac3fb40a58da20292684c24d20611bc636986f09a031b4c8074cfd84723f6a67cc0511fb933a62cf900099b7014c7eb4ccf8daa3fba65ac6d51fa532be36b8fd0992b00f47e3410b807a042a10cc0510431086e028821a843b014410e422180a208821e7c053079d0f4e02983d2879b014c1e643cb80a60f2a1e8c05307a1270e0298f6c8ddf1b4c37746ed8da61bb2375c6d30dd51bce36986f2843f014410f45118daa1442287c6d50a1d0d0636b83408a2b1b5428a450d8daa1432289c6d50a2502ae01d80aa83db16940f643a38b460e8a088c03d0221043601e810c817f013405f45cf8b42173a4dbc03d1f3d04a60278128821f00f40874113807a044a2dcc59f0b7117362d085cc8b9716842e545c98b421722101c03f04050ece02083b2876301041d843b580820ed21dbc041076d0ce636b833886771b5c19d433d8dae0cf219fc6d7067d16ee2cf85ba8dc71b4437146e18da21b8236fc6d10dbd23de36488f680d700fc03549a98daa407a4cec0511ffd262e0208f749303404c2fe43a1879e168c1d0867492d719d4080809e92bb182412e825b0cea24be24984950061027e3048607013e3fc2490c61b0b85113612680db01be0a147dd8266873f11341cf83cc9237196c33186bc921f013402882849217168410b8c9492031a1c2ef86bc91ef1b343658c7c91e71a8c31585a10bb24092475c05309ad238630f86930dd1235e2d286090406099a463c59b0b3a322a462c6930d2a31aa45fc54f1f190c5618b8314915b22b429a8533183d22b6615853d18c522467b48f030b563d62362c8910d89228e35184d90cba1b0244ac12109e2225244fc6230c362bba44ac6a309ae13641f683a10799224629a852f18491b16615853b18e51b0e36186570d89223e7078e8902fa3b82274c4f309d120460b8817d1bf91fde315840908b50c5618a80828f173a5c0be8e1880d701ac01082028f133a4c70f843b1d1d1bfe2cb81930b1d1806315846b0c7d11be31584750c7d072e31585e708de18ea00cccb5003101d60c68392803300f401f8caf0031006e2ce861f0d3633a200cc0a50f16333c02085b719b61e246628019111e235c45f88e70b36184c33c82490c46006c30040658d4a25aa00dc6c9007600fc13386050c7e11c423d88c7118a100c7fd4019814a1e243c58cdb0cfa331466786c9008216dc01d803f00e60064451892113860a64479826706c6188c4de85d11f9a32dc4db878f0f1a1e4c2ce8693101620643cc87f7102220e42e185c10caa1ba410584b711ee26043528313024e0bf200cc67d198a333c364803b007e184c00d829700322254459826706c222b200ccccf00320d7c1b2892e80330194039801905b6086466886130cfa333c364803b007e1bfa00dccc5007600fc039801b112222cc13386a5062626f43028fcd072618fc17b865f0d82163437a889e8037166c6628ccf0076019400d803f00e601d447088eb06c62414352831311e6099c47e89bd0ba218143078fcd03b2273c17e896b0c3e049c0cc818d032a197c33983cf1316) (q (ReplayFast.packedGroup 6 0x116a6eacdd521c143be19985fb0a0143b62cf85a50482080a875cd15094535d630a83a91ae943a6699849d1a6d439e295848f09f943962bc8dbca1c7167c2d183b480df01bc03c80df11ad438669a85731a6d437e2d085a309920f3a031c27300c537562bb85791ba9214e429885501054376121863ca19700f486550db8cc619c42d085a505f20bec1c0821aa1b3052c08950d79f020cba86accad02fa33ca3ffc70b0ffd434e0a98083047e099a868c0df0909433e2f3863a914b198c32d83fb114936de331865b1b6d43360b581671fe1374611f8202905b1b9449f882c9a2337446ef84b51a21432e07880911fe143263ee902b065d13fe20384fe9f1f1a3c7c74bcb8a7214bc5e044e5977e14cc5e543c187b60e5c24e83c109ca1e843e750c787360ed2860c23b04393c1613c8f048b97080c16c82410b9542de155825b067142ce0a4810e86df1a7c1b750ab81c20e42805c04f009a06fa4f7c16d04bb208412e49e1881a145c288425d82da09741a048218ce6208212ec60f04b60974417437f86fe402c4f990ab13d627844f3837f10a621544f784f309ea42dc32085e90d76020c0ee90b2a16f0dfc4f089e713de13cc42a8853090616347d490b386da0e4a4f7d0b3212627c483e885310aa4314241848108e23ea486189e30d86076c2e885d9072a27bc1a1861d1046428e85186dc93c30dfc4298855216e27cc85589eb09d6431423d847113c2278c20190c0a18b16540ed81dd2186179c32050c39f52020c2f486c2a1831a8c275890113da42cc83e885310aa118424184811f521b0c4f285d1217f0ea484450bd881a143285dc02b040542e631385d90c7516be32081ef0b5d42de353862906dd0dfe85b89f306fe25ea85bd0b70a5215442a489e313d242e41b681d9072142e684989f120fa0d0c4f28cc30e0220a485986dc9f473e8c6a850b7a15627aa85ac641090616042408fa90d8542ce84989f10c26185c4f689e12163177c857c47b0c8142b623d863a9047167441150ab8dea27c4854c351214f1a1437050a5852e1a74387436f86de1bb2851c7e5103d208628a84171041428624884d48fab1c2c3ea5007a00e05b43078340a13f1764454509d82ae426e2068ccea133104422a50978a8634fa84ac9f121271a14317509186b61b8a847c9f3204f18a481344ed83a613b42ca508d8aa242326cdc1d71b3542360ec8594a1171fac3ec50898b5a106c843c7a90fd9420e2a386eaa0fb420c83e89f0a10b1ebc22250838cf62792839c5df20e541f683e868d13b5420618084e10d8141fe14e8674a0fb1a0c4f2507b99d241e60f18218a0ef199c168507584020992839c31d0d851dfe00d820b0ff61dfc17750718bd20064041506f8d6a1ac433a411d8056009408e892ea0db09e4106506b825203ec07c8674a0d3180c218506782120c143c38728a0cb0524086445d8596043a22bc45708b9418e08a800f041941861f883d0a0bf180c219505d87ba1c2a822c29d2089416e35486ee8ec31abc0938761200910963568631042e172a17ec4250c210bd617e866705e9416609c80e7096a046282bc451017d415681488048e4b1c9438d40fd81fa19d2829c5b504054146078810c8fc31c743f0504f812202aa826c6bb0725412e0758161022e1cbc39d50498126037c05550478822156428a50458d4a0bda821c72f022d410624884d8a07f14bc56a4ed5818e031476a503d811a02c281cc0d3019238ba81bc48f0912310a497c92f09b140c6080803092570fac495502f83c207d2812cf8b075e24aa810c14d0225407e128833ca03b138c08390198912128a809c6230dd1403e3b882bea003041c15f4fa58cf63e927e3c6151f8d3ffe20284209ff7041c2534fef8d0a1af27ebc6a51fad0bfe10b82fe9fc715cc20d4de389c2378a7ebc6891fad18be1ad86e0879318bc35583c90b913f7e2fd83349fbb19343744fdb868e2032707c34f1c1d16be2e885ae8d1b1a341ac86e09fb317c41994fd7861a1b027eac5f10db93f4e12682689fa309341434fcd849a18427e3c3a90b653efe203862508950cde19b8674881f103c3084fbd89d63eba6e9c6871ba53ee62fb84fa9f6f174400d47c38f721f0a7d9c08f006137763438ddc8fb705743ed4fb18d423e7a7bfc36b1efd3ebe3518f9e9b8719f46e14fa58c2e1b727d1c6171b013e7e344831d0d813e3e10085b88efb1a6c105801b0efa0bb27c6c59d0d3635627c4c25d06793dfe12b8cae9efb1c3c40f4f79a032071a7bac6891f113dc630782689edb0a6c1974f6b8c6a0cba7b4c23b043d3c0e14f82d28b7708042dd4eb585320cca749c489093d383e12883389c0309446574d3f881a34fa6fec4690a2e164a6e9c6a11ba532be1a68cae9bf70e741d84d8d86d636326f1c5d10d79374e2eb85c90b9a18c46748dd30431377635085d70d7a1afc270831f097e0ee42e485cd19f2374e0f185b887970e6c1e54dcf8c2a138c33f84890752127c20d87a70f79146e28d86de9b8f08f410c4dc386961b726dbc3ef07e21af21d7c3af1f1536c638086549a470ea46914dad880634c26cdc4730b290956143828904aa08726ccc4bf0f8a1f5a6cac14b021d363612b833880c7018c3b58290996f185465b4d239a4624826c4c8311fee24826c0cfdf0db91bee32c86fa8d171a2c7c54d7d8d32) (ReplayFast.packedGroup 6 0x99a3efc20d0eb21cc23d9c0350072129a2a0c5410fbe1eca8d0c59d23411fd6016802f0fe946ee208900c9ad735ac2d951b9a10e3ffa8dbc49f236b1efc32a51b38b3a18743f151b1892219d28d7c543214127862a489e085530aa401851ad8a0217ec19851ab812205ba8d4c15d232543be3e98f9721dd03f607e816ea34f15244f08fb51f31469683d9192a34705c476251a18d3235623aec27b0eba170a0fcc2a103f1467e1fa83b0a33b122c203850083f3093c0fc519b807e00ec13651998eea1d140c4519788061082705ce831c1605f476e505183063b721a9c14b20a10a7e128829f06a60cfa8cac4070a0545de2ce869b041645da8c4c67f075246248c9c48b231d46463f587a704d5463e2028500a31b024c055518b8e1e1f9a8c4d08b0b65461e34385d70b71461676b8e7b02e23b0a17fc6ad05fd460e2458500a303013c02681bc99d333a410d517f8d9a122c24d425d82da152412e500d8c6e403244cc25706fa0d022fec4050bfa1f8c81587d9113141de32b9076a2f702dc22b51358ba21902899c50f0a22126420b80309f6b125c20a850c83f307e40f6447d88fa3ed240ac4eb0922205284bc491212d369e2408da6a0e307641bb8390a0cf16748994e938bce41c2002c04b00092f2e09b906692bb1b5c4ae43a180a60e82272c67b1d25072607581c887832f2c272411d82720f02038c07102391dfe34d877e9a4719fc691404187e601020a1c04f028544b6064912ca26303248985129826644a2865c225219513b62a784ec9b3715446cd4dfd8a8a37f22e3c3f10b8d414e1209052858b08fc162512b8b1a44d287fc411225540be112902e88bb052c22e5045861a4112411c61d10453b560648ed4a073035481c48198d262062405c12d101520263498808900f1a9440347fd8d9e1ff23f8c03d0fe11d8e063829121fe1d8a4efc37f13bd41e611c9078a21b052482850c787d6431a347c0d7221916ee34785ba87970fac1e5439f87da0e7a67ec1e319f9336e1f58cdaa2c718dc05e828a8dc70a8c8b146db8d3e34021d7d17b188a0ebc62586d38c5236d22f5c6a70da50ebe8bf8c490c2e2fb48bd8c450bbe1a1c454860116da30448c08bb506c21a5c21b917f1892185c5f6917b188a1b8c2f585f10db63f9466885df0d0e16dc3c7902b188e190446883af19b61d7c41c8427159a1ba4105827d08863c728c0d17f1892185c5f6917b188a09441a782690bbe16dc2148640a2ff45ec7f58c44a2fb0dec478517b8c26424c624507ba05a0cca371c6e30c26311483d8b6d22f3177c34388a8a0f7184c62282db0bbe1a1c8ba88d120f51b8e624868d06b61b8c7d58c4505b2185413683b317da10ac31f45cf8d5a173a8bbc49b0ef20bb203fc08100fe08640158128a2eb1a1c2dc45c78b8e0f328b9c10d022607f400b51718c0a183c22f516f81be10ac827516d8d760e528b5c02307690ece30282648083010406f84290106008c1d951698ed21d3a8b3c6a309bd459604e809b0c2144fe06f913ea2c70a8401849958c56102430841438286265281dc29b05de40ec19651618d4e23c28afc4030835146e342851a9efb370c14b8f7ca2bb197433286c0898f135c35184c709a9456e2d185a10cde198c26a828987da0f32140c2890c0a0a021b4c5d90d850a9615283691c1d03d60a4810d20a203d42895159868a0cba7aec8ad1911397672e8f6308763d728abc6650cba1af28aac513032614328a9c5571a1d07de38687cf09cd03fe040807d09ed03f607f80fc802300440fb515185fa02aa896c08d2259446606f9118a29f141c29046c78d8e07328a6c3f70769452e1f883cea2930374055439b87360fac1d85147885212120e4c12f0392045a8a2c24301051cce3c38732a287030c0585017838e405c1835141811e035c055513f885202aa89ec2411f8144ee0789124a0bb012c82e4017802e007c041513983ce0aba89bc015003a020a079c0f3021944d61fc80e1090944ce24d87f30b893dbe0878f6f01e50b16162820288e711cc2744d9585923652049c093012a1842898c43f016144be13c80aea25b10ec058479d8076037404143ab87ae0e5c1df83ab0f361e72895c5590a1944a625a8116860b08a418245b58b6a0b6203dc07b00f20ed40178202a24f00a405f5125829a043203bc07b00ed00163d0870d000a0efa3ffc0d10ffd37ae04680ae9027204c6f581751bdd448e32d862ea243025c7f8511f861a374269bccdf027234da88ac12d01ce0452182c2df0609376688a8dc907be3762865c2b9205d33be09e813519dd339e30486710b3e169432d826904ca432c673511d8112028a669c0d5018e334a6a3c3f50769339e169820299c30504077810c8567351c67382b319c1351e15a82b71a8d446e03e81fd0225446621580aaa22f00e401b8d48a22b0f9c1f18dbca217442c0bf817519b9442e67381711a3132868858ca102fa339a885c17f2215444e0e190f4a223007403380aaa21f0b2c6e8510d811e02fa885c181192d437e1f790dea2131cc408b51079a6605c468e5105893a33da675cceb093a36aa881c149022544060788110a1ff1c5c0574dd18b3e16946e850fd9f2e1db287dc025015543e622883cca1ef04bc08b50f581a2344a879c04b008e341a878c6630cde16842d184db09b2113c1e650e1816e)))) (q (q (ReplayFast.packedGroup 6 0x2f167c086fd1faa0cc25dcc65722f92eb63168fc2973f103428a4b49806a00e42544aad86161d6a493cbdd1a462e82492c5df0c811abe23184031b9d18ce49087d90f4e10141d486151fc6348a317c92121163f1a2b0c3ef079d13ce74986be876f0fec8a2425984b21a14317825885bb1584319425997c20b745ea825906f70dec4bd43838706416a16ec2dd204e2f8a16ecbb905ba2f340ec83b7173e493455689d5175a1abc5e2869509123e541b288fd16910ede3578bc505ba2f3429c8bb90d2a076433d8fa3068641c455686231b120d741b2838f06262d2216ecbb90cf61abc5e284890d2a1b2449289270a92076491a8b9f0c2e13cc7ac859508e212042418bad1f52430c29e84030d8601f42ef8bdb076e23f41d49265215a2d2410f8f3505ba3c6a7acc4e10b0e19042e885df1aea2f6a279c549246a2e7c5dc86af178a3ed42c8925b09e62eb41d8853d0b6e3d641d48bdaa1d7047c18882f8a01b152469f500586ca3e52357c6a3200a1abc5ea854f124a249c0ec84eb0d7a1b042ca85e90642369a802c6af17aa153c49289270cba13ac26a84d9024243141f6848321851abe357909317c13e4e8ec8107091643aa357c6f50bd62f8a31bc4712189096637a8be2842b0764238859484230a5c341849a8137049c357855d0c6e02f41c08f93037a403412c821504221d84497809b050d1d860a8808307de0fe422b4259870215743b0900522c60f1412c82a6a01b02f431b80e1201900ae013802b02dd418e397875720c5487604380aea41b32dc1d491b8a3ef48343ba51bb891e14dc69444ff82ba14b427f43ad87c60eb2828c17d20a13f0e36a8fc280e301a4038515f8d2a49027e3c67f1f8d410634991f68a87150c8204cb78cfe32da162c5592375079e0f382c49efb19f47be513f863244fa7b6d0231ed942b61d4901111a211842e8915f210e32da841cadb15de0ef456245198a3242423c5c78b1df10bb614d82ed130d417e2a385190dbe488432b860321053ee62a98d00890b0dec90e443587f21212219c48b1f721b742f685ef1ab21f5c7bb440b88f610cc21a905f08164534856526f869249b61af91be8bf31f5c3ee8d59205617e4199526b88d6115289fc241059d43d61f190f4a0eb0d5c2dd820120ea0ecc1368253227e18fa934c3a924d13e762018f9ca4d3118c8af526786be2a22932c59b0c2a35643d291b70752138420d84610b29261e14d8986a4c709241965261849e0862281cf811fee140a288c5270a2128e630b86131471103e315840ea2b3012402382ee9fbf05748ac45039fbe140a8e1c6172385497e2cd861524bb1b3c31182490fc5496e23885510b2536266c486e89f2b491c29d8f94a4b30b649018fbaa4af013c0908da6a09309b41d98265209218fa92ac0bd06ee18dc7e8525386ee2372928c24d0c5a0a0a927d02b10721e44380848f0a721ba42f98502a49b11ec808524b86ee0a0a8c7c15d231d49260ec85492469435e0ab90d6851f089c14752478c4214ec3745245875211848af524383b2164a920c6210a7a1ba291fc4710a8a164a2edc6230bb548f61bb81b8a46b145c91a523b849a0a1291cc6030c7948de1a28a868bb7188456245c98b3a415400d43c38bb61aac31383c30b9148d623d8592a36f166c1d491b6a46706dc0dc83770d1d48c60a08128a31732dc244918aa45f0924913522d8c26489a910d2210dbd175631386ab0baa1722915c6150fc548a62308448857f041c1a282bea44f0cb4811d0230db9480e3139202a2ff166c8bf5225820e3a5a911c04f009a06d2807d00f1049488632e850ca1bb08fc1d990dc85db082c3c6877b05d9487e2e888d0a42f20cc374425580f202d412a4fb9904a207c6ac87d31f7132d62488515242e32d290ec55b0de1486e7c086fd1faa0cb290cc7fd137e006a90bc40d0a4d48561a491bea4270a0411e8254a4230fec242520184924802907c62b0c7d401e11e821e904305b42ab8821200d48363df84a2a29302448a4520b85320b0a3adc3730eb54036806860f050d4826056828aa40f0a7418582f6a40b096414546d18da2149a901c5d50c79480631284030e0947fe18583570719470620391c0a3fb1b742f79182a3f71814134444788c2111a8fcc673054e105428a51f78c3617128fac30b071d47ce124833285531abc24881270aae1362153c2a7055147c60b691ee8a2310442ac8510a3df155c65a42c7858e19d27c9c3811f2547b63808920a3d7082c2e251e98a76330a8efc6cf1f02477a3fbc6ad0fed479e31191e69f8b1b543168fc49f2b3e54694517fa2fe20c28f3c62115853f363168fcca3cb0fc426b48e182ba23828f1c80d15cd478632d86e091e31aa41c188f0a3bf473c24d51dd88d6102421851658c2e2ffa37dc6fb022d03f68b280fc9bf3060c6fc51db87ea0eda7cecf9d22bd47662968cc29a47122c69151d783c6099a8eac7771055474e3038674a37f0a6c33d91be93c305b44f051a78a2e469a280c15d0a011b8e3718674a3a319ec36484892341473e2fc8651065946fe24491bea08313ac3519040a39b12c46ac43ad8b560eb28e5c1771c0547261d4915e91cf041c4734ceb99d636ba8e3c6a10b91471629b8cc2a387100c3f14dad8c2e18946d651c18c4a1f8a8dfc69d11b146b67cb87d3091605748d651bd8c1e) (q (ReplayFast.packedGroup 6 0x40a400d8c8d2246324433c922c9a4b198c32d806f0d7e1b041fe8249053616842d2895304de08842cf86e1072a0e340a8819b03aa067c6ad820b191a324453f86791a49356e2ff8607217a32f46b6803f227a09046b0845f0106110c4af4d2f869229fa692c61324b5346e1af8ce384b2082c558406f80de308a1f1c3e307d236fa664c5a10b4a43024e8c5a10b460f3c2aa83cc913305a444c49cfa1d2337a4bac2c921b105a60b281691fe1248e33f905e9167346c6c24887a4ce2c22037c5e700de1aec2d089530b4a090c10e85ff0c7e27544918cc9110e254c2d0804f120e274445b90f1041626346b28cfb096a3582443c31d1992179c03785ff0c7e120c2d089530b4a090c10e8fcf1f5224144e788b312ea082c4438ce2999301bc2ff863f090616844a985a504860874304865b121e0a0c1908385224101be89985ff00de18242d089530b4a090c10e828280df1aec2d089530b4a090c10e865b22660c741908d5b1baa0fec692806f23ea36bc6bb857704e634bc9228cc880df22cc03751f586421aec32d827904e247d466092458716038402691218dc23a4a692c5a1063a43b435d89530b4a090c10e8609224234926adc9530ce216846438ae91716082c6ad835f1c1e2f628facd270aee3612899c609063a0e1487682649a4b35942bb8d249bab0c7487686bb0c123754890c38b04c901be45b806f2185254e1898c230cc619c44a9837307260bdc473899c92a7308c3318671047a254a65fccbf19bb05f40b98cdca1b717fc31d50bd8c12099282fc6130f0532fe65f8cdea01f19e46b14d43845e08cc6a14feb8bfe18fa7adc6630cb61b0278fc35707293ac611980d10525396e2d085a3099e0f3a22dc5d1184502ee05d845a857b0a641a382bc9a470a643874d1b99ca12746bd499d847a2672491c5a10b464912473c5ff0c120e0447390da923303dc89048e7832a0a1a223c62d088d221e4738886922b24542bc85771ec1245677a85731de124462758fee921b2ce4540810718a92306302863c8d170fe432045cf87f2346a262c6b90989173681488188a33403c36e44698bce17a4041445788d2230448e85cf00a6008c026806d09c213ac28d8457122a245c48683b11222173428c89191242348c3ec892320521a2c2e885d7104609622e6c53d0a6e24c482f891888af1a1422b85870dbd11a6460891d09d6013402985cf1182247475884691222173448c891723761f5c3dd848f0a6e24b402884e1122a19ec2518e5b077a334412c4e5b918224742e78053003e00747af85891dda21840b781711d95173648b8f1f009a014c2e788c1123a3ac423489110a2e24542e68259077a3d7c72d843f1eb53c7e75888c108f62472234c46908ad3ac648688c1123a173c02980510046013403684dd1222409c49884eb19a224541d8891704b216dc29e83bd12460ea47a948c1918224c437a909312593abe24890bc9183173c36d480180da01a427b45cf9d5e248c46089110812243446089110b9e14a4034806d09c213dc48a85551a462462204c62b00a60134204880091832304757c5cf123a3abc7f5892c9d5f1bd4369893091832304496837b0b9e2474711c6f51261230649185cf123a01a403684e109ee24542ab867f1232476424587d70f76128c43081070d1a23022e7c5cf0aa224422e7c57b0b0214a4029805109c2388c2a9854f0a9224c448b89190d2a123c6948f950fae1f1425f83bd04b2173c21d8f1f05d609e44768ee9112d173e0298051009a38ec17588ed0c4e173a711c053009a013c7578eb10876388a2e6c91700a6014401184e109121a842e685d10bae248c8a691f50cfe35d44864f999f6a3e6489951c78bb2471a223cd090c7e02b422352878fe63fdc8dd528582a613da89ec03f22794a0e027805309bd4a061028806a4ff0ea4745524f8752493a904c205241109ee30f827a9fb33f646e1527d86c246fa927c1071d1543ae1b990ea8ddf082c12484408a9b15343774d5d880e46ec6ae844a8a0714e4247924f0a060cd4418927b8bea1ba293cc78f0c8e498a8cac48f2329474e1f683ce9d6b0a6433e92268dc706541c946518d3249da327c6890daa181c20b86e28c931b548e985148c871a4c37442ed8d360bb22f7c34502ba3ad2211c64f0c86192432888d8883b108c2f7841c98ef185433c86dc85570dcc1c6427b86be261c1058c7704f5096e155825b068149de30e8fe8a4eb10541d152738d06041c16152718c2e370a935c091006146c636a91b08f27194c32583630f262d5a934c689007e00f416a4711927e1c42556c29d155946b61a491ac98af166c62b5265881249aa92dc349244d49161f883cca0b7185482d8cb6a4831b3c900522188f647d62068517085d47061b690b6a37314c452551638c2a49128a2c3ed0b2907160e28184a1ff10347cc8ccea15b0dcc8fa50878c42188c550442595b610945bc505ba10e49a280cc4e320313f8e7928e4904e63c2a7eec25104d13f5628a857f0a253cd623086408b5f16bc79a4f9d849247027b6cd811985315e1d4861518ad3c6e2448f1a9eb3122c1d484a69e6b0ecc31f4f1b89c6127a6e7c6cb0c42100c3f1878f106a3f741964c5788c63e725f1c52721fd2f861d491b91f8d2f6e1a483611ed92f56365829b18ae3f923c1ccb70f061b725e6c36d1c01) (ReplayFast.packedGroup 6 0x784682812d09e6089438382910b3236f2148c1e11a0a039c148872d07f20fb46df91291b750a466af81e11a0a04b4279803500921cb411287070cc619c433485a10cb60bc46df90f1074236ec148905885e3357c0f08d05025a13cc01a80490e5a0894383815305e212ac2358dc50b0213da178c0e7025a0464148c2eb1b560a446bd42259a0a16842d183d5044a0b8435d8dc907ba36ec1e784ab10150b861ea86630ce219a42d0865b1b7e0f6c87882e0844b0bc46de41e19af607846d58225052303441dd42259abe089c112876505210eee1c48d32844b07846d58d5f1af609cc11242f187ca376435d8dbe83c307841ae82f102b633341dd80130dce06bc6e243bb8cc617fc37642f19abe35ec11385ff06ba1d9433186ed00261b9c6e281af199a031c14841e19abe198c2ff83bb05e236ac0f081fc8b5b37146d586630bfe07c20f0c4f305e236ac16d8755223e35240f0906d035e33322ccc0d51af513ce1138d7a87770b6c39683ba88d712ac2d085a3096612f46df85611b75116e17982db07774454682422b809208ac38343998092011c6af82f31a09027e666809f243a1c940844225835a3332107c3d507c60f740c3ce5b1b75027e66680c3014201142d085a5001e061c04f81a3035606446828dc51a66039c0978ced051e1c6c3ab820f1abe08841378224851f021c2d085a32262450c6de843708860a246dd420f80661d4c107828f1b21083e39786630ce219a42d0865b04520b8c107870b02360f5425583bb05c30e846dd409f81ca347407480eb19da341401e804f013d0a3e3f88c951a920ac4817420d84520b8c1064225999a030c90e871f0ed616842d2821d04460a346bd41878bfe18241438ccd1b56056c04380c3030e1c6c3ab800f0b4216941108d5f051e341407580e705d63474676820d045208946c887f11a910a3e07280a1009e0a3c68e809f01d200f4676428f9b56198c2ff81a503fb37140f8c6f30dce004a0adc5a10b4a09bc13c815a830f16842d280af225e09bc0adc2211abd056606280d1198105062ff8141133a18f20a0c6630cb601bc35f8169047a0dc4473839280df0c4c664401389e605041ae806f12a619c42d085a51c1e11ac11080131562338c6a982e10dc633ea009c14103fa0d743388e0f09e611ac443859f195e254c037835f08b616842d28221120a43b444c81f122462bcc1a3861315e21a6c45a88b10d9e1a04304859904ce02844f9839303821b747be882710521fac3a285ad030e062c1cc815902b60adc0098d531ae61d9c1474caf97be0d7c57641fd86ae11ac2d085a512a608840a084f3195e0b7c1708cfb009e1b8c0fe8d568dc7353c0a0835d00de09d43718cbc995f16844a9846b0b4a08840378d530c1205041ae8caf09e6346c89183571ab6363a482cd9d05be35c244ccd451a9a0b7c0b48d408f07198c32d86bf0d82053423444f382820d7403785ff072618fc03786630cb61b040a886bf12a6241448380e108d111ae0a0835d12a617fc304828302d218f20a0d12302821e0c1a1806f0cc6196c36086bf12a616845c9859f171e17fc5ca86130cf218fc2798b5d214611aa279c9530cc6196c03786bf0b3e2e3c5ca86790c261744279446b8ba2241c235847f16d63a4c41184f116f51e0e331865b00de1afc3608953120e1b841ca81510ec717fc31f80e11d2513ce3c18b708497092c02885ff0c120df481a824b8ce222620a0c14112a60ddc90f824a812f00f42d285a3012e03c4018424b8bfe182414181691b710506279814106ae2a2414b89f3069e2ac48918af30b3e2bb430986790b422bc434d834300de198c303866f0ce2168c32d925b0dba486c2fa85fb0496207c3d587f31f2e3f7c1978ae302ae411c6678649158e0f4c56e8529077a3fa46c98d7f089608a43b1428588d2308a0b4c5a10b4a08f410e414189e634946978d9f028219c4304833f00de363c6b08285197605a2142c06f050a19c46c68a88850b19c4304833f1b1e35849348168828301bc6c78d6112a6198c2ff866f0c1219c42d0865b1aca340c0a0926905a20b4c7dd80ef0346065c0d681b11fe234643248d2b198e021409d80c5050a02bc5588ae30e2e05743a481c6828305041bb8a889acb01bc6c789530cc616842d2865b05c6355c10e82b3847a1afa0a0c9530b4216940a08d5706ee08820a0c06f1b1e0c0c158859f0b4a0b8c6818da51aca01f40a0820305653696158806f1b1e167c2d085a50b4603bc15990ed040636a404085bf1b4a04941e74d658346065c0d68d191a56331c0628deb0e2e1d240e3810f2215358602780511ac134be69784f30ce247846b28d8d1aef35b459c8b090692282a6b6cd6d06960d145f24d6d95020d1c5184d6595e62a241a589f29a5f13cc03786710cb60b4469781fc99cf17fc304924a83fb254c2d0865b00de19c41688fbb0bfe182489181fd19ce0cfc9258d5b95e62ac41a489f29a5f254c2d08fbb0bfe18240268285116d34962d091e1192213cc5788d2506ee367a692c5a10ce23634697825889e713cc1b68d5a89e7349427983430b4201bc12c859f17be198c32d86bf0ba2006c3f986fd180e448c5f24c078cf2301a279c93100de198c32d86e1072a07440ea84f29ac3340c1718d569ab719c47074d2588b6092414d85a10b3e34941a192630f1e))) (q (ReplayFast.packedGroup 6 0xd5c6d040f5800e33b40e48d3301ca181c07a41c99b8236f4072800f000e33b42838d1d02ea368487281c91b7e437c67090211b7643cc6828975059a0f640978d91222e35ec6a187fe8393001c67686630cb613841f286c112360b240e389b71a09071e09e80eb030e139c33090f6830f16842d184ab096a452c6dd41698856149a08cc00719c233b2084c13105c6083418387590f0903960728dc0801f37046e2800719da003c08c913b02110466338865b0cc619bc324800f1b8a001c67681190ae234ca084c5691b7d003e6e2800f021236fc0c3800719da198c33786710cb6039427c864922de329404b81691999025e0268096830f12ac257815b1b7505a66e285a10b4605a48ad8c1b07a6110c6dd41699b8a10dc14787e10a7d056e2d085a323a50426007800719da198c33786710cb644ec32481091a660466881868d0a4104260038ced023232940a683f909ee12ac89d8d1d0212032c0e4809e823310ac28f410982e6147c2158ca4801f003c6de8dc5000e33b4331866f0ce2196c2b38dbf22760422007c00719da003c6998119221a347208cc6630cde19c432d81570213192407240e981d611ac08b40e5a2461482007c00719da003c05dc12f013f3384682406b93464472007cdc51b7a034c0038ced039a1d243a686591a5a003c6df912500c7001c67680e501de341423590f6801f36f46e2800719da0f94273846b001e03bc682400f9b8a001c676803d0bfe181c2d085a3095611ac2578d051b76013c1e980bb1fe1001e007800700c6441c0358ca51b82021e8b78fea80c707640748dab00d6329404f8d7b010e364409b86630ce2042416d82f705f23f2403181950f0234746668717018e09d46f5410981d201ac652803b010e040c2ff866f0c1219c42d085a50b460424028806304420a1c0478195206104266bd80871b2203a46d5806b194a027c09b81030ce2196c6af8ce704e20b7c1828a9515061e0416983590f2a2a6c37a836681d3003c00381911a3a05e41c38da080d7003c003817d030634cc6d08387001e001c0bb8d1d02fa34cc33185ff03f9018e33185ff0c1219c42d085a50322063c0c6828705f20882007c08705e23642003c06b1b7a021c6c88137000e34140738063194a027c0848599001d027e0438d91056e0ad46a482631b41018e0038d0501ce011c0358dbd010e364409b8035019e003c08482b1056e35248768d7b1bb2344a007c0e7008e36f40438d91026e00d42d085a30e421c9c32c870d07aa37641ec8dbb079e12ac08c82db05c605a46af400780d636f40438d91026e00d404f815b0e4e061c0038ccd008a1c1c3a8800f03c2352201fc5a50b4600ec935400f80d636f40c38035013e021c6c88137000e333402287071346056c393804f0b4a168c01f800f05620424072800901d200c468e809101463292007c0871af601146c88137006a167c16c80631abd001e0358dbd030e056c393809f009e021c6c88137006a167c6bd80071a9200fc48c8d1d01d2042415882b505b243b46d08d5f1b92098c1158ca513460892003c15b0e4e01ac6de8187013e021c6c88137006a0adc0848007001e203a0c3c0c901a633340ca8d3282b701ac6de8599006a01ac6de809f010e364409b870d0092357c00380871b22167c0ad82d91a920adc42c415b820619c42d0865b05620b545e582db1f75027e1ea83e507b2061c6df406b813e347407480871b2204dc03582b102121ca43c381030ce2196c16a82d305e216845e582db1f76357c1828dab038e0e1c699406b813e347407480871b2204dc03581090e521e1c178830880d7027c68e80871b220bc409b8103006a198c33786710cd2167c2d085a50b46196c15b82b51a92368401f820321da01ac16c82631af602046e48d5f194a0334024911d0e261c2c82e820f1b7643e44b5409f810e364404f82b1056e35248768c22813f071c6998291194a07d40438d91026e198c3388351199a06440c682f91b56056c04f4351838e063c69941f58186063c66641c7838e03446bd41c7810e364409b81f5038d0bc61198d7a83eb021c6c881370e9a1d3c80a876903ea35246bd823305e20ac418442f1810e36446bd8233026e00d42cf85a10b4a168c87682d9040637246af808120ba0a346dd8273079a114466641f58e961d4428e8137045e078615b8109001e07d20a1c35721d9021e0f089a31fd635ec1cc8d3305e2034404381430cb6308c12183fb07420c8437083510dbe44dc00b838502de141c2d643a18bfe18242d083fb00320c4c7d4806f121e21fc42d8d5f04162152043c0df01b63294666808701450e660a186630bfe0e240fecdab032607f2178c1431fd605f46528291a2de37020a1c1e1134634740a18ca502ee35ec112c0cd2239050e68e80e90522078428e81431a66441c09a8109056237446a4822505e208b46bd42259fd616842d183d500be0e6435d8dc9041e0f741128dbb0e620f3438e843708a240f4666439981be00ec6df83e305c20f6c6e481451b76090c7e0429180920e646648d5e8287050c14880e903c214740bc810905620ae46e88d488287053c7f580df007607843a88139025a36fc68283f91f96050c6af823f1a920e2c8658da085e335ec01a8d33026a03448838f7885230e2c6d041e18e5a078422d8cc883c31cb401a8d5f0092) (q (ReplayFast.packedGroup 6 0x18da069c4eb10c2217c064854f21890326309886110be118423d8481090628847d480c8812f1a1c5168685145e184c512886110be19dc32e86570a52025c51384eb09aa43141f6846108f611c42418fa91442288c064c6c3075203d204bc5290a7a288c23881d90b2a1ad4320407386ea153202ec615217d00f62938b9f0a4100ee01d8f5708763d4a01dc443087e3d4200ac42b2246149a007c01500ba00f4007858b08f6450404b400f80ba003c0a8803d07f2034c331866f09ee025c1128276801f0174069800f019200f400a80c1012e1824132803b03c245040a4911b22e607d467384670d1d003e01e807302b6034c003805d002a03c46c38ddb1b9a031c0748cd722821064080849d001e33ca080c007187630e41d5852d033a3782078c66f0c0e4552069d123007a05a400a40c9807a017400a91230192162c0b440c980ba005401d8609071609948878101012f361c0638cd680bf198c2ff86eb0026001c1d28ceb0dce44146ef403d807a017400a803b0202017a01ec01500ba00f407880c1004a448c3038007074a02ac21785ff00be40cc331866f0ce2196c290819d0c9100f601e805f99a633040648d8280bb0054047805d007a32e40638d2680bb01740478015004a446469c405d811e34d406a8d26807b00ec2d285a30079005602f80cd030e0054069807302b635fc67f80cd1b0a12d40038397018633040478d270cc617fc33786710cb6058c04b8d1701d606740cd805d0382362a0b1c0cd018633040478d27000e0e9467288b3149a05dc0c78d1680e7198c337816309b5005602f80cf002a03346c1401580be033406180c103e20544660804d04560a140e48073002a07d467380be84ef067426f422b80be03340618cc1044a07c40a883f9030e198c337845309be13da0f8c05f019a023c693418780be034c06680c3011e349c33185ff0b0a162c37580131bc21b9c6d9819b19ad034e02f80cd019e360a02fc05f194e023c64e80d321be067464980c91952056c0b1c3ed21e1034e1158cb1011e327433185ff033607c4651405f9932198c33783b900be325c07380d30a52137c0b184bd0a52001c1cb83b9011e327433185ff0cde19c432d805d030e324c0cd818f03831bcc32481c10025058e25e8c9701ce001c1cb808f193a017421c8ca90b1632b2069c08f193a32c4069819d1925017e64c808f193a052402f84ab097a12d46588cab0b0609dc64980c902c632a202fc007072e326402f8ca90192324c04b8c9b01d609fc658843900b909fe0648c9304ef023c0ce8c9c80bf017c115cc9301a7031c64f405f811e327400383970772326433185ff0cde19c432d8097193603ac02e819d1962137c3248cad0b160704009819b0de5017602e805f01a5089622881fc843b1a5c14d850283fb16842d1828881a7034c08b4159872e0efa08ac7df0229034e39887a1077d023e06880d302b207f46c1808f2232361a107c3dd0e19083668f817119e5073e0e78207a2d20a320fec0d10196327a0fac6630ce216842d2821b043a09fc17c41e18c1209a4080c5a50b46013404780310cde19c40ca818f020107262ff81c78d7618f20e0c4370a6a20b20c3cca7088632c208cc19f0dd903a66ed84b51a19039624484a6817709dc416409f9a22018e03184af0966341a031cdcb097a342a01fc04f01ee00fa003c00700c60fcc8714063800e438c1fb90da800f001c6e0400f86ae440a003c00719da338404f8d1d001e018c69985891b7e162c2bf8dc51a0a04cc07487350f2e071a04fc0631a66001c8868cec80c7001c67680631a3a44ec6df809f07ca36f467082e0813f001c67680631a3a44ec04b8ccd013e070400780e51b7a15f48b78dc5194a0a3c38d8d2d19c202ea072c00719da018c68e913b013e11840038ced012e33340628dbf0bfe04646828187000e33b404b8ccd038e1f2407286590006045a072c0450b4216943e487cf0e2e1964386811b022e088c16d8009043a02bc1038d5e80c7027c00780630afa15ec6de80d301ca071e6df8dbd07ca003c2b2800719da17fc2738ce11a0a061e0c3863a81cb003c2b287cc80c7001c6768ce11b8a018c04f81c11a0a03a439a879701773714682846b1b7e003c2b2859505c2139a031c09f001e15940038ced0b0e44946de806301a61b1a04fc007017633b2042c6630cde013c02984da807b01347d9400f801e001c67685a10b46039427c803d1b82141c68e80851a66052404f8559033a06641e98ccd1a0a36ec04680eb02c21cec39e872f0e3a44a48968dbf1b7a058e1fc84f6813f003c2ab80e4810b001c6768085013d03d620185d12111021607a8dbf027a003c0728dc10a0e347401e84f90aae058c4e88dbb096a29748258575010a02246de91191949058e45283d501ea36fc00780e51b82141c68e85a10b4636f42ba81c70ab20f4c1ff40f5801e03940038ced029a155c27b83f90bfe433a01ecdc101ca003c0038ced0cc6196c2838d1d007a449407a8d3302ea36846ca86c081eb44943318f9f216500f600780e50a0e347407a800719da00f400f8025223232940b9817b1a663684070838b0f0503d607284f9001e001c67685a10b4636f40e48d3301ea141c68e81990ab206740cf85571a0a0f4c6668dab01d636ec046912d0e361c6439787392252058c6df83272042) (ReplayFast.packedGroup 6 0x12dc2524547806e00d4180831d0e62237a160c6cb0fde1ddc3f387e51ee61fac2ce820b06ca006c82088170ba20b04361831d11bd119e8498033006e25bc2508fc70cfe26643f387ed0fca1efc214846713a6151c1c1446786261b0c2e886a50d82197c30d85c3040a0192214c039006a138427584a509122612172c4552126119c4a1924d08510b061dc8037006a1a0414b8805058212dc180898509d6131a16fc037006a0b941b082df12523dfc46f8681058110a645584290aa6274c294884f0a9e15444c289570cd216c441146699fda20cc39644298852169e81389d28853213c214898509d6166623d86de885322ac2d389990a721cb441a902903b219a4214837311fe082c00d85990ba226ac4ab4429806600e47088f47085a10a42c9472d902e19a61b1836512520a9447f45a7a12e261423b89d313c207642a489291bfa169c1b1915f12ad16c62e886688b4f20cc3dd88350fd600dc01c80351a7e25bc32e84870cca19fc2528de30b6111de2a386da88cf00e401a86130cf21c843f687bf0e5a119c392847709c213ac2528487091240344bc44778c2619e439087ed0f7e1f4441287330e4a169c23b81d90b2d1cce3928039006a145c36e80e510de0d2c4bc8fbd1199169e2d3847b0b2e07740ed86c7004621241da92208e630a5c160446790d2184c39087d1104a19e436e83430692370c464831d12260a7c233910d07291cb630987210fa220943f687bf0cf224cc01c803501ca24d47de88631b86230a395c34320e11ca601b8035068e482a22ac4552126271a393c03700721a042d9472589161eca38ec7bb0ee21ecc32982c288ab11544d386f506f6273222ac71d08a915560198039232d11562aa84548de70d9c2ef81ff0c82183437083210d8515563098617136a42c44a044558aaa209c40f87eb1ee63e5c39089b508aa255442686d30bbe27348bc88d111f6229c4c3869706ca09648af924706da260c37989968aab1b7433d896c88ab00cc01c86011282185c22a8997080a10843d287a70fa2209c3908555136a269c2ddc5df1801115622a896c8aab1c7460386f5136a1b4c4e64455882218044a086170e3a18ac0198037007200d433d86dd104e20943f587a70f761dc42d9841d094e03944da84610ca6260c161855511b611541cd85ba8e3b1c7443e4721806e00e438fc6790b651c761a5834911b62f3412c42858d320ef430e8537080e123c3d68444826704cc09c8e608033006414245cf8032173a125c019049511a600c84688c9f0064327471980323e62389c01921fd026e00c809a8e2300643b0440f8032103a386c01924ad1c2e00c89ee854f006415346f380322082376c01923f11b8e00c91a684bb006412e447d803211f2370c0191b4d11ce00c84728dbf006486246c78032430a353c01921991a1600c90d28cd3006485a4661803224ba31dc01912b918de00c88d6862b006418a44e9803213a2306c019117d17f600c882e8b9300647e545b580323f02018c0190061020e00c80828b5f082c2cc45ad89d61a8c2a190a10346065c8a2881c8b3319442a6cff322bd10ce10f8f69047a1b0a1e7c49709220f4a148c6c9086508c61e79078802308c4008422985320a42084c2290211152e29b8d5c8a8b0d1c75a45038d2a140a29fc6152391147e2b287108a3b1b347ce450b8cf63db2039c6a700e50af633e82bc89fb188c3c944f38cfe3d62254c6152419128630a8be085db0d7c17642bf8d060afa235c615231105661eb815888cf1a2478142d18d120b4216bc68905ad0b4e34482d288bb1a24829445b829605343614453869e3eb2228c67f236d10fe3648f7c88731b248e142bf85320afa096c6832001039e34485b4801b04b407384bd001a44221ffc68320390f8e1d48f5487b7014c027849122cd0f66490908b196d0f3e1038fba85ab1a2416a43bf8bba23e21dbc0191f5102c600c83b6801b1c743d080b1001a0efa165c23f059642ec22e43078b82183422240d3829a034a08dc22905c60c1c399811a877709d41398f16875b390c71d82711ca10eae7e8828119fa0eca1d0c029005a05ba06dc0db20ad0e6609981311e710e5e2548645094107960f2820286cf177c8ba43518032013c39543058cf636048c142f1803626fc4c342918cfa0d1c91740198522006213dc24904f50b861058650807700ec72b8e5908723952166c6cd0bf90b2631584710a8a426215ac36304922382148c35b23350a3e285816e8513189c8e3427f8cf614ec7b64277a0d218fa135c3631fb508ae344831d0d7d089635085d90d79081e2ec88d083eb1a5c5ea41f18a723e8a0f0c59b1acd070686484fc830f39c48e58eb682c737bc73681731cc9052609d8e7e820319fc6ba40f585321a0c30b834720460cba008c5ab00220eb2079c207039903c606d83ed08a2449c1e640e999f23f4410c40d3a0421a240794097812e28ac5dc8a310d0a1bd451740c98d36172204bc657012e3ee451840978d0e28b42cd8685145e184c51286cb0cee025c0698a2713aa288c31080c9145247142038f6d0fb20d0c3f587a70fc6091c2d7826b08f62882064c9d514461a1c5168a250d0a28bc33b865d01d2190431e80c90c0616046aa40e98cee1a145178a250d0e28b44ea8a2310c2217c35a80c90a924312069c86110be13ac0698a230a96))))) (q (q (q (ReplayFast.packedGroup 6 0x159427c835b0a410a9e34b8b90842f26f412c42138c36190a0ebc1c10662193493d418b8f6e1db43418107057e42042514189880e0c148ce85f120f5039623a90e08173084c2ee87f680b30e040938ee9042e18c417f83c7054e02e4902403383aa0744041400180020d3c22a909306860aec1ab82c500b2217445e867d0066370c41280e5122500ce22a80330c260b9c48f405988aa424c15d8357058a0164439885705821dcc3f581d710f21bd420e405988aa424c15d8357058a0d0c01980350312055c0ae82f906560b043b987750fd61d143df81d70316016422a803313420b9e30089250b6e177c21382e680b300e401a86f50aee0e5c02c896886571b242ce8035119e23342068ccf1196232434c867b091246d480c42f9806600e401a829505320cac14d88b906261a941b982f9136e3a246f8842d1d0d0626019803503121d0c3a0873f0fd61dc47cb81d705822354467841f0fd245e445c441f8492223437a837911c90b161a18033006e00d44d688811252237c14c841f03121d043b882c50585107e0ab841f02ba261484d8998883f0a64367859d0d3225bc10ac3ff0d06085215dc3570575107636988848577424c29382ba858319f439442bba1260b0415d42e78d0e3e2c2dc88a919b63eec1318e131c0e16fc70d42c18686115401982e7058216dc1b385df22f236d47dd82630c56381c70d8cdb0b7e384a173c0330072185417387ed0fa21ea4412841d0aaa301c230920f12ad0b0643c82c1123d0b9e0eb86150e4e237a160c9bb11aa19f493891d50e510aee49c89431186242433e87290dea1dcc4a387eb0da6075c49e4215891246d20ebc0370072184c38f40e5806e00d438e40598da625ca02ac46f08d23002002c1d303ae020a000d09301ca169c22a9093000a03944dd859d0d260b044c2800100aa17442f284e112de122402d805912ad016e30d83bd0a7a1f1a02cc84f09d225bc270847300b220241dc855122f5016601c80350fe61ee41cb405592de12243658687115223fc02a8f8f11bd01564b782970d061c3c3db84288003115484980e5000a26ec2ef86c30d0e22a447f82c1130a186c42781d9057608544ab83bd059222ac1bb8001076e02d41408fbb22e900064dd800100aa016c02c82e70b2a15244cc854b015e1c6c3cf85d285cf0fcc7c5421583b215446cd82150b290aee0ec86870bbe22a447f86c30582261415d82e712ae1544236859485cf0b2446888aa8577213c180831d06260edc46f88ff052e00dc01a8d9b12ae208c16487f311561dbc39582ba858b1a0c4b740e5800a039481389c110a21bca10ac46d076d039622a800501ca085416288450de50b1622a800501ca16ec10ac95112d21674349861b042a097447a86c90cf60b14238908c858b00e401a84e109d625fc24484a50f6e3dcc3e0870f0dd20b9c2604215842a23d412ec1d911f9085642586930d92167401c8035042a1384275896912fe19ec2448539094a26443db80730e1e0a6c48f42158a520852072c00508aa00e40038035086e0b1442580e511ea0974294853d0a7625fc4c884eb0d463ef402b85430b5a01cc36a8cdb02423dbc48f83611d0d097623380e511ea186c349825d132212dc41989690d2619ec20f8476896f212c374836100e6247a23bc61b0d2600dc01a87711fda17042e886c306020c7439888d484bb09744b4446781ca23d4349859d07720ef44bf84eb1f7a015c46a89910cfa0a5c29d896908431b242458db1198503964b4867b08ce10841dc83bd12fe13ac02b80e51321119e29e853b12fe20544c84421862625a433d861b0d26107c3618fd70ba223542e087f30ede1ca4152891e883f00e401a84e109d625fc2448fe10f861292162c455058a1bcc8bc85df11a2210c164884085cb0c0436142df891e1a4c7ca42c986ca16ba162c2c1108e1bca160c4eb0d46240212ec67b01cb1c9468a8cc280e70db412e40578d4646ba002c2e508aa01cc00280e50c2a1c843f687a90fa220943df86790aca00cc01c841d0aaa015c4b08fbd119249c4434405780aa015c02d8b4909ce1f3c3da846481cb185439087ed0f521f9c3f28455006600e407284031046107c2e88f3481cb19e430a87210fda1efc07288ef0cf2185439087ed0f7e0394160894b0cf2185439087ed0f7e03943d482c9006600e44b2841d08c20b12164c03300723ffa160c6790c2a1c843f687bf01ca226c33c86150e421fb43df80e508aa409c34c87e70fca3dcc30f820b0b8a0ee4160897306ca0b24374853912c9039601c803501c90b0630f86990072256c1b286e9095e13944a5400591e201cc33c86150e421fb43d487bf05821fbc3bb87e70fca00e401a800501ca19e44b9861b05be08142e192770ba230044a542df900e244c39488c9053a0192002c2c106261594002897312c2186c2758fbd0d8623242e887290b864a04489400580aa015c02d8059006600e42108555169217cc27084e70d861f3c2e880050b810b06325869311e21ecc4b94073a1260b0434986990d36274c4c2807311fd0b06849846711fe0b0433f896e8583185401b80390b661fb43df82c1085225ba160c96f0c2a00e401b85b3006612844cc847713a615243f387e50fde1ddc2a386c30ba220241dc88190c361fb43df8f73007200d416088ab05be131c3748985095e) (q (ReplayFast.packedGroup 6 0x5e63cf817f02f11e7e7418edd02e23b1a097c13b025e3a923cccecf1d2e05c477c42a1a0f2088415082d083ff07fc8ba426583d209923cad0fb20c91dae18e83948887110c77c474f8ed63bea3a6cbd7068a2cb2198c33104b1030e3a680c288873bac2218e328c23098430842918cf60a423a6c0d10e9903563a780d484bf097c83c826682133b5c7508e331da63b6c1398108830f08cc7bc417b82f6061a1ddcecd1d2205c477843ad87760eb43ca8f2a85c704c417147978f2e3b5a3b2c7651c391e5e704817d1cf51cd6303842e82cb42dc0b287348f2b09e47834793849e1c620bcc1791d6d03be077923085c70b8c00446eb8a1214820bdc8111cce05cc6f941638dd6058c0bd8df91cc51e1e1a2834b16951e0e65f8c9d19ba325c0b88c9a8eef37dc0be8e608eeb280c539834714550eee1dd83ac8ee7009c101476f8ee61dbc73847739c1606040bf8df28edf4144701476b9da205c474c43ef87de0f423b2c17d1bd11d862cd859d191905663cc81588eb304ec80b4045809601240228e388eaf08cc1168e748eab168c3fa4753807200dc7514047808e1d4a3a7c0d10ea9035606a8754839f03440e740d581aa1d3a3a9c049008a38822bcc5710af11ce639c84da829304fc0a440c38ea638bc0618dfe883f1a9420f47559daa40e47204753819603146f3474f818e38c21f5c05307d6020a3a6c0c7019a3792107c04b041d03de07b81288b8714cc2958a6c8b83170c2e0474b86c20d8c54947498dea1b123a1c60708611d0602480451c591cee11782331dfd1ce60d284d48e6b3e2401846eb82c60604409417b82f205ec6f64163935e058a004c27300110036221800c823704c408d411982321baa399c52f14b51cc60ee8392871f0c741c7472d82de49d4018472b891e36648dd472989d63ff2393c6831ff50b1e34482c68b9f01342e7413f827204f409f8e6a88b3181c2ff84588e4b037c1f991468e43054427b471f8532041c8fb92728e3b1744080450382ba140a334c6550f7e0ffa327cee11d1205c4764464d86be287a325c29905362bfa321ca5d0a72299a319cad70a722b7a318c6970d261a545bb45f3853217ca2fbc35f06c62d722fac59d172516be5e4852b17a10bd670c8ecf02ee3a5a0dfc04f00a20bd20dcc3630b5d036680581bf0372036404145f3852e2d1211ec051047a020a0c5c29909160574877818a8bbb42943db45db8306060473945d3834e063c1c845c38b8614bc2998b1c8b872c9429c8b1e8b832cbc594852b164516fe29c853b148115e62bc85771ec50b3e18e9077059e034c7cf45b986ca277a2d9ce0d1d0a05f476f45b194da28a41b08a14823b16fc08e45af86c22a3a2d3c017226e05bc805455596ca0d846164547970e0d8464344c98d46479435e44c189822f645c5835f15d113062608aa906ca2d12260c36306c22a5225fc52b091e070225bc5351b9d0b962e882e4817724fc05d432d8d020a6430a8cb707521f9c8448f970bf60cb2252c3d71a2511de89b801702dd02fe0db923d017d11ce31086e922be084c34b8b76817702ec28f8c7488db08dc09880c707ba344a233cb4d052e2c2222ac469076e07441c9444f8d063e4a0eec1d103aa11a20edc1dd03b6113c234858d0c81113e0ee81db0d8e11a4216c4810c8110a62418481076e0e4a212c20b250e194220fc689061a1afa20ec67b23f90f1e124836306610ab620a864e82cb0ab40b2833a8567187c8f54219843208ec15943b5891610141d48fc70c5e0dc43f68567073b1ea420d4371875235bc7e342df86ba0b7a19ad03b097a1712195c5b717bd0c161af822885ff0a640f042f98a6614e463942db87ee0e741da42c5910e0d841b28a8484bf0934930423f847e09b20ebc0df04be024e049915082c303ac0b041158b3e1a1c33a40af83ae14bc8f6400b853a0b42004c22720c61c6c05780090016045215dc3632025084634b81d70e0214bc365848b09f617cc2fb86e9042220c20ebc6f505f20aec41b852f05fe0c1410381d70bb62b14374915f0d2e0b6c54d41d785760be417f83050a5e075c1038aaf06da0a241dc85d9086e26ac1628ab90d2a123c4018f4f0fae113c3e28f4b0ae612fa182c2ff03ae0be4297883704262bbc12c82570c5a0dac7bf82831b6a0b6422942ff83ae0be415d852f106e084c31186e90d2e1a5417f8b91054a096217fc2ff060a2f1c1528b78860b23cc5b482a5175d0bfe668852f0dca0bfc21b828919a217642b284f9213e45e4189868913160da416c830511223d3c1b68bdc860b13242b142ff84de2d2c83c845283af26f40eb82f90a5e20dc109879117221a5c37485f505fe29f20ebc2f9057614bc41b821303ae101c8af8621060a0b6c577837118a247643ec87af088d0b6e16d82890bb233444858425213e45e4189868913162bac1b482d909922242182c9bd0609075e0eb82f90a5e20dc10989bd1865075e41b87910a5e075c31186e90c9a498c1a182ab86260aaa0ebc2f90a5e075c2ec890b13562ae48bc8aeb0c662b420ebc2f90a5e20dc1098aef06260dc41c6834303ae29f2182c2f90a5e20dc10987910c461ba43268b5702ba29f217fc29b02ba0cd217cc2bb2121075e0ae88370f220cbc32981d685cf1a8414485d907721af427084be858b2b144798ada8577159427c8521214e) (ReplayFast.packedGroup 6 0x2ae4575846307c508be5f48b11249e30ba0e2c24906c61b2c0e2821310623e044068b0d18ae2cc20e2cc0918ae322a0c5c5291a1e1b120c2ca3b14f2416c52440af89c2149c2e885df00f6476c35180a501a611840c280af15722a1c9278aea815f13c431c84e10a4e17442ef807b0d6a02941b1818b08de3e1c234899b015e25120c5c5270d46034c27790d12256223c0bd80fd0356068c8a98491073e137a0c2ca3b141229e44f88363065901ee5d082c717ba3e1c82d8bae80430044010835709e20d0c0c2807b11a21bd458a8bb5159a0ebc3d6407b80f61bd44b34185937a18048498c4916322eec60a897118a20a6429a807b0d2623440c28ad0822b3e0c15d402186ae04544de86010022029427884ef0686062c32088c12472234423f81c507160c7c1c28313076e005c01082af098a46020e2c1c50d46138435f865f0d0e19ec3ad86f5098208bc11c8ae515862a54309827f17b6427456f42398cf6092411c8afb16560a6c91642398532041c13582290e8e1e34309877118e249cc8a9909b03de45bc133422f84b22c145a28bd31552041c2f9820b180e209c41290290f761dc440c83970b5649ca0e2c4f109de0714180831f06260edc429885b08ae0bb443f41c58d461afc32f8687012e1d6c36586f514de285c5388a4513d6130430986970dde261a0c5c115002213c41a186b500f6115c0e186a30dea234c0c581c5131d070e37a8876822b26f430080110d460294069909309e213bc1a18357022a01ec32088c12472234423f83b70d7e197c33b81c3212613c4277834306ae045404181ff118e0edc27084ab0eb608bc5968bd7171213045738c8504921a5c10582ed03ea40ec18186f9091a045c397883c845f08bc5578a8715362b145778da3089e0d8429a821315c220c486b909a845f08bc8a986c504720a366d1836324c640ac41c8213054e0aea11ccb4b179e2c1c1b28210845f1484233916f0aae055c13381ef047208bc29a8baf1622368c1b1828c845f08bc12484fd0e3e07d457e422f84b22d2c583820b020e39e20e1ca49012e29cc5048a7d13e214d414c8693030b0d8c15d8f8324c50456270888312b226c4471844f038a266a008c34f06ae004435180a501a60d0c0c290930a4e045411185df0d76070c6278bbd12ee2c6c60381dd0532207c1c98f9706ba0ddc9318ad2844713bc32088c1247218f48a9862b086a4344895807902f6099c1d083b10b6e00ac10141c389c2070c33d89bd09e213bc2e885df0d7608bc0ea88fd07260d741bb82bf051e486c11187f3166e2a2400d8afe857f30144918c82845f177c2f485d108d2400c49189488447041c23781d511fa39c41c9857106ee3a5c2ab82be83872e8c5849271020e20943dd8397074a0ea419541858686004408a89bd00021a8c05280d309e213bc27086a3030a2ef44bb8b1b00f61904468847f15a60edc04186bf0506197c627875b0c260c145b841858c021a8c0c2822f00f61904460923911a211fc1db80830d7e088c141865f0eb60a3c0e18b2f190613043d28ae8838719ec0e18b3315122bfc309824906be496a0e1c10703860afe15f8b83089e2daa0e1d09b0aae454c0ab916f084e1cfc133857103860b6473c8e7d1d363a3402490f4857f0afc571844f158d0afe083830506be184c3a38c78845f257c4d988e9089e267c0e2c55707b5061630086a312622f645848bb100f6113c32088c124722f4423f909b22a60edc041916f0d7e0a0c133865f17be07bc3ad8c07051e20943b89272822b13c42778a591462282c0c28115147901ee2ef846908fe02a431f90690c0a01ec1334185937a29fc2ce867b0d92185c36e881f030a18f4468862b13e6480452541858ba2177c4918a7a822b222c35181150c82234423f89f3076e020c35f82830cbe29ec3ad8613060a287a08ac88b0bbe11a40ee8a7b08fe23f43099011143e0c144f9401186ae424c4868b3917ca2a046448c550d460294069834309c2004429381151b6a1a1c301818b22a631f208acc0b18aa476c93f8c8e80231bdc41f876910761e6c3a89093137a32443418be50532274c4eb80a50d460d0c20c8601186e113c63e84912136155c7e2815702ce2bcc08a8249191e0ccc3c7878d0f2240a43dd87710e8a0e5c15f82c3030a071400883a706023ac4117857100360cba3a3c67b235a122c66a473f8532061439f87471f2e20ac7ec47b58be2370a163cbcf0a5e249c5e7411586ce04548bc82c68f67177c8b584688f5b0d8c11447a58c2608a23d0c52d15851bb6849846788ce149a305c60b08610b1e16391388c97105c3764467a1361482150c095199d05267b482a0826b04d40a4428f8c96119a04ec09d051d039631580e48f2b03743ca479f8c56499202bc4eb00ad1796351891083ff17940ff43078c3a0c1a28cc67d0a311cce67a87331a750cbe73e88bb1e4505ce0b98cac851b0cbc87e927285071a1c2f286be847b08f414140b3818e02cc618828c866f1b5c19b452d8a5a14d42978ac08a5b2b8c2968ac682c305843cf8a4b0a5e290a3cfc52d0a6a29b20b0ca75148a14ec533408d811a05823acc2330eb1031606280d11c8516fe3cf85bf148614f452d479f94ca29b429b8a4a839b45a40e6473382e23482321c64314ea170c53246438c86170c39941798f3e05e473881751ccd))) (q (ReplayFast.packedGroup 6 0x130437442db818211d2010c0990ab2149c03b8801013214a4345810911fa26f411f80c1086a0d741bb83b723ce0e54374835710621cec37e8c0700420abe62f8c4517a649f45c2411586c604544064277a04205ea127c077100202640d5868b047f0e4c06083b6843b0aec7c1823e81331b6c04c42199a7a33dc0be8cb083bf19bc33186f68197176c2d940998b9e0db41b990930d1603040658109100201dc27b83b7028e05340b5809914ea29cc52e8a2b017f285c93e8a50813306dc849817b0f0600f429085270dde18042ef80bf05b6026413b86391f8505ae0db92330c024502084d09306861dac2d240cb8182173c1b6837706e6424c3458157100201dc1db83950686032c53a8a7314ba27ac5158a1714a21b2c1e38489053619ec3c686f9137a29c2065c68b0182200403b83b7072a0d5c34580c1100201dc1db84f70256055c2e7836d06ee0dcc1ae9093137a032c29083a1043a158408480bb0b820cac302862b0f3e19f46b18db5078104267988f3b039a3be2065c5cf06ee03fc1b9868b0182200403b83b7072a0db484989bd043e0d0c27b812b2276069c0d1835d02ce05ac35382191f6a1c640ef824f03f6351c065840d1f8610bc28686390ddd032e82780cb057e08f40848797044e09cc0794219937a20040ab85270a1218041f7873b055e07ec23f821917822f4c5a28bb5160a1a742cd8613075f122421f4219978a20c41d78d6304322b5c574853d08e50ebe30983af18be46fc5c242af814a0abc396906f084e190210ccac3201e30a20f5c1eb04311cee6448ae717ae3d74146472f8782301c6e18b2a8bb7176c702817f1be91c4e3b590208b9f1a2c826868b0e26054c18f80f70b9e190207bc1bb01ee06f2389c68b07251be62ce8d5923421a4c63246f78ce21a9c32442e3818e0b8a22fc27504f23c220adc5ff02b6117a2eac5d518751bbe32e86650d7d1b1663a815d17b11ad61fe87208d17030439046198daa180c206918c8bc7001c1d287428af315e42f144a58c161bd425245798af218622f1c5791dee15b477745e18bc6178404140e7a3f609b47e9863d01ce0b640f1920319d107968fd8db503c91236352848c8c673c9c72582731e1918662b985691de5182e58c84e3164118163198ae88bab041c58f41cf8466073a10ec21d191116963ba874d0aeb1dd41a4834b16090f063099164843b31cc6318bd71712057410e4145878216ba07bc145062603da11fc36316ad07961368269047e07922b8c6950d2e284a2b7cd6d16120d2459c456b8f0e2bd225bc0df209d129658d84e316451236344907e88ff19ec33c867d162d0fce6b68a0a87470fcc1f683a288eb0edc1ca446398a230247e38c8a88af27c491b8aae88a334e42bb8dda886b1a5434b8b7485ff1b3c17f4413891211420fdc1fb06cd0e6636a84110ab21e4c209412f825e0e6475043e3886a0f8c2b5856f1ec110d677a8ef90ace3bc220cc47f08f2020a1cbc3970ad215c477a43e39eca15d47b343b18daa3fd21cbcf670aee3be2197c1ef06cd0cb614f81ab1c010cae1e08bd8861f2bcc4dc8be481fb182c83480fc85fb11fc07142c78eee3a82161c26105fa434215fc7651c650a9e16c85d51f7509ae17e863e847b381c73b817d1da5073675880d10399046e0578377023508e611a822d044e3bf2117c22f04e209d4712422f9c5209cc75e4223a3c62cb20c5c62d242618f208dc24d11a218b411e40cd8c56117a065c0cb1dae033470140cb81a2032c70440c187fa1a2a03dc373061e0e4a024c6070d4e333a008d0930022001c303866f0b3e16942d186a30686046c02489b112ce4a0c4d285290c260ea449d8409129e142c0c5898e8093088c277801109e21a8c00380390b42168c32d81c902821afc6cb80191b0e35a43b1807b02861cec06080491a720f3409d84a51b99088e293801109e217fc31e863f08fe3a4a08dc0110c0e16942d1818b06f6004400985210dea00440e48d97028235a427884ab0446046c2668d0c844717fc33786a32506378400c863f08ea1b120c5c5570316155c1ed8712831712440c541c5a2c619020c5c5270a190616301863e81a719f458a40af8c5a02d47e8407b88de11a2010c925084e16da008c5eb069e0d5c84980210a4e004435180a501a613c42778343045e01ec057818b14a22fb458a8bb512ce0ebc622822324e211a42cd8185103e11bc56692411821062e37a80af89de1a8c11789bd2126149c2788c4917e22eec52b8971189a231c11184690c2a06142378ad1182a0d8c12484b680f7008427786a3045e424c2938011014a034c1a1807b11a202bc37a82231472280c4f587ad145502be31e862b0c3248e48ed89bd0a4e062c13581c5015d08be05286870b6e45e46fd8755233d071627091db04720714117426b91a2149c11189f0845f08bc5244239a2a60b1a03dc9bd0042004427884ef068617442ef818500f61bd411c826b054e11bc15f8ab712462b9215fc67b06c6108c15f8bff1b5a30a215fc613124608a458542a78bbe17a42e88469138a248c49d426b946e248c5374239973a248c5e9407b8bbe476c84985270d460294069807b015d06162f490110b9e0ddc68440af94e6300c596924f190101ee849889f0bbe476c2e885270d46029406984e100f602bc31f86030c5606140c5822f038a) (q (ReplayFast.packedGroup 6 0x2dec5fe867b07010266124834906c602fc174861708060264211925d24f10ba61a4893717d62d4c33d829b244e184c3798bf8817f0d245b08c0d17ce0a6c33d80be83730ba41a4854903b248d412e83a303722a7445b8ad315760a6c8df867b0c2e0d7436e8429104a474485c8af0837348d41a486c905f2185c20189bd065a06e433d927d0dba2a644138825103e46cc8e88f730652457a0dcc53d151e2b3c0dc829b077a084c7a48f3f10620e1490d86451af90be654582f915650e8e1a48ac7157a49f4546438186be026219ac3bf01050ba61a4854903b248d44de825d05d20cd41c0867b074602646d6835f0be90e8e2fb921516b90e0612486c916e2314c5f9869d06be261c105861708810cd61a4869506c614f48af811510623e044c39263239e194c3238dad16b22bdc1de831d1af90ba61a482e90692188c1b183350cf649f47d38423169e0a6430b8af91ac634c418e81570802145437785d10bbe248c5b3433586c6188c34a824918262d7c1058fe50f1e40ac8148839066a0aea174cb6b24da305a04cc34901310b3e24483bd0d32209c41290290f8a4744411865105d217446bc84c284033cfc79e84b31d4d05fe5938afd1b4605fa0c0c345068607646128b1102ba41c48568ac516d20a6c10e417f86c2140a0bac549065a3bb40ba818102fe3d7c7658e151d1e059c8b791250b2905262a486d50d2a272c12e8b9118a20d84244915f106a20c43f5838106860d148388b3502921a240fc81df0dc6080416781ef08c50e067c0829b130e477c577868320e20d5c59a420186ae0804167432d87de0f4c4e183d1079e0e8c2ca42f986c24852069c53701a50bc60ec82c285cb0d0c3b542db982a2b1461784890492166c33f81f485870d5c3b542af983a2c9c570828d868a0452125cc4324da2b8a0f6cb8316d62e3c0f691ba817b19ec33c8bb68043008434f80bc847f4774495879e817f185c91340bda2fa008684980bd017e008443b835705b502fe0108223017a29cc53a8a5d0aea28ac0108315017d02f605e8021044508962038fe72375088e1b68453069e383c1c686671202079a103c36d0235062e12582571759046e0b6900b0e1502f684980bc81b31b3c2fc40d382ba4652064c381023502f601082f9017a318c5eb8c490912322418a8b8906c20324103822481933224631869515ce088c4c386890d0e1e3459682ff190102f601082f9017a2f645e08bb50d2a122418a8b45019218b41bb8db501b20abc582859b0c2610fa064cb4517b22aa426080c920e63ec418e82af04b21b0c603820b0ba2173441340c995522d145e08bb5091219ec3648b05137a17cc12c80c905ca45da05ec02105f20cb4069862d06ee36d406c8207017a1d846328b8b19062cbc309828c817b0ddc10380bd0c5a36d411f80d9086a062c4be8b75163e175462f829b0c261464180873111a1062e364818b06c2151c2aa8b6d15f61674161845483170f040c5829b1f4e30442a6845483172db457d82991f4d034e01082f9065a13040698c65189646fc5c540d38042034c8398fb1063a08fc8ae86c30ba2062c30982f116ea2b5c14d922e85e3184c1e082f10fb646fc6038b7d152a209c40f8d6320523e5c0ab8823208e0eba178cacd05e22db21e0cc47170e0a6c7d340d3886a26f40698b7515ae31844c382ed0f1e0c0481486c30ba211ca069c0d307822bec93e8b1487830a647d38acd16da0f04623432d80420c561b983130d8606fc0ee88fc85f30be41a489b106590be648e832c844b32246318c8506ee02f47ae8c2b04263fcc22a4223844a321457382231fae2e24176898706021e3c36190291f6d088e6448ae706c6089464286930c3626c46318b2d0446045435285291eba0be435e86c10822179c072831488e72dd456b801b18c1062e5728b8505e231fa05ec0bd0315115690f8822878f179c22a43c1849204542ce820b03ea12e481d43af9586261c5b240d99f620362196c3430b4a0b6e18e82db0ed50cae3168db4840b081432840d98c5a0c7436183930bce17a490981d1032a06740c780d885b70774361428d8d3a32241d78c4a844732145c48ae704460924105828d0f1e40a419a42c389120a6482a424f89124152069c67b01a503de0ea80b501ed08fe33d86791889042601e850e8207184416181848133108c6d640778c5a1a3a010c37b004229d452e8695049e0264294868b00ee3e445158877047e27ac08482db022a0d5c5014021a1260084632824f01321a2c270832b18961224644867b0d92040c5ec832d04a22cbc810901b020e2e2c67885dd0945040e244867b078220943dd84a30206041c0bc8357165d0cae6258489191219ec36485290a421b542ac8505185a0cac1e08f9117b10f0633d8349180e320c1b3907503de1c7c597432b8912004c412881f0f761f142518107165e1a242468b8b0d3a3f841dc83bd190e1a846e9867519060a542cd870e841b1a7414d8d5883db1c044148c06804300841278f908043424c04c80210ac61484315824f0d1601dc05281cb09ee05340bd8601231a029e1068d388043424c345824f00ee00844d480ff100202642ac8529047e042447e89bd01820b6c21a821f09ee0d5c195814d0e7620c40bd86fd0c320984131851306ce19cc24c849703da00c4053872e847f0ddc11f432ba3ce) (ReplayFast.packedGroup 6 0x2b745fe80bf18d907b631e85e9002602948c682cd137a1594291856f051e097c0f682cb05b20e4c0ee804d075a22da16ccdb506ba15bc81b847f052a23643eb8bd10b5e2e8c4908bbc859b0c840f283b708ee0e2c1c2922281b3036487341bf86e606fc019839285972f9463e815d17ca0c3c25f8c7c856b39247558f331e4a0b8c78542978ab210440c08297055f013402980cc852f159430080130a4e0e62125cc551922122434c8be516723154367829904950a5614a8b391636474459b42958f760ffc5de8c4f18a61a6417f428b8c6a1c0419988290f69092e3418668842f094436b8013069e18ac2378995231a3f72102cedb23463a020fac20b06ca186c2ce82970d2a071424d90670ef212f417741ed8d321a745c941e182ae3e420ebd14105b246f20e9c7ab0dfa49c20e2c62306ca0a5c7c6921682930ef40a441b9905219f46e185ed0ca9062630e83bd0f5e40a422592090ca105d61b681748303008404c81d902a905d62a4811a82ab0db407bc34f0721034e29b86cd0c3a02e204cd093013103264c9830e8133026431589c9004102fe124861f01ed02660109027004201ec04c40b9877a16742478d290a9608943ec80ad048e40a4102828a80f701ec838924d06ee0d5c316824d24a23f448a0925904cd01ee929862d00f60c4403680c88133008405f88f70132034c5f28bcf183a2f1c5578baf01722d2c1b2915f10623fdc0ba40b986e647fc5e3848f0d2a2abc5d78155017209641de81810fb21ebc814814883032ebc0bad1e9177502e65838627017240cc5d040b99a9602e49018bdc81731f5c35680b90c4e24b40f0829521d606e20aac48f0d2a3e52069c099004202fc0aa8af318de30dc63e815d01a61f7481587fd04ba2e520aac02102aa057460e8181183e2b6c20384fd056a0d0c1a281751641060634a818101a61c0441b915f05760d8412e8a9a83032b140c08cc482ab30740108c5b15c21a541578c2502aa0d0c0bac1d90ed5055634a82bb10623e0441987c5106a40a4344836304923f949318b810ca6107c17385d1104631ea0a4c65104f23efa04cc021017e02640a48bd117922ec48dd8701105207640aa834306961dac58441559262301c3798bde8293026405f8149177e2e9c552825d16821a5c1b28f9509162eca0a4c099017e1a540ec825d0292055424791bb1f2a1c041ae882902ea062455582e9180d062644b86f282eb0d741b2817506860e3c2b5417591da301c3798b4682ab2d0c10b8aa682931a548438ba915422cf429c83650dd220d441890291fee35445cb847b137a096489a801a813302fc1a480990292308462e815d04ba2dec14d8189187d05260a4834904ba05540ae853701a618d43808829180e05d44c388b70de62bb20bac9070de607b20aac34904962e0a0a4cc27158e05740a487fd04ba2daa0a4c15d06921e4481587011056107460b409984ba0d2405f8155038a05241a4824906c602644de863102ea14ec61c8b73216219ec14d922d18b1071655f8c19181a2d8412483630cf6122c21181f482ab0d2434a81550a7a05d40e280d30fb61c041b088291126301c3798a96838b1d2c5499215159505d6310834904920d8c66282bb106a20c47c086fd130e473c21c8b55180e42c45bf415586920e8c1b187db16c64854607414995aa2a440ae853b05360d847b540f78c2e0b3205fc0f7017d047e1979272819702e42ec90b90dc2183418b811f03a6116c0aa40bf817e076492480cb15e630dc5f28c0b04ba0c3c5ca829b02921e3c9318343068a1dac59c414988061b3c312824913b21bcc4de88c72456323a065c0bf01962f1c5d78aaf04ba085c5a541158a7a1a5415d88311f0220d42018115130e497c57e90751719032e92481d90a9209741c0835d0196307c56d8bfb16f2100c14d814906860d143b58b2082932624931878f24be1bcc63340cb8a920e041ae825d249207640ba81c506860d140eb82cb0a7a49240ec85490daa032c3b5814905922a1a165c76b15f9075e1a1876b1621071634a81c50806457c41a88311f02075c24482cb24be261c5c689030de50b2e4578a9b05361bcc8ef867f15d5075e568898716dd07164ac8b690de60b6a0bac25d17d22d6c55c915f10623e041788987068a2c3205fc0f72492097405f81d902ea2ac45a68bc917622ef45d18617091219ec312869d137a09642ce83bd041610fc2e28b090fe61bf417286dc8197189c2d0863f2092480c1ca81d70596032a0bac1d905f205d45d3891717661bcc5e181c506860d2c3b58b02838b19ec30b86dd1246209c2e887a7038905d62a4838106ba185c0ec83290a7a0cb433d915f10621bf436e89bd04b20ef40ba438183b2460421486df0c821aec46e432d9546085c59f43298d2a185c8438aa1167a2e941b2867b091226f412c859d041610fc580831d06520cb436e834307290cb634a8827104a207c81487bb1ee6171427284af0dd10ca61d283a90b6e2eaa17ccb9b16762e5c54f82178592085a174c343072102fe07b80be80f7076403d831103731b8431f40f78a9218b40ec925306ee0c8407b918108d218f205fc1b9017e2b74564867b24922ad41a486170dba209c3d3889d157e152412e8a9105360d8434b8bdb11b2055c24386f30a2a06148b18ad8817f06e42a481d904ba48d404c8c3f1842)))) (q (q (ReplayFast.packedGroup 6 0x13541f181a103460354143839b09823d147a68ee107c205fa0f1c9b702c5075e4db9101036d074e8ab84da82cb402c0b2833d078a45c20e5c4d700a619820e2ce5f1d663c8479882e31e75070632b865d09b104ce74f8e2b1d860b8c760411d9dea39c47758ed3023a3b92059ce3301663b4a004c0bf02660b1c15f8009047906fe7198ed31d423b6c1718ed6806b00d401b8e68827f06f40dd8125235504de1f283df1dc504d609a813f026d06e6048816e826f3b6409b813b1cdd05be0158661024a05ba0c5c4f109de020a0bfc13d0e4505f613a8e36825b078c132411f820e46640964071822604448108070822b0f9427340ff9e8212d475640e59e0a38fa069c4ad239902b684980ac817f3a5477a817d1c2d02b61bd8181015a02fc59086f5164502fe05680bf0302039459c8b1101a603fc58389bd166a0ef429986950c162c642448f9b00b61f142e8883311a20aec54340ff9672188429986950aca26f459a83bd01fe06fc59340ff937a2cd41b6816d0316096c54380ff05922bf2069c0bf015a03945888b3903022c340698115023e2cc208acb07162216dc2ef9179022a0f2c4688afd1ba6115c1648b34823f1abc58c41158bbe45e44688115150d03960c086f5017e02b408f818101ca06e42b7817f165246ec3808829180e2ccc4929203094a11841428b3682ff06040dc8b090ade004c58d817f180e2ccc7e29179151249bc57f417f904a1eec58d84890cf63c6c1d285b70aca26f40bf828f052906e64748216823f02fc05681810dea047c3648181002623a458784030c2e029410b81d716122a244de862504922cdc2ce89811035047e0c080e58dea2c4a069c36d04d102b605f81810aca071406980ad01ca22b45e389bd118a0a3456d817f0c5a0ddc4c48255078e18f2072c1cb01a503660268051050102b605f8181038a034c37a85330d2a1b2c2b280d90c42047c14c828d137a02b4072821521060cac46340ad98a22b441de845506ee18b446890110ff205fc90984610f6202b4224411f830214cc34a81b904b20ef408f41b985120ee408fc0e51775036605f8181038a034c37a85330d2a1b2c5d78299051a2b143168db5185e166c10a8c1481a7071405f81810aca15bc0698c6f1792308414c80d9017631740ae828b09fd036605f818101a631bc61081c51792159436a89bd18da167406c8bc918de15bc61f829900263f1456e817f16f60c144c386130f1a31a43b8811e82ff0c5434588fc81b319f40098bfd1b5a075c56e40d3838a15bc05f81810aca05fc05d80d917ca30dc63e8299091e057427f81c10fba0d7481591f306662bcc2f889bd192218b406940d9817e06040bf81c50ade19f44de81d30cfa07ec0dc8c4301b2314a0fdcbbd17a2138c22741d39762309c61a80d98d3203620bfc1c5030205fc4de8c910b3a092a0bfc1c50ade06040bf81d283af0ddc3168d0924a23f346da81d682ff14c41018299137a06e40bf8c53077a004c7e28ad30436301c62789250d0e07ec2db85df22f233a4812842716e2082c78e421b8c3a0ef4413881f0f5e40a47cb88230ca2498c2e88279245219020dcc2990cfa1b24271848907fe1c7c3dd87bf03de20940dc8367180e1a64646417f98a605fc5f9420380262ef41ff87bd0f7640a44129271180e2e8c5ef8fc522f226f45588b4d05c209620e9c0bf03021b240e28bb1053226f461a859d0d32085460b41c5817e06042b281c503a6086c4568c1f1f42158c62d8565040630f210dc1cb0389074e0c085650d2a14cc0e589bd1f42158c10d86210aca14840e98c5118820ef40df426984a20d3c07b901f229209a210dc1810aca3e842b181cb0a66159460a852103a5085e1b68251069e03dc1118269071a0744060831f0f39072e37a8180838b0db405f81810aca07140e58c211f42158c62e8565187e080e290844f244a1384881839681ff0c5440380ff0435072e4de80bf03020db40e281cb192230dc34c83bd01ca31520e5c18106da07142b28fa10ac60d2c2b281ca83a7138c0838e9720423d9a0e5c521069e3d0a0e2c5290236147a0dfc40723761cac3ec8573210905fe0e9881a81cb0ffc3e18f9a817f0b7405f40d9891e0a640ae80d8817f180405f40c99e463c0415b8e7c817f02fc0c080c92126039431592550c7a072c6da89bd0bd2080c0df863102fe14bc37a8b21178e2b6c1a28cc482ff1bd462d40c9a126060405f80e50c5618f40e58db50bd2080c0df80c90dea05fc58340b384e602ca064c62b1b6a18f42f48203137a4954299869501920d141a58bcf091e0712064d255039626f4315863d0bd236d410181bf0a661a5437a8217091e071406487da837f0c4c0df41c58d9624b4557825917ba077434088fd038a2d2a10bcae1051a2f3a101c34f08a6470410140e5a126085c2b285110822156415786a702da039431583b10c7a072c4de82470ba207741db88fd072a0e4c1a181a7019a0ee437a8c6b16f22f1c40489bf1fc9085e84985650a2210442ac82af0d4e05b40ab85330d2a03943159255076218f40e589bd048e17440ee83b7072a0e4c1a1835d034e03341dc86f5113e1ba441a883120523e04404833083db12bc25e8ea8817f424c10b8013030249542b782970c56180431e846f039602946da89bd0bd246343b082cd037e07b45e48c6f18ba) (q (ReplayFast.packedGroup 6 0x33426a404788ce14840c680b300ed01060be80e48013424c056800909d60044000820300821dbc001831f008e13bc0a9839106da012406f80e7096d012600480030d761902020c003001202b427784eb0a4200041018011008e0f6c1db85270ba60bf4056800909d6000c27786bb0a4200041ed83b701be1902015c5870c8100260008003015a00242ca85910642424c18f870d09ae150c029847d0a4900260018041192a02b42f5802b0002002402681a1034e070426b86a30642424c18f84c909b21af403b80830922124c3c5888f016e02d43cb85c7043609c411e40098006010464a80ad0bd600ac00084ab0092068c0618071072e1e2c44787970dce312c59782bf017e041c13a8e71027a0022038c071008202ac849852700060c7c0159093008202b40008c950092049404e804f06421064351843101c60fac850852080e301040568003000200ac64a804900c3068c1c84049a12606f403b83850edd0106056802b0002000c020804d009216540308163070a10a2030c9b7247a01c2024c02b015a0004101909300e901060008003037606dc1c281e28057000400180ad005616542c880df22de10ac8889141036e048405885e5012900ae0008003015a00ac02680d7008206840e084c9076d010601580d7009a02b42f581130142000400183011f220124849831308ce011c1cb879906860e1432786e7051e312c362811f165d00ae0898001000602b4351815500560104048916f096e3abc0b7801f235501063768060805702b42f581130002000c0208061012200ac0bf813e80571a8c0d1817f0056072a030c06103750106849800100060c7c19080ad0d461bb403b804f0372428429380a90b6a010203bc6a3049501861c28178801315dc391806101e5000600081a9034a06ac0c98003192a02b42a785570626424c18f80770a421dbc447801101861e5c004834f005603a2004c2c700120bac11e4077800206ac0c980f7015a1a8c00081ab032615742a78557074246ac24a839100221ce405289bd01e236dc1e6400180060c4c000404188321902000c0ad0a9e157c0018001033a067c1c581d52126119c020909307560f1c0fd83ad008b22844574041815a000c000831f0d460e2c0cc855d0a9e0294320863d03ca033439285ff076616dc0f384c503a5000684980ad00ee134426981b1099a06bc4db8121009e000c18f8f910a9e157c2558391120234241448433008a119c03a91850c9e098c00084c1122a037c02080b1076e08e43a783d52226047203bc0ad0a9e040c0da800321b20e4423380750e66029c130807682274364001410380060e14056854f21b2011a078c11307da03c408141138c8218fc1f880f18c4e0f32073ceaf08ed036e238858e80e3153c0384077a282180403b826a80eb119c0bd4071936e044c0eb902100e213b403a84d681ab063419d40ab82da402204ac42b22320a8429240758d5603c2001c003015601d404a40cd80a607540e885b500660fb43204095815a02ac1c9809507190316351915d09b502ce1ed818a8157000c0d181ab015a02ac27588a2815702b400181ab034606441ca80111145011e23381788007424c0568003008e07640ea80ab20160e3400883c70d8502ae023838d015a000c0cc809583b21a8c008915d09b61b0c02981dc808f000c1c3809501ce011c04a8003070e076405681d5006a066c0cf81d1018a09b43158f71019902561bb8003070e0dcc0cd819f008e02b40ec81d5006a07440599049015641e404a80c50c560336066913d0c7902ce059837700060e1c1b98047015a07640ea803503a2180423c80c500a241e419a8265044103161bb8387032e0db40cd819f03b202b42f580c5038a16943a4856e818b3d0c7f1821a8167000c1c3804703aa074432080b32222412405585e104821dca059c641030a10bc1fb87b2808f02b400181d908cd00d684d8ccf1f0a00b60c292112471000e1ca835b015a000c1c9837706e60e5401a805101b600b406f816b0242011c06083350442009c055847b002100d61ca80ad018a00d405980c101aa013c09089b702f6098c06f80831d26091206ac0b3018a000c0b58276816700d41c980ad018a000c1cb88a3009e04844db81ad230a081409a817b0466073406f80b307da1b1a059c443016500d61ca80ad018a000c31f85930c56189c0088393072a02b41cb88a3136e06b48c28205026a05ec1dd80d5046607341318741006a344c7738cdb026d036e31f86410c4e401a062c39506b6031405684eb01b503161ca835b00060e4c05680c5009e0da437685ad0b321492088c47b0a49036e23380ac818b0ddc0db84d708ce16544ea80db01e21a3c01382530d56480c31385cb04cd000e1ca80ad0a9e00441c9837706e6000c023c369086500b60f4825f077e0882001c255072606cc0d880ad0aba12ac02386a306d21b0c8ae89010d82179c26d812f026606fc86383cd02e20314016802f022211748c28e8b0eae3a541f0800284ab0e541ad80ad0a9e119a125c6eb09b107a60f491d684371e842968adf0a762ba210ac23b01d1024e06f809284071a8c038413382663b120bec27102f9012666780490c3107ee6e3907904c9000e1498d130ece000c821875281fb178c19b80fc82ff1a8c8a986030c1e47c42ab8eaf23de124425582a909b2) (ReplayFast.packedGroup 6 0x29f204ac47100190026004800d08e21204241857d076e1b1c1b488948093003400080491e3d002618a8077001200342408483076e1b0c2ec85df0ba211ec2388073004e0e541ae8343011e02440498a5f146a248c5264093a2be20d441890290dfa208c6038a768123290451f8a11237e288a047ca6514b2287c8df8a30801304440064007800e0022043c0070125011e0038046810b001c1d84075800e41aa038c0072361018e0038fcc8097003423d84f90a49012618c831b0dc100360068517009601c4535804900c6145c2ca85510a9e290c52d8a4f04ba28a453685b1142a457c14d883323a242e453440638a2e29b452785950a9e296c244836d0cf61b240318a01062a285492690b906fe07d453440718092012c11180711502295c24587290b2a298c51786950aa229247ca836111fa2872038c223009600342ca807100ea42c42a790b9249a122c33d85290aa209742b8808519863e543ec806f0f5e40a45098a1b02922772042ca231422278c523829b22fe0aea03aca312162493485c8a7b0ec227cc53f86130492187c2a786cd14ca15441128a4a80e314a452c8a252162493485c8a5313ca29542cd861306c6188c34986e9106a14742a88a3e80df0d842dc40698a821192017c5650a9e0602014c029005e10542fe4063869a0e3a02fc29d05f5012e2b28ffd030101262a98594807f192c28a40398cee1b02013c1db0851004e2778012804b19ec210401d8cfe0ed200cc0d10eb1005609d81ce80270704264400f8cfe0dc2006c5950a921492003c007001e3fac2c680130029001e00a808500a6013c007800d000e0e94436809f003215fc2c287350039006600a800f0027003433185ff10ee424c08c8013110500560078feb002a05440708018802b3d6c0078feb01c200541fc83b6802b003c0a78feb01c202c448d40138dea004a007c5ff0c7a00548b6800e803b001c2cf8024802b00546c3800f002234e42ff863d000e16842d185611b9a0f5c025808f001a00e435d8d970276061a008c4eb00210056331865b002a1afc0a1800f1fd6424c2c3860902d2099a00ac1c9001f3d6c024800f08a2009c7f58015063a0c7c31b400f803a009c00680070072167c2d08a5114de21d4538800f074e023c18e806f06261f546e88a03142e08240f98d40804f198c32d86c11fd60c84230800d0cc6168432d86bd114a174412189d5090611ec37081fd06a221fc042886d10ce219434c8063077a100c183402590f621ac1d48864803b33bc69b400f800e0e944e7400d801e0004338800d063a3dd4331865b0d7e007c0ee400d801e00fc00680110cc6196c1c586b50d7d003e01f800f0e2600fc007814d1fd60fe4006801109ed003e01f800f0bfe19c400e81c705a50076013800f807e00347f583f90022017c942801d04c6361c00385a10b4615846e683d709ee051c879800f0256001c01c8141004a344a02fd09300be01a410c800d1fd614842ff8f7b002600fc00680110c0e196c01081df0a6614d4026815b129901a6849805f0f0600348a7405f801a00547f54025813a0092024c31d21b100fe3318f9f0001005e2998535129900362b2800d09d60602006c03f001a198c32d86bd0d822294121814b0906005c7cf810e807f01a42c7805f00e900966a18d72801b00fc03480070b42168c012801d00e213ac2c685610092063c6568cf31bc2375c6e6818d19ae033c0064071807e009400e80690cc617fc32d8f7b0d82004c6f083890dce36ca012c071004a017e2c58fea804b01d401f802500d2198c32d86bd0d82229412189d50906456c0fe8351013e196c33186c1070a0edc02f8962801b0f7c0068d0c807f00fc038c4eb00ed00fe034866f0cc601c401f84d900ef15940c0407580d21652038c0690aca198c337865b0d7a1b04121807101ba053c2da84d5030101c632d86630ce219bc03486490b2a025421591230a4901a6038808700ee15ec03a806880ef198c32d86c10122052c03b8f9f02150246331865b010e01c400383a50cde009400e87830a0e15f407e90930a49021e2ff80870b0218fa043c08700ef182403b8671067e196c33186c1070a0d02043c071010e024204ec22d044e350204ac6630bfe196c35e85970d820fec12180df206644447e780a6812317fc2cb9033096d01a60348d3880ef15942a7809880eb0074331865b22760d4c3604071800e0e9433186070cde196c2bf85830b0a246c36087350486053c038807501ba1e548a491410b6a3f5422c8d1f1bae376c6798dcd19ae127421d8c0f02ba2e9203ac5830cb6198c360857f0b0a1bfc024831d220501c6304867107160e2419c40499a3e32b40bb8cf2803f007c024400b8616002a034c1731a3d0126034810c805b103401640478d12199c14e906a808b0d5c00040278bfe42f4876863c804b328464e8d2b0306337a00ed0d51a710026013801d004a094c207400388564342000c0ad00021a8c0018009029e17ac84981d90712075418f8047008a01c4024849123de063426c4071863e07541c4838b0d46053c03886b70b6a135c265804f031a18ec1a0404589de062c2e4804d075a0a0402240718d46455c35e84d90cbe0352024c003001202b400081d5063e0e240a78071009216d426b804f03b901c627785a7031501260018009015a000418f86a322ae))) (q (q (ReplayFast.packedGroup 6 0x33c035811481cf03943f380e71f8e0382007c00f09160382007c0e505321a042cd86cd01d2003c38740e981ca1f9c0738fc714b2463c81685ee81cf1db414c8bf3147a0d149394069868e3362007c0e51f2e17bc51e80e51f2e17bc044859b0d9a101430a870514b20ea400e8fc7094218bc00787ed07d212c43d4841b019e10f4034408981c2037424580e50d02166c3668405075212a41ec8cb7020201743f387ed07ca159c3e987bf232613cc07187270112041407387cf0e7a139c2588d2302bd039e0678715014503960008a0a81c7122c1d484f30272127a070c00114b1037e053801109de1aec00f90ab0c8103760008a3c81b319fc6b5849e81af166c1d4839d0e1101ae03587ca81ab000432140d181aa1a3406840d581aa00ec2b28181146503565f880ab0dea2fcc3698bef0c2619e4314836f17320de4559824912f60d744788b510536496c519405189220144293915281a30004519402786d6009c32040cb80da00aa05fc62b1ff102e635492068107424c51d4007800e1e1200bc0170105016e00b805a816b005c05a4059802e0162048c017012101ce00b80728057005c0154009802e002201fc017007d00a600b8028816f005c0c54033802e00ca059c017042d027e00b83c68137005c0654085802e1062013c017004d01b600b81da80cf005c0ee405f802e1bca029c01708d1014600b82ac809f005c04d404d802e1c42024c0170dc1011600b86c68087005c3424035802e1832018c0170061007e1db8017802e07640224017813e011400b818100020c747d7801100ce067c00f4017813e00041ab809f008a000418e801703220e3200bc09f00020dec01a829f002e0d24711401780da027c021900b06ee000418e801f06f6014c028804d009e021402480b3131a227402f80170c6501b604f80450086000418e801f00da1c82059c09f06ee000418e801f06f600d436c8051009a148c20480bb0c662282042c051009a013c15a401f8d464a0c00f867305a5010e0228043033e019e04a809e80bf014c0268084802f005c0104045813e0b0c0004043808a027a01ac035015a027a01ad093125a014c14480b7013e019c026804302ae05744cd848500020d5c18e82c300be0e340ec819f006a02fc042d1710109010e05b9093115e014c14489cb125a213c04f805100860134027800106ae0c74161805f071a064448180b324323afc74e8e251d7211b475d40b786ee036202fc6a500bd02ce45789cb0416240a02fc051009e0c3402f409f813e424c441409f86f6222c0e181d90166460404f837310b5027e02680b3009e06dc0ab918100a61374433837b11160db41bb886100aa00ec04f853d10d902ce29480b30a9e15442a4886d10ce21c412e8053016e0a2443f40b790b60dec44582c910aa18b405b924d10c902de31086c90c2e0b7c05c40b390ee0dec37a888a81531a6c159409f85361a5c10e405b8d4607fc492890109e21062003c237041d000e88c8007000500ee2a780238046076c01184eb0169008e275854f0165003634d80b6800b11ec85785e90bce003427587290a9e02cc002400d86f6008c12e90af0bce17a423d90b90a3601dc0068601007602a4274400d88f6180401d8005001900ee42d887f10ce222c43682c920220152011c51b00b6027c0ed90af0bbe102c28d847b0a2e016c1bd809f0afe15940118409016645340c080b3003e014c02685bf10d600ec433409f88f6003202dd0af0bbe102c23d90b909c213ac35885890af6340411f8077249a145c28d88f704ba42bc2ef85d108f642e402a80c30056027c436887f10ce222c329805a818728745408a6314920b2453e409f910621b443f887b10d6219c33c809e801b00342cb403b80761e2424e8e5c817f262445789d912b2272c164890281070ff489f8082816f187c105875c816b00242c840b3809e23aa058c55f004102ae01080b101562c5434489670d461afc36085e90316075478f40b181560c7458a40ab856202aa038c6a300e102ae0008a50812312441568cce8097012c2b281811469012e048804b17f62fdc24280aa812328d4000804b17f6148c0588b9b069202cc1ab80911e8502ce5fa8bf70a5214bc36d8bfc816328d4056cbcd0001012e0258a3481571bd45fe409f8b3a1a64127882280ab027c4f9805513d61bd484a40a780220e3204fc8f113ba17ac4f3869d13be0a6c02a89eb0d9e41f416e89e30db6156c4f4848f0da627b42cd8d590fae47644f24055a12a01544f3885503b2153c04f4055a11e09744ef89dd03b242544f2837f00aa46fc1a382c313b5027e275802b0b21027629183ac81230004048819f012502560008093863a0e32048c76b0001023e2a8924280e71a24351831d1f3e1afc278846880af01544f9864d146101560378a0d06c62772015c0550bb200ac00440558012161c32086bb07260db400484f50b0e190435d839504ba13ac2bd86db124a17441c9835706860d742b2901100aa026404780910126289c4f389ff0f4a297a004d0930011012e3468000801300342be86db0011012610081ed01fd0026006804b001201245358517012a2a045248a3b14ae1184039825d145e28741b0809d14c6015c2a183ed0242120c363409d943a1a5c20186210912457c29e883510661e9c3d787c50a7e111453c83bd1bba) (ReplayFast.packedGroup 6 0x641bd86f5171d00665c28019005e286200ccb85095600645bf81750132286200ccb8503b202d436d8b8f0a7201a40308f311df2012400c8f3a80f31a340008a1880ef117c71e82711c89016603b8533207d014e02986408097016483240338002009a011c5890055004e01985570046424c0098cb480671a8c048805d0065004e24885570096004a03bcae30a562b72037c06d006a120c240801e809301b4190831f00de012435d803480df0c84024864080c3424c03485890056161c270800500760182034c03b00ed018652b8a631476122449286410e3a29e201ac0090b2d009e4fe837b141600d4500806913f614ec245840709f61c0441b806f004e27dc022803b13ea27fc1b0915e804f009c0308a090a3601ba030c02706f6282c0028070804f009c4ff803b00dd009e4fc8061004a00d4500848f06f6282c34a807900aa01a4316825713f614ec2038d511f2a1f641ae802703121764503407980d227ec01a8a0106f6282c8548a090dea009403c803b054a27fc4fa848f200901e61bd8a0b0d2e0a944fa406f80c20092034c06113aa0092030c37b14161bd4030403580c20dec505803500de1b642ac89fd00d2036c1bd8071141501be1bd8a0b2126282403890930196282201ac03500c3424c5044035806a27fc1bd8061141500d61bd8a0b00e227ec4fe837b141614f402289f500da00ac2b2837b141605d42a489f70b22164c77c8f3124fa00d4037834321ba3cea034c06913fe282427084890dea009400285bb08e227e45029135020101c637a802480d32824030c6f5009f00ec012404b80221a8c26c818d016a068c090805d0002424c1c9831f009600942bc8397010a148a025c05d00020044849804b0af20e5c042852680271a8c2488557008a013c26c80df002606441bb8cd1072a0284034404f831a0182009c02321260114351816d0922155c36a80df009e068c0c88013072a1ae43aa40698d7201c2019c6a302ce3e7c115912509de44fc019876a80a3166c33e82990d9e12243878068808b0aac02288fd062a03040194045810201e403e85e9008a190402888fc80e70d5c18e839500da019c0ea86c300e61a2a051cf191e5a09cc72940a18cbe07aa04dc6cf0419022e1ba80b8807f19cc01f40478cda011a044c55d02c901be09d81cc80d7287c50b86f5143901760088fae80b7109c8ed8fab0a4d016615182d080a3004401bc3f90b1a1c82009c4df00260f32012c0ab009600dc51580250a5200842ae8a4514ce330c38088370fb21ebc20380b114ea18844de8a710d26084c15d835d088e015201bc025016229d401082a5142e012c533855d148a101c310852900a20df401b87ab088d00de010804b14ce00942ae8a45080e14a401b4051804a02c453a86970096299c010855d148a101c310852900de1ba441880379fee3ddc055402581661b6c53a8a2b004a285c1b0805a804b014402a8a2b0db629d40258a670042424c012803700b22ab45388a030b4a1a4c14c8291015501460288a170db629d4515836300b728ac14d86970096299c0109093004a02ac33d848b1f2a236452285a508de01ca028c021062a0dcc06f404b8042155c36d8a750042155c2489093021205b4515804b06ba0d8450b8313014e0aa2025c0210aae424c248810902da28ac351804b0042155c8498491021205b451581570156009451b805101ea280a025c6d5004a1034031805b00aa29bc12486130a8a280c02581910585013e3008be280971a8c344831d014e1b02011c557004500de0278160804b424c539400f94f6003c536401d803a0dec532401da126298c37a8a5d003a017c52f401d944e424c53186f514ba27545208621000a012c20186170cf200742ec864108c20094526401d944e424c53186790dea2974002804b13aa2904201861700da00ac530861b003a293401284610a92164a012c6cf01ae017412485d111a2015200ec59b2126298c37a8a5d13aa2904002804b0dca296c2df8a4d0c361a4c30b827f004a0c946c4400f800202cc070800f003a424c54083f30c26142c3008a4a803b003c30084f9000a0582007c0e1001e00740008a30803b03741d48405091603943408251006e1f643eb87010fd61eec4148fc700d6129c15c8c77003a2a0201bc0dd03c2464a00ec3552321003e04480e5001e16ac00e87b7006e2fcc51e806b89161c9a01bc01d0f6e1e8c044800f0b5603940f985a9006e0a64340840501c2122c7ff872709e6038c24f841b019e0ae41f488890e0e268c88e80a30116469200ec0e101ca02241918299001e00dc2d481f30b5600743e98921235201ac24584050d02166c36688891ada2a047d28827104a1e9c3dd841b1ffe038c24f83e70ace033c06981f680d7039414c86810b361b34245870f0112003c00e87d32352248420285a90ba213e403587050b7a29fc04d8a65079217940b0409b8b7a29fc27c84ab0d3a190c04d8a1e80d70394007801d05321a042cd86cd09161c3c123848b011216ac07285a903de1a04035849f0f7a1e9c7ff80a104cd01ae34885d109c23fba00ecf970fa62fcc51e85ef0bf601aa007c00f0bf6039c3e9801d17e628f4035c48b0a010076073800f0bf617c407282990d0203843e9859b0d9a122c1d4801d08d63f1c250862f23521c3c06c87ed09621ea43df841b01c6)) (q (ReplayFast.packedGroup 6 0x4c00e8533057620d481489bd005e010405f801a802701cc013837b002201140198361002600f41088028801b002401280210032003402a401980320074016862d008a029446885e70bd217648088063008e11341cf82a7003e02dc91d84c7035e031200cc02100320dec0118a7b005a009c0228a1f0d3a014452c402d8456019c161402386f6011450f80210d0e0cac2ef920300aa1afc1158a7f060200fc176401980e20026010803b000a0074036837b008a01241ca83430012020c0688a3d24fa283a004c06d001201241ca834307260d74016804506f6008c30b80190cf21b74412881f00863dcc0f8915f0062284491f8a14806349f44ea8a3e803301141bd801914f601b40248a53072a0d0c93e402d8d0e16dc2ef8901124a0fd435f8483003d008e022837b00761b3c00880330d2a0a6c011802d0b760cac901804100a9008e018806f0072008a018c4e1082600a2011c59b000a020c03786c30ba2462c0144021809a012c012805900421acc037402180b20084027801d0d4209643528a0d0046288c01882cf144900860118a2300b21a94506804f003a1a8412c82c900aa014c018832b072a008451640598062012c01280591442185c0248045141a013c00e80530046288c04b80310d7e0e542ef85d9144a0d0c05e8259059e1b7202cc04b000a0092027c04b009d014e025806d0049008e029804b004a00c402c8023011d0166025802500a601b401a4053809611c4012404b809601361bd8a3080971bd401840478c5a093480880871965010e50f829b14b21224008867b0ee2010c04d91d10b3629fc53d85d7230e1a1c0f786bf06020af411580268087004435086a514fe287c14d91d0806f00dc0294041a126030a01fd0931aed00f68498a6a8067424c50e4031a12628ba017d09314f900b68498a788053424c52b40218686301a00bca4b14fe0ef4532400d86f6001e4de804500e60004191826f00ae01cc37a80450042001c33e800106460a3c36492630f1e1e343af90290ee20b040068017143d003637a8073000229fa003c0450dea0924137832315fe0b144728b37130e187c105869b001a0bb413d878f207608d43af9029026209f40548309018e001a010c32300e61b646bb400d86be0a6c124861f0efe1df490c800d0416006c0988233061203ac3f987fb0f023e0438187170cb21cdc4c3827d022e0d24063903d084a023200bc77b0532187c124820b0d360bb413d8f8d003602a481d827d22b208cc18180ed018e12ec1ee86fa801301840044011a1262a02007d061085a0f42001c0130bd6004400181d903a2075484986a3002e00040198025008a01ac033800f016e03340e9400fa1260c7c1c6828306ba003c37a8a6b0422295a00bc6a3063a3e7c11580b7002e0904025401187160044005c0670d85000e0ec8199032a065c001804d0016049c010802922c200b402e8000805b0a0402a909300ae081c0b086d1075900a6010800b024e06540cb804d0502000c0c6819903b200a436d8057040e02240b04029832e0252010c195032e01341408003033201dc02a8001012606540cb804d05020664001807700aa000402e800b832a065c0268281000606640e88021001601dc02a8001008e00b40e88195032e013414081990006002c03b80550002011c032400b80160164017400b805200840cb818d033207640e880430002011c005802d81de0b5c1c582d4801707640cc818d032e00a40218001032a013401081d500160d640164029809a074432e866b0ce619940328074804307640108195032e01341408003031a066401e805b0052015401880590c86010c08d803f0cca007417b8533071628c4193804080b306641c140438042190c08d9047008500a602d803d024607640108195032e01341408003031a0664000829f0116481c332805900520514018832706ae0102018c22f1d7209e47134029800200a428a841703f200c202cc059208e01a456e8531158d01a62998535157d016e01e8197009a06541408199000601dc02a9045000100f60ca8197009a0a04001818d033207640e8802f00ee01540008055025203ec077805b04c60d6401e82f480b704a407c80ef1ee900be0e8812901f60764001818d0332016c00086e70db600bc532405b83a204a407c80ef1eea06340e8812901f607640ca8197009a06640ea83590de200b2026c04d06ae016a017c001005e009202dc1990db6065c0ca8d0903b200044db8033008a01341c58003032e06540c6819920f2015c02a805b040e096c06a822100220da202dc05b04ea032202dce471c3e0adc71a404d832e0134179838c809b065c0ca812d042a0e32017c0d50a6614c48238a4a8007000c000831d005e065c1c64043803a14cc8dc4003832e06643788199032a065c017806900aa07540e8818d03b201e4051838d00060c4c8498013025212640164003805e01a402a8195032e07540e88199031a0764012807901460eb42b68569071a058432185c3086e013402d8ccb1c9e393426783f922e2000c021404d871a3ca418f804c80b708bc13980c71e2a3c4c81e805b099e1c6c78781591e2101e61c6823b0b920bcc10f83c300fd01a603388d0805f07540e881970716019c02986c301be00da016c281004200b48238601013a0162016c0bb005a145200cc079171a) (ReplayFast.packedGroup 3 0x280ad0012000c3b58000800700040018007063a002a002c0b3000900261ab834f00030004002c0050d460022003c1d502a200da002c01d000a0094006801300220084003801900a900160ec8565001a004c00884ab004200ac022801b13aa017c01180050586287c00b800f1dd63cbc51c84810906009c182801f002a3cda009c045001a004c0ec807b00aa015c4ea800d0956008400d805f000a0b0c0208027147208a2009c045004a1bd40528013008e0ddc118925080471904004806d0d6200d200dc6a10011003634f800980120034009801986ee2344057809e80270dec008804500661a5c012802100aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25290 : (runProg 6 (evenMask 217) (s25290,get4 s25290 0) p25290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h86 h96 h106 h120 h124
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25290 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z908 86),(R Z4791 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1871,Z5688,Z1871,Z1871⟩,⟨(R u117 Z2743 117),Z6783,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4041 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1176 u88 88),(R Z4903 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u120 Z2073 120),Z5841,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2955 57),(R Z7124 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z436,Z4362,Z436,Z436⟩,⟨Z1394,Z5329,Z1394,Z1394⟩,⟨(R Z2320 u46 46),(R Z6188 u88 88),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3337,(R Z7509 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z666,Z4598,Z666,Z666⟩,⟨(R u79 Z1596 79),Z5486,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2485,(R Z6468 u88 88),Z2485,Z2485⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z4814 u78 78),Z969,Z969⟩,⟨(R Z1949 u46 46),Z5724,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2820 53),Z6904,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z228,Z4228,Z228,Z228⟩,⟨(R u121 Z1270 121),Z5224,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2158 u46 46),Z5990,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7198 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u79 Z526 79),Z4398,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z5388,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6280 u46 46),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3412,(R Z7627 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z742 79),Z4649,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1700 65),Z5530,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6538,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3906,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4850 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1990,(R Z5766 u106 106),Z1990,Z1990⟩,⟨(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128),(R Z6976 u88 88),(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨Z334,Z4260,Z334,Z334⟩,⟨Z1312,Z5260,Z1312,Z1312⟩,⟨Z2212,(R Z6054 u88 88),Z2212,Z2212⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7328 u46 46),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4493,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,Z5422,Z1499,Z1499⟩,⟨(R Z2426 u15 15),Z6350,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3454,Z7760,Z3454,Z3454⟩⟩,⟨⟨Z758,Z4689,Z758,Z758⟩,⟨Z1789,Z5552,Z1789,Z1789⟩,⟨Z2634,(R Z6614 u46 46),Z2634,Z2634⟩,Z3716⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3996 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1110 86),(R Z4871 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2030,Z5797,Z2030,Z2030⟩,⟨(R u121 Z2935 121),(R Z7049 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4306,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1347,Z5290,Z1347,Z1347⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7457 u46 46),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4553 u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1566,Z5455,Z1566,Z1566⟩,⟨(R u79 Z2447 79),Z6422,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3543,(R Z7833 u46 46),Z3543,Z3543⟩⟩,⟨⟨(R u1 Z814 1),(R Z4772 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),Z5579,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2704 120),(R Z6690 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z4797 u78 78),Z926,Z926⟩,⟨(R u117 Z1900 117),Z5700,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),(R (R Z6825 u46 46) u88 88),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4047 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1180 u88 88),Z5207,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u57 Z2086 57),Z5852,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7141 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z461,Z4373,Z461,Z461⟩,⟨(R (R Z1420 u32 32) u60 60),Z5339,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2328,Z6208,Z2328,Z2328⟩,⟨Z3352,(R Z7575 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z677 u46 46),Z4616,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1638 96),Z5492,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2493,(R (R Z6480 u46 46) u88 88),Z2493,Z2493⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R Z4818 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1963,Z5732,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6923,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u86 Z270 86),Z4236,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 Z1277 121),Z5228,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2162 u46 46),Z6006,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3038 121),Z7252,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z543,Z4413,Z543,Z543⟩,⟨Z1458,Z5396,Z1458,Z1458⟩,⟨Z2401,(R Z6304 u88 88),Z2401,Z2401⟩,⟨Z3418,(R Z7655 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),Z4654,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1729,Z5534,Z1729,Z1729⟩,⟨Z2573,Z6562,Z2573,Z2573⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3942,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4857 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2002,(R Z5772 u106 106),Z2002,Z2002⟩,⟨(R u57 Z2920 57),(R Z6997 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4273 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1326,(R Z5268 u106 106),Z1326,Z1326⟩,⟨Z2220,Z6066,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7366 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4512,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1510,Z5426,Z1510,Z1510⟩,⟨(R u79 Z2431 79),Z6370,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3469,Z7779,Z3469,Z3469⟩⟩,⟨⟨(R Z780 u15 15),Z4702,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1808,Z5558,Z1808,Z1808⟩,⟨Z2660,Z6622,Z2660,Z2660⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4009 u78 78) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4878 u78 78),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2058,Z5806,Z2058,Z2058⟩,⟨(R u121 Z2939 121),Z7068,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4312,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,Z5297,Z1355,Z1355⟩,⟨(R Z2268 u60 60),Z6132,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3237,Z7469,Z3237,Z3237⟩⟩,⟨⟨(R u79 Z639 79),(R Z4565 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1580 96),Z5462,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u64 Z2460 64),(R Z6434 u46 46),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3548,(R Z7849 u46 46),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z849 65),(R Z4776 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),Z5661,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z6727 u46 46),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z948,(R Z4802 u78 78),Z948,Z948⟩,⟨(R u117 Z1911 117),(R Z5710 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2752 117) u118 118),Z6853,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R u65 Z206 65),Z4194,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5213,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 Z2121 121),Z5868,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2999,(R Z7159 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4380,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1426 96),Z5371,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2345,Z6222,Z2345,Z2345⟩,⟨Z3373,Z7598,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z734 79),Z4625,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z5501,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨(R Z2503 u128 128),Z6502,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R Z4825 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1973 u118 118),Z5742,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2845 117),Z6940,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4249,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1288,Z5234,Z1288,Z1288⟩,⟨Z2195,Z6018,Z2195,Z2195⟩,⟨(R u124 Z3086 124),(R Z7279 u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4420,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,Z5406,Z1471,Z1471⟩,⟨Z2406,Z6316,Z2406,Z2406⟩,⟨Z3427,(R (R Z7682 u46 46) u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z750 79),Z4668,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1760 u106 106),Z5541,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2584,Z6584,Z2584,Z2584⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3970,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4861 u78 78) u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2010,(R Z5781 u106 106),Z2010,Z2010⟩,⟨(R u57 Z2927 57),(R Z7005 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4286,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1336,(R Z5275 u106 106),Z1336,Z1336⟩,⟨Z2233,Z6076,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7393 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4529,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1530 96),(R Z5444 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u79 Z2436 79),(R Z6404 u88 88),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3489,Z7797,Z3489,Z3489⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4708,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1816,Z5565,Z1816,Z1816⟩,⟨Z2666,Z6642,Z2666,Z2666⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4020 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1134,(R Z4884 u78 78),Z1134,Z1134⟩,⟨(R u120 Z2064 120),Z5817,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2943 121),(R Z7078 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4336,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z5306,Z1373,Z1373⟩,⟨(R u124 Z2278 124),(R Z6153 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3261 u128 128),(R Z7475 u46 46),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z653,(R Z4584 u106 106),Z653,Z653⟩,⟨(R u96 Z1584 96),(R Z5472 u106 106),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u64 Z2464 64),Z6442,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3566⟩,⟨⟨Z873,(R Z4782 u78 78),Z873,Z873⟩,⟨(R u68 Z1854 68),(R Z5670 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),Z6739,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z964,(R Z4807 u78 78),Z964,Z964⟩,⟨Z1924,Z5717,Z1924,Z1924⟩,⟨Z2806,(R Z6878 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z213 65),Z4212,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),Z5217,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z5962,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),(R Z7168 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z517,Z4392,Z517,Z517⟩,⟨(R u96 Z1431 96),(R Z5380 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2377,Z6254,Z2377,Z2377⟩,⟨Z3384,Z7602,Z3384,Z3384⟩⟩,⟨⟨(R u79 Z738 79),Z4641,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u1 Z1668 1),(R Z5522 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2507,(R Z6520 u46 46),Z2507,Z2507⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3886,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R Z4843 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1982,(R Z5753 u106 106),Z1982,Z1982⟩,⟨(R u120 Z2891 120),Z6964,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u79 Z321 79),Z4253,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1305,Z5256,Z1305,Z1305⟩,⟨Z2202,Z6042,Z2202,Z2202⟩,⟨(R u124 Z3094 124),(R Z7320 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4485,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1495,Z5417,Z1495,Z1495⟩,⟨Z2413,(R Z6334 u46 46),Z2413,Z2413⟩,⟨Z3443,(R Z7723 u46 46),Z3443,Z3443⟩⟩,⟨⟨(R u79 Z754 79),Z4676,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1765,(R Z5546 u106 106),Z1765,Z1765⟩,⟨(R Z2608 u118 118),Z6594,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3708⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z3987 u78 78),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1065 117),(R (R Z4867 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2026,Z5790,Z2026,Z2026⟩,⟨(R u121 Z2931 121),Z7013,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4292,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1340,Z5279,Z1340,Z1340⟩,⟨Z2238,(R Z6088 u46 46),Z2238,Z2238⟩,⟨Z3158,Z7439,Z3158,Z3158⟩⟩,⟨⟨Z605,Z4548,Z605,Z605⟩,⟨(R u96 Z1539 96),Z5449,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u79 Z2442 79),Z6412,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3503,(R Z7812 u46 46),Z3503,Z3503⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4732,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u4 Z1825 4),Z5571,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6666,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4025 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,(R Z4892 u78 78),Z1146,Z1146⟩,⟨(R u120 Z2068 120),Z5827,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2951 57),Z7104,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4348,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,Z5316,Z1390,Z1390⟩,⟨Z2295,Z6160,Z2295,Z2295⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64),(R Z7483 u46 46),(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64)⟩⟩,⟨⟨Z658,Z4589,Z658,Z658⟩,⟨(R u96 Z1588 96),Z5479,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u64 Z2474 64),(R Z6460 u88 88),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3574⟩,⟨⟨(R u86 Z895 86),(R Z4787 u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1862 68),Z5674,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),Z6764,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z914,(R Z4792 u78 78),Z914,Z914⟩,⟨(R u53 Z1874 53),Z5691,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),(R Z6789 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4044 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1177 u88 88),Z5193,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u120 Z2076 120),Z5842,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2956 57),(R Z7133 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z440,Z4364,Z440,Z440⟩,⟨Z1397,Z5331,Z1397,Z1397⟩,⟨Z2321,Z6194,Z2321,Z2321⟩,⟨Z3339,(R Z7561 u46 46),Z3339,Z3339⟩⟩,⟨⟨Z669,Z4601,Z669,Z669⟩,⟨(R u79 Z1598 79),Z5487,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2487,(R Z6470 u88 88),Z2487,Z2487⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,(R Z4815 u78 78),Z970,Z970⟩,⟨(R Z1950 u46 46),Z5725,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2821 53),(R Z6913 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z249 u22 22),Z4230,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u121 Z1271 121),(R Z5225 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2159 u46 46),Z5994,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7207,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u79 Z531 79),Z4400,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1447,Z5389,Z1447,Z1447⟩,⟨(R Z2398 u78 78),Z6284,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3413,(R Z7640 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z743 79),Z4650,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1706,Z5531,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6540,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3671⟩⟩,⟨⟨⟨Z88,Z3914,Z88,Z88⟩,⟨(R u68 Z1016 68),(R Z4851 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1995,(R Z5767 u106 106),Z1995,Z1995⟩,⟨(R u57 Z2916 57),(R (R Z6978 u46 46) u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4265,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1313,Z5261,Z1313,Z1313⟩,⟨Z2213,(R Z6056 u88 88),Z2213,Z2213⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7339 u46 46) u88 88),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4505,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1500,Z5423,Z1500,Z1500⟩,⟨Z2428,(R Z6354 u88 88),Z2428,Z2428⟩,⟨Z3455,(R Z7763 u46 46),Z3455,Z3455⟩⟩,⟨⟨Z771,Z4690,Z771,Z771⟩,⟨Z1799,Z5553,Z1799,Z1799⟩,⟨Z2635,(R Z6616 u46 46),Z2635,Z2635⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4001 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1119 86),(R Z4874 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2032,Z5800,Z2032,Z2032⟩,⟨(R u121 Z2936 121),Z7053,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z384 u88 88),Z4308,(R Z384 u88 88),(R Z384 u88 88)⟩,⟨Z1349,Z5291,Z1349,Z1349⟩,⟨Z2243,Z6118,Z2243,Z2243⟩,⟨(R (R Z3208 u118 118) u128 128),Z7463,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4556 u106 106),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1568,Z5456,Z1568,Z1568⟩,⟨Z2448,Z6424,Z2448,Z2448⟩,⟨Z3545,Z7834,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z840 65),(R Z4773 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),Z5580,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2705 120),(R Z6692 u46 46),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R Z4798 u78 78),Z935,Z935⟩,⟨(R u117 Z1903 117),Z5707,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),(R Z6844 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4048 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1181,Z5210,Z1181,Z1181⟩,⟨(R u57 Z2089 57),Z5855,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2977 121),(R Z7148 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4374,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1421 96),Z5356,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2330,Z6214,Z2330,Z2330⟩,⟨Z3353,(R Z7593 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R Z678 u46 46),Z4618,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u96 Z1644 96),Z5493,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2495,(R Z6482 u88 88),Z2495,Z2495⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R Z4819 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1965,Z5736,Z1965,Z1965⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6928 u46 46),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z276 u78 78),Z4245,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1279 121),Z5229,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨(R u121 Z3039 121),(R Z7253 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z546,Z4414,Z546,Z546⟩,⟨Z1459,Z5397,Z1459,Z1459⟩,⟨Z2402,Z6310,Z2402,Z2402⟩,⟨Z3422,(R (R Z7656 u46 46) u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z747 79),Z4656,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1734,Z5536,Z1734,Z1734⟩,⟨Z2576,Z6570,Z2576,Z2576⟩,Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3950,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4858 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2003,(R Z5773 u106 106),Z2003,Z2003⟩,⟨(R u57 Z2921 57),Z6998,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4277,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1328,(R Z5269 u106 106),Z1328,Z1328⟩,⟨Z2221,Z6068,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7380,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4513 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1519,Z5429,Z1519,Z1519⟩,⟨Z2432,(R Z6388 u46 46),Z2432,Z2432⟩,⟨Z3470,(R Z7783 u46 46),Z3470,Z3470⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4704,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1813,Z5559,Z1813,Z1813⟩,⟨Z2661,Z6634,Z2661,Z2661⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4012 u78 78) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z4881 u78 78),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u120 Z2059 120),Z5809,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2940 121),Z7071,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4314,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5301,Z1358,Z1358⟩,⟨(R u124 Z2274 124),Z6134,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3258 u128 128),(R Z7470 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4566 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1581 96),Z5463,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2461,(R Z6436 u46 46),Z2461,Z2461⟩,Z3550⟩,⟨⟨(R u65 Z851 65),(R Z4777 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1848 68),(R Z5663 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),Z6732,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z952,(R Z4804 u78 78),Z952,Z952⟩,⟨(R u117 Z1913 117),(R Z5712 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),(R Z6865 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4196,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),Z5214,(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨(R u121 Z2123 121),Z5954,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),Z7160,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4381 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z5372,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨Z2346,Z6224,Z2346,Z2346⟩,⟨Z3375,Z7599,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z735 79),Z4626,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),Z5502,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨(R Z2504 u128 128),Z6506,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3883,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4839 u78 78) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1974 u118 118),Z5745,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2846 117),(R Z6942 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z306 u15 15),Z4250,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1299,(R Z5248 u106 106),Z1299,Z1299⟩,⟨Z2196,Z6020,Z2196,Z2196⟩,⟨(R u124 Z3088 124),(R Z7287 u46 46),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4473 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,Z5407,Z1472,Z1472⟩,⟨Z2407,Z6318,Z2407,Z2407⟩,⟨Z3428,(R Z7693 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z751 79),Z4672,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1761,(R Z5542 u106 106),Z1761,Z1761⟩,⟨Z2585,(R Z6586 u46 46),Z2585,Z2585⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4862 u78 78) u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2012,(R Z5782 u106 106),Z2012,Z2012⟩,⟨(R u57 Z2928 57),Z7006,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4288,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1337,(R Z5276 u106 106),Z1337,Z1337⟩,⟨Z2234,Z6078,Z2234,Z2234⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7419 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4530,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u86 Z1531 86),Z5445,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u79 Z2437 79),Z6406,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3491,Z7800,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z791 79),Z4729,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1817,Z5566,Z1817,Z1817⟩,⟨(R (R Z2692 u56 56) u60 60),Z6644,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4021 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,(R Z4887 u78 78),Z1135,Z1135⟩,⟨Z2065,Z5821,Z2065,Z2065⟩,⟨(R u121 Z2944 121),Z7079,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4344,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,Z5312,Z1375,Z1375⟩,⟨(R u124 Z2285 124),(R Z6154 u46 46),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3263,Z7476,Z3263,Z3263⟩⟩,⟨⟨Z654,(R Z4585 u106 106),Z654,Z654⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5473,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u64 Z2471 64),(R Z6450 u88 88),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3568⟩,⟨⟨Z879,(R Z4783 u78 78),Z879,Z879⟩,⟨(R u68 Z1857 68),(R Z5671 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),(R Z6744 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,(R Z4808 u78 78),Z966,Z966⟩,⟨(R Z1945 u46 46),Z5718,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2817 53),(R Z6879 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4213 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1248 57),Z5220,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2138,Z5966,Z2138,Z2138⟩,⟨(R u57 Z3014 57),Z7170,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4394,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1432 96),(R Z5381 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2388,Z6260,Z2388,Z2388⟩,⟨Z3385,Z7609,Z3385,Z3385⟩⟩,⟨⟨(R u79 Z739 79),Z4644,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u65 Z1689 65),Z5523,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6524,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3888,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4847 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1984,(R Z5754 u106 106),Z1984,Z1984⟩,⟨(R (R u120 (R Z2906 u118 118) 120) u128 128),(R Z6967 u46 46),(R (R u120 (R Z2906 u118 118) 120) u128 128),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u79 Z322 79),Z4254,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1309,Z5257,Z1309,Z1309⟩,⟨Z2204,Z6044,Z2204,Z2204⟩,⟨(R u124 Z3098 124),Z7321,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4488,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1496,Z5419,Z1496,Z1496⟩,⟨Z2415,(R Z6336 u46 46),Z2415,Z2415⟩,⟨Z3445,(R Z7727 u46 46),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z755 79),Z4685,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1773,(R Z5549 u106 106),Z1773,Z1773⟩,⟨(R Z2611 u118 118),Z6602,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z3992 u78 78),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 Z1067 117),(R Z4868 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2027,Z5794,Z2027,Z2027⟩,⟨(R u121 Z2932 121),(R Z7018 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4293,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1341,Z5283,Z1341,Z1341⟩,⟨Z2239,Z6092,Z2239,Z2239⟩,⟨(R u64 Z3173 64),(R Z7440 u46 46),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z607,Z4549,Z607,Z607⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5452,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u79 Z2443 79),Z6414,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3538,(R Z7819 u46 46),Z3538,Z3538⟩⟩,⟨⟨(R u96 Z803 96),(R Z4768 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1827 4),Z5572,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2698 120),(R Z6674 u46 46),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4028 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,(R Z4893 u78 78),Z1151,Z1151⟩,⟨(R u120 Z2070 120),Z5830,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2952 57),(R (R Z7114 u46 46) u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4349,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5320,Z1391,Z1391⟩,⟨(R Z2316 u46 46),Z6182,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3321,(R Z7484 u46 46),Z3321,Z3321⟩⟩,⟨⟨Z660,Z4592,Z660,Z660⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5480,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2481,(R Z6462 u88 88),Z2481,Z2481⟩,Z3575⟩,⟨⟨(R u86 Z897 86),(R Z4788 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1863 68),Z5678,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),Z6769,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3808,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R Z4793 u78 78),Z917,Z917⟩,⟨(R u53 Z1879 53),Z5692,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),Z6790,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z175,(R Z4045 u78 78),Z175,Z175⟩,⟨(R Z1178 u88 88),Z5194,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2078,Z5845,Z2078,Z2078⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7134,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z450,Z4366,Z450,Z450⟩,⟨(R Z1415 u32 32),Z5333,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2322,Z6202,Z2322,Z2322⟩,⟨Z3341,(R Z7568 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R Z675 u46 46),Z4613,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 Z1633 96),Z5488,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2489,(R Z6474 u88 88),Z2489,Z2489⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R (R Z4816 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1954,Z5730,Z1954,Z1954⟩,⟨(R u53 Z2822 53),Z6919,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z250,Z4232,Z250,Z250⟩,⟨(R u121 Z1274 121),Z5226,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2160,Z5998,Z2160,Z2160⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7244 u46 46),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u79 Z532 79),Z4402,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1448,Z5390,Z1448,Z1448⟩,⟨(R (R Z2399 u78 78) u106 106),Z6298,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3415,(R (R Z7648 u46 46) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z744 79),Z4652,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,(R Z5532 u106 106),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6542,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3930,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1018 u88 88),(R Z4852 u78 78),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1998,(R Z5768 u106 106),Z1998,Z1998⟩,⟨(R u57 Z2917 57),(R Z6979 u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4266,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1316,Z5266,Z1316,Z1316⟩,⟨Z2216,Z6060,Z2216,Z2216⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7349 u46 46),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4508,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1506,Z5424,Z1506,Z1506⟩,⟨Z2429,Z6358,Z2429,Z2429⟩,⟨Z3456,(R Z7772 u46 46),Z3456,Z3456⟩⟩,⟨⟨Z773,Z4692,Z773,Z773⟩,⟨Z1802,Z5554,Z1802,Z1802⟩,⟨Z2639,Z6618,Z2639,Z2639⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4004 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R Z4875 u78 78),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨(R Z2055 u56 56),Z5801,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2937 121),Z7058,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z387,Z4309,Z387,Z387⟩,⟨Z1352,Z5292,Z1352,Z1352⟩,⟨(R Z2266 u60 60),(R Z6122 u88 88),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3211,(R Z7464 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z637 79),(R Z4557 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1571,Z5457,Z1571,Z1571⟩,⟨Z2454,Z6430,Z2454,Z2454⟩,⟨Z3546,(R Z7837 u46 46),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4774 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),Z5586,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2707 124),Z6716,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R Z4799 u78 78),Z938,Z938⟩,⟨(R u117 Z1905 117),(R Z5708 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2750 117),Z6845,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4189,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5211,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u57 Z2093 57),Z5856,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2979 121),Z7149,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4376,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u124 Z1424 124),Z5361,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2342,(R Z6218 u46 46),Z2342,Z2342⟩,⟨Z3355,Z7594,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z732 79),Z4620,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5497,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2498,(R Z6484 u88 88),Z2498,Z2498⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z4820 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1968,Z5737,Z1968,Z1968⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6933,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z281,Z4246,Z281,Z281⟩,⟨(R u121 Z1280 121),Z5230,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2190,(R Z6014 u46 46),Z2190,Z2190⟩,⟨(R u121 Z3040 121),Z7254,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4416,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1469,Z5401,Z1469,Z1469⟩,⟨Z2403,Z6312,Z2403,Z2403⟩,⟨Z3424,(R Z7657 u88 88),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z748 79),Z4665,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1735,Z5537,Z1735,Z1735⟩,⟨Z2581,Z6576,Z2581,Z2581⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3954,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4859 u78 78) u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2004,(R Z5777 u106 106),Z2004,Z2004⟩,⟨(R u57 Z2922 57),Z7003,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4281,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1331,(R Z5270 u106 106),Z1331,Z1331⟩,⟨Z2222,Z6070,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7384 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4520,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1527 96),Z5430,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2433,Z6394,Z2433,Z2433⟩,⟨Z3471,(R Z7787 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4705,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1814,Z5561,Z1814,Z1814⟩,⟨Z2663,(R Z6638 u46 46),Z2663,Z2663⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4016 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R Z4882 u78 78),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2061,Z5810,Z2061,Z2061⟩,⟨(R u121 Z2941 121),Z7072,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4316,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1363,Z5302,Z1363,Z1363⟩,⟨Z2275,Z6138,Z2275,Z2275⟩,⟨(R Z3259 u128 128),Z7471,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4569 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5466 u106 106),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u64 Z2462 64),Z6438,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3563⟩,⟨⟨Z859,(R Z4778 u78 78),Z859,Z859⟩,⟨(R u68 Z1851 68),(R Z5665 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2722 53),Z6733,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z954,(R Z4805 u78 78),Z954,Z954⟩,⟨(R u117 Z1914 117),(R Z5715 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),Z6866,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4198,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1235,Z5215,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5956,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),(R Z7163 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4384 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u124 Z1429 124),(R Z5375 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2347,Z6234,Z2347,Z2347⟩,⟨Z3376,Z7600,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z736 79),Z4628,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z5508,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R Z2505 u128 128),Z6508,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3606⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3884,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R Z4840 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1976 u118 118),Z5746,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u117 Z2847 117),Z6956,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z315 79),Z4251,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1300,Z5249,Z1300,Z1300⟩,⟨Z2198,Z6032,Z2198,Z2198⟩,⟨(R u124 Z3092 124),Z7297,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4477,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1473,Z5410,Z1473,Z1473⟩,⟨Z2409,Z6326,Z2409,Z2409⟩,⟨Z3430,Z7709,Z3430,Z3430⟩⟩,⟨⟨(R u79 Z752 79),Z4673,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1762 u106 106),(R Z5544 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2601,(R Z6588 u46 46),Z2601,Z2601⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z3984 u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1062 117),(R (R Z4863 u78 78) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2024,(R Z5788 u106 106),Z2024,Z2024⟩,⟨(R u57 Z2929 57),Z7009,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4289,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1338,Z5277,Z1338,Z1338⟩,⟨Z2236,Z6084,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7428 u88 88),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z595,Z4533,Z595,Z595⟩,⟨(R u86 Z1535 86),Z5446,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2438,Z6408,Z2438,Z2438⟩,⟨Z3500,(R Z7804 u46 46),Z3500,Z3500⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4730,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1818,Z5567,Z1818,Z1818⟩,⟨(R u120 Z2693 120),Z6654,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4023 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1137,(R Z4888 u78 78),Z1137,Z1137⟩,⟨(R u120 Z2066 120),Z5822,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2945 121),Z7084,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4345,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,Z5313,Z1388,Z1388⟩,⟨(R u124 Z2287 124),(R Z6156 u46 46),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u64 Z3267 64),(R Z7479 u46 46),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z655,(R Z4586 u106 106),Z655,Z655⟩,⟨(R u96 Z1586 96),Z5474,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2472,(R Z6452 u88 88),Z2472,Z2472⟩,Z3569⟩,⟨⟨(R Z885 u22 22),(R Z4784 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1859 68),Z5672,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z6745,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,(R Z4811 u78 78),Z967,Z967⟩,⟨(R Z1946 u46 46),Z5719,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2818 53),(R Z6897 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4220,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1265 121),Z5221,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z5970,Z2151,Z2151⟩,⟨(R u57 Z3015 57),Z7175,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z523,Z4396,Z523,Z523⟩,⟨(R u124 (R u96 Z1433 96) 124),Z5382,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R Z2395 u106 106),Z6262,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3386,(R Z7614 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z740 79),Z4646,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u65 Z1694 65),Z5525,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6526,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3889,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4848 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1985,(R Z5759 u106 106),Z1985,Z1985⟩,⟨(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),Z6968,(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u79 Z327 79),Z4257,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1310,(R Z5258 u106 106),Z1310,Z1310⟩,⟨Z2207,Z6050,Z2207,Z2207⟩,⟨(R (R u124 Z3099 124) u128 128),Z7323,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4489,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1497,Z5420,Z1497,Z1497⟩,⟨Z2418,Z6338,Z2418,Z2418⟩,⟨Z3446,Z7749,Z3446,Z3446⟩⟩,⟨⟨(R u79 Z756 79),Z4686,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1782,(R Z5550 u106 106),Z1782,Z1782⟩,⟨Z2618,Z6606,Z2618,Z2618⟩,Z3712⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3993 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z4869 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2028,Z5795,Z2028,Z2028⟩,⟨(R u121 Z2933 121),Z7028,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4294,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1343,Z5284,Z1343,Z1343⟩,⟨Z2240,Z6106,Z2240,Z2240⟩,⟨(R Z3183 u46 46),(R Z7449 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z609,Z4550,Z609,Z609⟩,⟨Z1553,Z5453,Z1553,Z1553⟩,⟨(R u79 Z2445 79),Z6416,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3539,Z7824,Z3539,Z3539⟩⟩,⟨⟨(R u96 Z804 96),(R Z4769 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1828 4),Z5575,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2699 120),(R Z6676 u46 46),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4029 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1155,(R Z4896 u78 78),Z1155,Z1155⟩,⟨Z2071,Z5837,Z2071,Z2071⟩,⟨(R u57 Z2953 57),(R Z7115 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4352,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,Z5325,Z1392,Z1392⟩,⟨(R Z2318 u46 46),Z6184,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3331,Z7499,Z3331,Z3331⟩⟩,⟨⟨Z663,Z4596,Z663,Z663⟩,⟨(R u79 Z1593 79),Z5481,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2482,(R Z6464 u88 88),Z2482,Z2482⟩,Z3577⟩,⟨⟨(R u86 Z901 86),(R (R Z4789 u78 78) u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1864 68),Z5679,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),(R Z6775 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3809,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R Z4794 u78 78),Z922,Z922⟩,⟨(R u53 Z1885 53),Z5697,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),(R Z6814 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4046 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1179 u88 88),Z5206,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2083,Z5846,Z2083,Z2083⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7137,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z459,Z4368,Z459,Z459⟩,⟨(R (R Z1419 u32 32) u60 60),Z5338,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2325,Z6206,Z2325,Z2325⟩,⟨Z3351,(R (R Z7574 u46 46) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z676 u46 46),Z4614,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u96 Z1635 96),Z5489,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2491,(R (R Z6478 u46 46) u88 88),Z2491,Z2491⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z4817 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1961,Z5731,Z1961,Z1961⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6920 u88 88),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u86 Z264 86),Z4233,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 Z1276 121),Z5227,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2161 u46 46),Z6002,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3037 121),Z7250,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4404,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1450,Z5395,Z1450,Z1450⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6302 u88 88),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3417,(R Z7649 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z745 79),Z4653,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1726,Z5533,Z1726,Z1726⟩,⟨Z2560,Z6552,Z2560,Z2560⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3938,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R Z4853 u78 78),Z1023,Z1023⟩,⟨Z2001,(R Z5769 u106 106),Z2001,Z2001⟩,⟨(R u57 Z2918 57),Z6989,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4270,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1319,Z5267,Z1319,Z1319⟩,⟨Z2219,Z6062,Z2219,Z2219⟩,⟨Z3105,(R Z7358 u46 46),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z581 68),Z4509,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,Z5425,Z1507,Z1507⟩,⟨Z2430,Z6362,Z2430,Z2430⟩,⟨Z3458,Z7773,Z3458,Z3458⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4701,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1805,Z5557,Z1805,Z1805⟩,⟨Z2649,Z6620,Z2649,Z2649⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4008 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z4876 u78 78),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2057,Z5805,Z2057,Z2057⟩,⟨(R u121 Z2938 121),(R Z7064 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4310,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1353,Z5296,Z1353,Z1353⟩,⟨(R Z2267 u60 60),Z6130,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u64 Z3221 64),Z7468,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4564 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5458,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2459,Z6432,Z2459,Z2459⟩,⟨Z3547,(R Z7843 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z845 65),(R Z4775 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),Z5654,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z6719 u88 88),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z941,(R Z4801 u78 78),Z941,Z941⟩,⟨(R u117 Z1909 117),(R Z5709 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),(R Z6852 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4190,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R (R Z1204 u22 22) u32 32) u56 56),(R Z5212 u106 106),(R (R (R Z1204 u22 22) u32 32) u56 56),(R (R (R Z1204 u22 22) u32 32) u56 56)⟩,⟨(R u57 Z2095 57),Z5862,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2981 121),Z7155,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4378,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1425 96),Z5362,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2344,(R Z6220 u46 46),Z2344,Z2344⟩,⟨Z3357,Z7597,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z733 79),Z4624,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5498,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2501 u128 128),Z6494,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R Z4824 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1971 u118 118),Z5741,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u117 Z2844 117),(R Z6934 u88 88),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z302 u15 15),Z4248,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1282,Z5233,Z1282,Z1282⟩,⟨Z2194,(R Z6016 u46 46),Z2194,Z2194⟩,⟨(R u121 Z3041 121),(R Z7274 u46 46),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4418,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1470,Z5402,Z1470,Z1470⟩,⟨Z2404,Z6314,Z2404,Z2404⟩,⟨Z3425,(R (R Z7669 u46 46) u88 88),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z749 79),Z4666,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1750,Z5540,Z1750,Z1750⟩,⟨Z2582,Z6582,Z2582,Z2582⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3966,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4860 u78 78) u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2008,(R Z5778 u106 106),Z2008,Z2008⟩,⟨(R u57 Z2926 57),Z7004,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4285,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1335,(R Z5272 u106 106),Z1335,Z1335⟩,⟨Z2224,Z6072,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7392 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4528,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5443,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u79 Z2434 79),(R Z6402 u88 88),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3472,(R Z7791 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R Z784 u32 32),Z4706,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1815,Z5564,Z1815,Z1815⟩,⟨Z2665,(R Z6640 u46 46),Z2665,Z2665⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4017 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1129,(R Z4883 u78 78),Z1129,Z1129⟩,⟨(R u120 Z2062 120),Z5816,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2942 121),Z7077,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4329 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1367,Z5305,Z1367,Z1367⟩,⟨(R u124 Z2276 124),Z6150,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3260 u128 128),Z7474,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4581 u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1583 96),(R Z5471 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2463,Z6440,Z2463,Z2463⟩,Z3564⟩,⟨⟨Z864,(R Z4779 u78 78),Z864,Z864⟩,⟨(R u68 Z1853 68),(R Z5666 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),Z6738,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R Z4806 u78 78),Z961,Z961⟩,⟨(R u117 Z1917 117),(R Z5716 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),(R Z6874 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4200,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),Z5216,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z5958,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3012 57),(R Z7167 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4388,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u124 Z1430 124),(R Z5376 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2376,(R Z6246 u88 88),Z2376,Z2376⟩,⟨Z3382,(R Z7601 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z737 79),Z4629,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u1 Z1663 1),Z5521,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u128 128),(R Z6518 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3885,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R Z4842 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1977,Z5752,Z1977,Z1977⟩,⟨(R u117 Z2848 117),Z6961,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z316 79),Z4252,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1302,Z5251,Z1302,Z1302⟩,⟨Z2200,Z6036,Z2200,Z2200⟩,⟨(R u124 Z3093 124),(R Z7303 u46 46),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4480,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1479,Z5411,Z1479,Z1479⟩,⟨Z2412,Z6330,Z2412,Z2412⟩,⟨Z3441,(R Z7714 u46 46),Z3441,Z3441⟩⟩,⟨⟨(R u79 Z753 79),Z4674,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1764 u106 106),(R Z5545 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2607 u118 118),Z6592,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3985 u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1064 117),(R (R Z4866 u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2025,Z5789,Z2025,Z2025⟩,⟨(R u121 Z2930 121),Z7010,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4290,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1339,Z5278,Z1339,Z1339⟩,⟨Z2237,(R Z6086 u46 46),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7430 u46 46) u88 88),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z599,Z4545,Z599,Z599⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5447,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R u79 Z2440 79),Z6410,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3501,Z7805,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z793 79),Z4731,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1822 4),Z5570,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2694 124),(R Z6658 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4024 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1139,(R Z4889 u78 78),Z1139,Z1139⟩,⟨Z2067,Z5826,Z2067,Z2067⟩,⟨Z2946,(R Z7103 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z424 65),Z4346,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,Z5315,Z1389,Z1389⟩,⟨(R Z2290 u106 106),Z6158,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 (R (R (R Z3286 u32 32) u56 56) u60 60) 64),Z7480,(R u64 (R (R (R Z3286 u32 32) u56 56) u60 60) 64),(R u64 (R (R (R Z3286 u32 32) u56 56) u60 60) 64)⟩⟩,⟨⟨Z657,(R Z4588 u106 106),Z657,Z657⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5476,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u64 Z2473 64),(R Z6458 u88 88),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3570⟩,⟨⟨(R Z887 u22 22),(R Z4785 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1860 68),Z5673,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),(R Z6760 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,(R Z4812 u78 78),Z968,Z968⟩,⟨Z1947,Z5723,Z1947,Z1947⟩,⟨(R u53 Z2819 53),Z6898,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z225,Z4226,Z225,Z225⟩,⟨(R u121 Z1268 121),Z5223,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2157 u46 46),(R Z5982 u88 88),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7184 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u79 Z525 79),Z4397,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z5383,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6278 u46 46),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3388,(R Z7619 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u79 Z741 79),Z4648,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u65 Z1698 65),Z5527,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6534,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3890,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4849 u78 78) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1986,(R Z5760 u106 106),Z1986,Z1986⟩,⟨(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128),(R Z6972 u88 88),(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨Z330,Z4258,Z330,Z330⟩,⟨Z1311,Z5259,Z1311,Z1311⟩,⟨Z2210,Z6052,Z2210,Z2210⟩,⟨(R (R u124 Z3100 124) u128 128),Z7325,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4490,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1498,(R Z5421 u106 106),Z1498,Z1498⟩,⟨(R Z2423 u15 15),Z6340,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3451,Z7751,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z757 79),Z4688,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1787,Z5551,Z1787,Z1787⟩,⟨Z2623,Z6610,Z2623,Z2623⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3994 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1108 86),(R Z4870 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2029,Z5796,Z2029,Z2029⟩,⟨(R u121 Z2934 121),(R Z7031 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4305,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1346,Z5285,Z1346,Z1346⟩,⟨Z2241,Z6110,Z2241,Z2241⟩,⟨(R (R Z3205 u118 118) u128 128),Z7450,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R Z620 u15 15),Z4552,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1564,(R Z5454 u106 106),Z1564,Z1564⟩,⟨(R u79 Z2446 79),Z6418,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3540,(R Z7827 u46 46),Z3540,Z3540⟩⟩,⟨⟨Z811,(R Z4770 u78 78),Z811,Z811⟩,⟨(R u4 Z1831 4),Z5576,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6678,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4032 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1172,(R Z4897 u78 78),Z1172,Z1172⟩,⟨(R u120 Z2072 120),Z5838,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2954 57),Z7123,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4361,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z5326,Z1393,Z1393⟩,⟨(R Z2319 u46 46),(R Z6186 u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3335,(R (R Z7508 u46 46) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z664,Z4597,Z664,Z664⟩,⟨(R u79 Z1595 79),Z5482,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2484,(R Z6466 u88 88),Z2484,Z2484⟩,Z3579⟩,⟨⟨(R u86 Z903 86),(R Z4790 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1865,Z5687,Z1865,Z1865⟩,⟨(R u117 Z2742 117),(R Z6781 u88 88),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25290 ok25290)
