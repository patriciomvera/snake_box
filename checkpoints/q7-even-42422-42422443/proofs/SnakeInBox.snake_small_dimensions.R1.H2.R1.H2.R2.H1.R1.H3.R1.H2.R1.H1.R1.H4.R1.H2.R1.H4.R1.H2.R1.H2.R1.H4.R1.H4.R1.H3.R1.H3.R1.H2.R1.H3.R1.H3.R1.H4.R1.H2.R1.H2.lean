import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s22652 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981886982274367546) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 9298185936127558189114) (lf 3288670247) (lf 3288670247)) (node (lf 6107586627) (lf 7231790287708884205582) (lf 6107586627) (lf 6107586627)) (lf 8523800631)) (node (node (lf 1646761) (lf 1135043454465704056) (lf 1646761) (lf 1646761)) (node (lf 7010555477762724118670) (lf 9298194966416557129828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 191321466445914) (lf 8560226080294565445652) (lf 191321466445914) (lf 191321466445914)) (lf 3383707)) (node (node (lf 12013707411) (lf 9298239971626505338924) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 1022405086409916438) (lf 12416622761) (lf 12416622761)) (node (lf 135805324288199) (lf 104464342548512) (lf 135805324288199) (lf 135805324288199)) (lf 3547567)) (node (node (lf 87971266199692) (lf 8265123228703135580212) (lf 87971266199692) (lf 87971266199692)) (node (lf 4899528773) (lf 138000520937520) (lf 4899528773) (lf 4899528773)) (node (lf 2072813) (lf 114361960628284) (lf 2072813) (lf 2072813)) (lf 3441023))) (node (node (node (lf 1335431) (lf 131950455947342) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 1117012562409111630) (lf 12416589993) (lf 12416589993)) (node (lf 16443449493) (lf 6493974567954688507918) (lf 16443449493) (lf 16443449493)) (lf 136905775456473)) (node (node (lf 1155085) (lf 8412526040109193527340) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 1022399588180606988) (lf 11879702701) (lf 11879702701)) (node (lf 745551) (lf 747680005542428694) (lf 745551) (lf 745551)) (lf 3293455)) (node (node (lf 12147925139) (lf 7896044228741662457902) (lf 12147925139) (lf 12147925139)) (node (lf 33539064504365) (lf 1022413882771505178) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642313) (lf 8560226086891635212320) (lf 66528037642313) (lf 66528037642313)) (lf 3342673)) (node (node (lf 6509830169) (lf 9298239976024551850036) (lf 6509830169) (lf 6509830169)) (node (lf 15638012101) (lf 107758783856700) (lf 15638012101) (lf 15638012101)) (lf 17114718383) (lf 1116987274514333740))) (node (node (node (lf 1613957) (lf 1117012563281772634) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 1144052852273938510) (lf 12550758563) (lf 12550758563)) (node (lf 119311441649815) (lf 936853185627815950) (lf 119311441649815) (lf 119311441649815)) (lf 1007675)) (node (node (lf 783705509597364358) (lf 8043618180232095678508) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 837768498751226002) (lf 1022399588314824718) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287299617) (lf 882809990636142614) (lf 53332287299617) (lf 53332287299617)) (lf 3227941)) (node (node (lf 2214797335) (lf 8486529190285791756334) (lf 2214797335) (lf 2214797335)) (node (lf 1515697) (lf 124807321747488) (lf 1515697) (lf 1515697)) (node (lf 9150666052579047833768) (lf 8560081975002093977638) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211625)) (node (node (lf 1351717) (lf 1080987063388209206) (lf 1351717) (lf 1351717)) (node (lf 15906513037) (lf 124807723843652) (lf 15906513037) (lf 15906513037)) (lf 2023669) (lf 1135002772535476270))) (node (node (node (lf 598041) (lf 1135032458745249797) (lf 598041) (lf 598041)) (node (lf 1062946280693907596) (lf 9371954915616207143002) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564384921) (lf 8560009907512451268628) (lf 14564384921) (lf 14564384921)) (lf 17114800369)) (node (node (lf 10805715087) (lf 9150548925446248644652) (lf 10805715087) (lf 10805715087)) (node (lf 1098979476296319124) (lf 1022401787740766228) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 107598678076773038304280644) (lf 738678303845810208) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260721)) (node (node (lf 12416458905) (lf 1144013269854765108) (lf 12416458905) (lf 12416458905)) (node (lf 1614019) (lf 1022435873675477028) (lf 1614019) (lf 1614019)) (node (lf 1859755) (lf 972874282441343024) (lf 1859755) (lf 1859755)) (lf 3375481)) (node (node (lf 8412526040113757855876) (lf 1035930175722340410) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 62128917192777) (lf 855766401967898636) (lf 62128917192777) (lf 62128917192777)) (lf 8389566517) (lf 1144013269854748677)))) (node (node (node (node (lf 155659) (lf 1035930177937129530) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 9298276008120105762874) (lf 3825541157) (lf 3825541157)) (node (lf 1728707) (lf 5903633721598635327502) (lf 1728707) (lf 1728707)) (lf 16712130791)) (node (node (lf 1812045835) (lf 1144052852743716988) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715618958) (lf 9372063007504822370404) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8523620443) (lf 693636810013884438) (lf 8523620443) (lf 8523620443)) (lf 3260681)) (node (node (lf 14161207443) (lf 810743594062610478) (lf 14161207443) (lf 14161207443)) (node (lf 1116994424494424216) (lf 1022418280549646358) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076870068535266394278) (lf 882809991307231264) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260741)) (node (node (lf 10738630796) (lf 8486511179185817124916) (lf 10738630796) (lf 10738630796)) (node (lf 5436416069) (lf 1022435874480783408) (lf 5436416069) (lf 5436416069)) (node (lf 8523751535) (lf 114355383959612) (lf 8523751535) (lf 8523751535)) (lf 810742494416699399))) (node (node (node (lf 1597579) (lf 138547391594574) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1117015860944044110) (lf 1400875) (lf 1400875)) (node (lf 134154915823764) (lf 7674566188674247294990) (lf 134154915823764) (lf 134154915823764)) (lf 16712114393)) (node (node (lf 1206988890464952324) (lf 9297969755648862617644) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 11879686289) (lf 1022408384273760268) (lf 11879686289) (lf 11879686289)) (node (lf 1040471) (lf 855780696290361366) (lf 1040471) (lf 1040471)) (lf 3277077)) (node (node (lf 1482901) (lf 1008901980485697582) (lf 1482901) (lf 1482901)) (node (lf 1423171021246464044) (lf 1022425977399590938) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 108807751488355205487591464) (lf 855780697229885476) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3293529)) (node (node (lf 15100813465) (lf 1116994970222805046) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 114355853721660) (lf 1663051) (lf 1663051)) (lf 13577312605488510992432) (lf 1144008872412823596))) (node (node (node (lf 319495) (lf 1144034161180262490) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 9371927891819419615318) (lf 33538393350181) (lf 33538393350181)) (node (lf 1108004270019068054) (lf 6493929535256949604372) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2056379)) (node (node (lf 1187857) (lf 9150422824656682041388) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1022413881966198798) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206689) (lf 891795195766030358) (lf 15101206689) (lf 15101206689)) (lf 3211559)) (node (node (lf 3825410069) (lf 9371972905825460846638) (lf 3825410069) (lf 3825410069)) (node (lf 1597507) (lf 1022431475360464928) (lf 1597507) (lf 1597507)) (node (lf 909355) (lf 1044926379994873894) (lf 909355) (lf 909355)) (lf 3342697)) (node (node (lf 88255274378863047984037892) (lf 1117018059967332406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1062963874826322060) (lf 1044959921408114758) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 2023651) (lf 1144009971924451374))) (node (node (node (lf 1253511) (lf 1144039658604183652) (lf 1253511) (lf 1253511)) (node (lf 26941189316623) (lf 9150621008329054142554) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711885001) (lf 6789194534027151147028) (lf 16711885001) (lf 16711885001)) (lf 2089185)) (node (node (lf 11879456909) (lf 8855419034664868462636) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 1022413882368851988) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705812644037) (lf 855775199403229216) (lf 134705812644037) (lf 134705812644037)) (lf 3424567)) (node (node (lf 6107389979) (lf 8264979113515059462196) (lf 6107389979) (lf 6107389979)) (node (lf 1876165) (lf 1022418281623388198) (lf 1876165) (lf 1876165)) (node (lf 7584194661) (lf 1044939578966605872) (lf 7584194661) (lf 7584194661)) (lf 3473785)) (node (node (lf 88858040197222780681601030) (lf 1144016568389845050) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396716473473078771728) (lf 7674584201973245181964) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16712114357) (lf 9060335670)))) (node (node (node (node (lf 548883) (lf 117656670355534) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 1008923970718318670) (lf 7046897705) (lf 7046897705)) (node (lf 14430134419) (lf 675618013457858574) (lf 14430134419) (lf 14430134419)) (lf 16577781975)) (node (node (lf 10403029131) (lf 9150368781461153497132) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688745) (lf 9372063008604333998182) (lf 62125695688745) (lf 62125695688745)) (node (lf 794711) (lf 6493974572352735019030) (lf 794711) (lf 794711)) (lf 3195149)) (node (node (lf 1220629) (lf 8855247898978539700270) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 1022425977131155478) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66527500755045) (lf 104464342810656) (lf 66527500755045) (lf 66527500755045)) (lf 3211591)) (node (node (lf 2214780943) (lf 8855464075059188760628) (lf 2214780943) (lf 2214780943)) (node (lf 7047094345) (lf 124806918275128) (lf 7047094345) (lf 7047094345)) (node (lf 7449927727) (lf 1044953873557291096) (lf 7449927727) (lf 7449927727)) (lf 94566926106668))) (node (node (node (lf 7158066364012550996100) (lf 981902375571374166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775267) (lf 1117018059967332430) (lf 3959775267) (lf 3959775267)) (node (lf 1761367) (lf 7674638246268285353998) (lf 1761367) (lf 1761367)) (lf 16712016089)) (node (node (lf 1187981) (lf 963864884029079596) (lf 1187981) (lf 1187981)) (node (lf 3691421747) (lf 124803965485068) (lf 3691421747) (lf 3691421747)) (node (lf 6510321745) (lf 8560117995003019984918) (lf 6510321745) (lf 6510321745)) (lf 3211543)) (node (node (lf 84023517546404981246148614) (lf 8265123225404600696878) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17114325167) (lf 1044959918455324698) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915945) (lf 8560118002699601379364) (lf 136904835915945) (lf 136904835915945)) (lf 3318163)) (node (node (lf 1335331) (lf 136347495546934) (lf 1335331) (lf 1335331)) (node (lf 1663115) (lf 15234465852) (lf 1663115) (lf 1663115)) (lf 16175145137) (lf 837765197128482862))) (node (node (node (lf 1368199) (lf 1135030260326170720) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 9298239994716249522262) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1777753) (lf 7674521155976508391444) (lf 1777753) (lf 1777753)) (lf 114852565098911132447113276)) (node (node (lf 5435957263) (lf 1008900880974069804) (lf 5435957263) (lf 5435957263)) (node (lf 93091568007182266614972436) (lf 124807321600014) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 811075) (lf 720660606801412122) (lf 811075) (lf 811075)) (lf 3375405)) (node (node (lf 5973155865) (lf 9298239972726016966702) (lf 5973155865) (lf 5973155865)) (node (lf 14161600707) (lf 1022408385884373028) (lf 14161600707) (lf 14161600707)) (node (lf 1941731) (lf 8560226090190170095654) (lf 1941731) (lf 1941731)) (lf 3375473)) (node (node (lf 125906229436579) (lf 1144040757645852726) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535523139599) (lf 124809066020952) (lf 44535523139599) (lf 44535523139599)) (lf 1859795) (lf 981883683739484212))) (node (node (node (lf 1253509) (lf 1135033558995271782) (lf 1253509) (lf 1253509)) (node (lf 97318524510351) (lf 9298276025712291807322) (lf 97318524510351) (lf 97318524510351)) (node (lf 6241869907) (lf 8560081965106489327636) (lf 6241869907) (lf 6241869907)) (lf 2040033)) (node (node (lf 14027202705) (lf 8412724198492798189612) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 124807321649172) (lf 1515577) (lf 1515577)) (node (lf 9003074085041039229092) (lf 792721499374354464) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359035)) (node (node (lf 14698111115) (lf 9297996781644673400884) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821732469624815622) (lf 1022425978204897318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693613) (lf 1044936275599523896) (lf 7315693613) (lf 7315693613)) (lf 3391869)) (node (node (lf 127005338443943) (lf 8486484160886587736122) (lf 127005338443943) (lf 127005338443943)) (node (lf 16175079633) (lf 7674638245168773726220) (lf 16175079633) (lf 16175079633)) (lf 2007269) (lf 131950321729590)))) (node (node (node (node (lf 1204357) (lf 123154228576334) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 1144031961552699470) (lf 15637749927) (lf 15637749927)) (node (lf 14564352149) (lf 6493947546356924235790) (lf 14564352149) (lf 14564352149)) (lf 13872496543863466164312)) (node (node (lf 13624270987) (lf 810742496161595436) (lf 13624270987) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 9372081032898448162936) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619407) (lf 7674566193072293806102) (lf 6107619407) (lf 6107619407)) (lf 3326221)) (node (node (lf 1243022086067363844) (lf 95662746550318) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1126004372998078618) (lf 124804636835862) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66527500755017) (lf 7674737335355692335136) (lf 66527500755017) (lf 66527500755017)) (lf 3342663)) (node (node (lf 221207) (lf 8855473082258443518004) (lf 221207) (lf 221207)) (node (lf 14564270279) (lf 1022435875017654328) (lf 14564270279) (lf 14564270279)) (node (lf 16175194343) (lf 7969930297422576746566) (lf 16175194343) (lf 16175194343)) (lf 1026915279751708679))) (node (node (node (lf 565253) (lf 1144031962157006934) (lf 565253) (lf 565253)) (node (lf 12550774955) (lf 1117024657037197390) (lf 12550774955) (lf 12550774955)) (node (lf 48934106488855) (lf 8560117990604973473806) (lf 48934106488855) (lf 48934106488855)) (lf 9187586568371679461560)) (node (node (lf 3154255887) (lf 1135001672419295276) (lf 3154255887) (lf 3154255887)) (node (lf 12148170915) (lf 1022435872064864268) (lf 12148170915) (lf 12148170915)) (node (lf 6510223393) (lf 936831191234347030) (lf 6510223393) (lf 6510223393)) (lf 3277089)) (node (node (lf 117657945956486) (lf 9371927869829187059758) (lf 117657945956486) (lf 117657945956486)) (node (lf 12819243169) (lf 1022413883174158368) (lf 12819243169) (lf 12819243169)) (node (lf 9150666052579048063176) (lf 1044925280483246116) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457381)) (node (node (lf 12013838499) (lf 1080983764853276726) (lf 12013838499) (lf 12013838499)) (node (lf 14027415693) (lf 124807858864198) (lf 14027415693) (lf 14027415693)) (lf 974965) (lf 981880385338818606))) (node (node (node (lf 204817) (lf 1035953267681312868) (lf 204817) (lf 204817)) (node (lf 97318390243469) (lf 9372081014206750490710) (lf 97318390243469) (lf 97318390243469)) (node (lf 12691900407449987383320) (lf 6789122476433113088020) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 17114783935)) (node (node (lf 3288604689) (lf 1135001672419491884) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025317) (lf 1022435872199081998) (lf 134702591025317) (lf 134702591025317)) (node (lf 1859779) (lf 8560117997202043240474) (lf 1859779) (lf 1859779)) (lf 3440943)) (node (node (lf 14563877015) (lf 9372080992216517935150) (lf 14563877015) (lf 14563877015)) (node (lf 1459205866317692932) (lf 124805576097828) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1958115) (lf 104465416290352) (lf 1958115) (lf 1958115)) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 1144052852273938486) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302181903) (lf 6493920523659648335884) (lf 5302181903) (lf 5302181903)) (lf 8389599349) (lf 1116991672560844852))) (node (node (node (lf 1384593) (lf 1144040758250029158) (lf 1384593) (lf 1384593)) (node (lf 131403519221903) (lf 8855473106447699329120) (lf 131403519221903) (lf 131403519221903)) (node (lf 137453652033690) (lf 936830091722719252) (lf 137453652033690) (lf 137453652033690)) (lf 3195139)) (node (node (lf 1812111379) (lf 9150611975841031946284) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136281) (lf 1022435872601735188) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892455) (lf 828750296393383968) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 10805797005) (lf 1116991671688085556) (lf 10805797005) (lf 10805797005)) (node (lf 1035937878814244998) (lf 1044959919260631078) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177901) (lf 8560181064089500958776) (lf 16175177901) (lf 16175177901)) (lf 3539325)) (node (node (lf 1035923583082487942) (lf 8486511182484352008250) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1728595) (lf 1044912086343712780) (lf 1728595) (lf 1728595)) (lf 8523817079) (lf 139647037456438))))) (node (node (node (node (node (lf 90119) (lf 981886982408585274) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 9371972912422530613306) (lf 3825541159) (lf 3825541159)) (node (lf 6107586579) (lf 7674512145478718750734) (lf 6107586579) (lf 6107586579)) (lf 7986798647)) (node (node (lf 7379454317793767374980) (lf 1144050653250650117) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715651750) (lf 9371981942711529554020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1567320846489067610) (lf 1044916484390486036) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3178761)) (node (node (lf 14161191059) (lf 9298276000423524368428) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 1022407285433204758) (lf 12416622745) (lf 12416622745)) (node (lf 135805324288167) (lf 936836688792485920) (lf 135805324288167) (lf 135805324288167)) (lf 3178821)) (node (node (lf 10738679956) (lf 8855419039062914973748) (lf 10738679956) (lf 10738679956)) (node (lf 5436416071) (lf 124807321878576) (lf 5436416071) (lf 5436416071)) (node (lf 16980484269) (lf 118760007204924) (lf 16980484269) (lf 16980484269)) (lf 3473791))) (node (node (node (lf 1597575) (lf 136348368306254) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 1135026961187029070) (lf 15637815465) (lf 15637815465)) (node (lf 16443285653) (lf 6789122473134578204686) (lf 16443285653) (lf 16443285653)) (lf 136905775456441)) (node (node (lf 9887652990688889487364) (lf 8486313016404165951532) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030849709) (lf 1022401787203895308) (lf 132503030849709) (lf 132503030849709)) (node (lf 1040475) (lf 7674593214670058078230) (lf 1040475) (lf 1040475)) (lf 3178773)) (node (node (lf 12147957909) (lf 8043618181331607306286) (lf 12147957909) (lf 12147957909)) (node (lf 68723570860085) (lf 84669039607834) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642281) (lf 8560262115688654241824) (lf 66528037642281) (lf 66528037642281)) (lf 3211609)) (node (node (lf 6509830161) (lf 9372062981116543303732) (lf 6509830161) (lf 6509830161)) (node (lf 14564335817) (lf 124807723647036) (lf 14564335817) (lf 14564335817)) (lf 1974385) (lf 1135001672419213317))) (node (node (node (lf 1105927) (lf 1117012562409111559) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 8265123247394833252438) (lf 12550758539) (lf 12550758539)) (node (lf 135804250415255) (lf 1044939576684904462) (lf 135804250415255) (lf 135804250415255)) (lf 2072827)) (node (node (lf 79174434898054) (lf 8264979109117012951084) (lf 79174434898054) (lf 79174434898054)) (node (lf 1482805) (lf 1022405085873045518) (lf 1482805) (lf 1482805)) (node (lf 15101272273) (lf 936853186164686870) (lf 15101272273) (lf 15101272273)) (lf 3260709)) (node (node (lf 3825410071) (lf 8855464071760653877294) (lf 3825410071) (lf 3825410071)) (node (lf 1515681) (lf 138001461280800) (lf 1515681) (lf 1515681)) (node (lf 9150666052578913616040) (lf 8560118003799113007142) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3228009)) (node (node (lf 29140078370853) (lf 1135030259721961526) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906414733) (lf 1022431477910601798) (lf 15906414733) (lf 15906414733)) (lf 2007267) (lf 1144009971319816197))) (node (node (node (lf 598057) (lf 1135032459349426276) (lf 598057) (lf 598057)) (node (lf 1062944631225090188) (lf 8855464095949909688410) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101272265) (lf 6493992585651732906004) (lf 15101272265) (lf 15101272265)) (lf 17114800353)) (node (node (lf 11879456911) (lf 9298122878036193493036) (lf 11879456911) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 1022405086275698708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 107598678076773038304280612) (lf 855774099891585056) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309873)) (node (node (lf 14563942553) (lf 837768491972378676) (lf 14563942553) (lf 14563942553)) (node (lf 15369543875) (lf 124805576359972) (lf 15369543875) (lf 15369543875)) (node (lf 2056395) (lf 96763197751344) (lf 2056395) (lf 2056395)) (lf 3408249)) (node (node (lf 1368103) (lf 1080966172667134010) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078771784) (lf 855771899526119436) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 7852564533) (lf 1144013270325116980)))) (node (node (node (node (lf 286731) (lf 1080966174076698682) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 9372062984415078187066) (lf 7046766629) (lf 7046766629)) (node (lf 1728659) (lf 6124994650483552600078) (lf 1728659) (lf 1728659)) (lf 16712130775)) (node (node (lf 5033271307) (lf 6641611587432091074604) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 9372081021903331885156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794715) (lf 855768601662275606) (lf 794715) (lf 794715)) (lf 3293449)) (node (node (lf 12013756563) (lf 8043591159733843034158) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 82470016352278) (lf 1531963) (lf 1531963)) (node (lf 9076870067985174806694) (lf 891817190561988640) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293509)) (node (node (lf 2214813719) (lf 8855446060660679245876) (lf 2214813719) (lf 2214813719)) (node (lf 5973286981) (lf 124806381666352) (lf 5973286981) (lf 5973286981)) (node (lf 7584211023) (lf 1044949469739221052) (lf 7584211023) (lf 7584211023)) (lf 810742499986800684))) (node (node (node (lf 1335443) (lf 138547525812302) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 1135030259721961550) (lf 3154485291) (lf 3154485291)) (node (lf 1098997070428668052) (lf 855774098683625486) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 136905641238745)) (node (node (lf 11610988683) (lf 9371756731943835041836) (lf 11610988683) (lf 11610988683)) (node (lf 16174686381) (lf 1022413881831981068) (lf 16174686381) (lf 16174686381)) (node (lf 1040463) (lf 7674638250666331865110) (lf 1040463) (lf 1040463)) (lf 3293461)) (node (node (lf 1237015) (lf 1116988373153202222) (lf 1237015) (lf 1237015)) (node (lf 1423205656064065580) (lf 1022431474957811738) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 132506789404901) (lf 8560081973902582349860) (lf 132506789404901) (lf 132506789404901)) (lf 3342681)) (node (node (lf 1319057) (lf 1135009369000722486) (lf 1319057) (lf 1319057)) (node (lf 6107553867) (lf 124808529051708) (lf 6107553867) (lf 6107553867)) (lf 13577312605488510795824) (lf 810743599364210734))) (node (node (node (lf 581639) (lf 1026943869403299936) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 8855446079352376918102) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076770979996205891734) (lf 6789077440436839301140) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072701)) (node (node (lf 1140973581) (lf 9297996777246626889772) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 1022418280012775438) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709555343520) (lf 8560181045397803286550) (lf 123709555343520) (lf 123709555343520)) (lf 3227943)) (node (node (lf 5972893717) (lf 8855473078959908634670) (lf 5972893717) (lf 5972893717)) (node (lf 4765294659) (lf 1022435873407041568) (lf 4765294659) (lf 4765294659)) (node (lf 811051) (lf 936853187238428710) (lf 811051) (lf 811051)) (lf 3359083)) (node (node (lf 88255274414891845003001860) (lf 1135032458745249846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129756332376204) (lf 1022435876628267088) (lf 129756332376204) (lf 129756332376204)) (lf 2023635) (lf 837768495663366196))) (node (node (node (lf 1384583) (lf 1144039658134208519) (lf 1384583) (lf 1384583)) (node (lf 11142328842871013457958) (lf 9150666044325327929434) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16711884953) (lf 792714902304587796) (lf 16711884953) (lf 16711884953)) (lf 2072825)) (node (node (lf 14026940557) (lf 9150566939844758159404) (lf 14026940557) (lf 14026940557)) (node (lf 11437512781245968695334) (lf 1022418280415428628) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 134705812644005) (lf 7674593220167616217120) (lf 134705812644005) (lf 134705812644005)) (lf 3473719)) (node (node (lf 12550627475) (lf 8412553066105004310580) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 91266109374502) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 104465953161272) (lf 8389533805) (lf 8389533805)) (lf 3187075)) (node (node (lf 88859811084653856798556166) (lf 9150548933142830039098) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396716473473078722576) (lf 855775198061051916) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16980549861) (lf 123151745204231)))) (node (node (node (node (lf 548899) (lf 117656804573262) (lf 548899) (lf 548899)) (node (lf 11342766245) (lf 1080981565829988430) (lf 11342766245) (lf 11342766245)) (node (lf 14698569923) (lf 855766402102116366) (lf 14698569923) (lf 14698569923)) (lf 2039929)) (node (node (lf 11476770955) (lf 9371729710346070769708) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688721) (lf 9372081023002843512934) (lf 62125695688721) (lf 62125695688721)) (node (lf 8523620431) (lf 6789122477532624715798) (lf 8523620431) (lf 8523620431)) (lf 3244301)) (node (node (lf 1243006692703223812) (lf 9150395804158429397038) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11585104749883086422042) (lf 1022431474689376278) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731273498697) (lf 1044939577892864032) (lf 57731273498697) (lf 57731273498697)) (lf 3227975)) (node (node (lf 270359) (lf 9150611980239078457396) (lf 270359) (lf 270359)) (node (lf 7047159881) (lf 124807321944120) (lf 7047159881) (lf 7047159881)) (node (lf 8523735119) (lf 127556100358236) (lf 8523735119) (lf 8523735119)) (lf 963864884028997637))) (node (node (node (lf 106501) (lf 1008923973201428566) (lf 106501) (lf 106501)) (node (lf 3959775243) (lf 1135032458745249870) (lf 3959775243) (lf 3959775243)) (node (lf 48934106587159) (lf 792711605917188110) (lf 48934106587159) (lf 48934106587159)) (lf 16712016057)) (node (node (lf 11611021453) (lf 981879282806997036) (lf 11611021453) (lf 11611021453)) (node (lf 3959857203) (lf 124807321583628) (lf 3959857203) (lf 3959857203)) (node (lf 6510321697) (lf 104463671459862) (lf 6510321697) (lf 6510321697)) (lf 3277079)) (node (node (lf 118207768879251) (lf 8855419035764380090414) (lf 118207768879251) (lf 118207768879251)) (node (lf 139650796044462) (lf 1022407286104293408) (lf 139650796044462) (lf 139650796044462)) (node (lf 136905372803301) (lf 104464610983972) (lf 136905372803301) (lf 136905372803301)) (lf 3375461)) (node (node (lf 2617548835) (lf 138546787237942) (lf 2617548835) (lf 2617548835)) (node (lf 14698504387) (lf 127550328954940) (lf 14698504387) (lf 14698504387)) (lf 132506789224625) (lf 95666437734446))) (node (node (node (lf 1630343) (lf 1144037459580928096) (lf 1630343) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 9372026971011221946454) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53332287348761) (lf 8559964871516177481748) (lf 53332287348761) (lf 53332287348761)) (lf 139105000128748)) (node (node (lf 2214731789) (lf 1026915279751987244) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025196665124454420) (lf 1022424877082640398) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 811043) (lf 855771900465643546) (lf 811043) (lf 811043)) (lf 3457325)) (node (node (lf 10268893333) (lf 9372026949020989390894) (lf 10268893333) (lf 10268893333)) (node (lf 8338874188302428700867) (lf 1022413883442593828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056429) (lf 828759092486406192) (lf 2056429) (lf 2056429)) (lf 3408241)) (node (node (lf 99517413531813) (lf 1144046255204073526) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436465223) (lf 1044959922616074328) (lf 5436465223) (lf 5436465223)) (lf 1859763) (lf 1026919680147488820))) (node (node (node (lf 1384581) (lf 1144040757645852677) (lf 1384581) (lf 1384581)) (node (lf 105015240155303) (lf 9372081016405773746266) (lf 105015240155303) (lf 105015240155303)) (node (lf 6241869851) (lf 7674674278363839266836) (lf 6241869851) (lf 6241869851)) (lf 1974497)) (node (node (lf 7674638256168252850316) (lf 8855446056262632734764) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772813353) (lf 1022424877485293588) (lf 31339772813353) (lf 31339772813353)) (node (lf 8707908163813707907236) (lf 855780696961450016) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391803)) (node (node (lf 14698373275) (lf 9371783757939645825076) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768226848774) (lf 1022431475763118118) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389500973) (lf 936853188446388280) (lf 8389500973) (lf 8389500973)) (lf 3416479)) (node (node (lf 783718705347707014) (lf 8855419042361449857082) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15101206673) (lf 8560081960708442816524) (lf 15101206673) (lf 15101206673)) (lf 16443547829) (lf 136348368306230)))) (node (node (node (node (lf 1597573) (lf 123154362794062) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 1008926169741606990) (lf 11879653541) (lf 11879653541)) (node (lf 14161584277) (lf 855768601125404686) (lf 14161584277) (lf 14161584277)) (lf 13872496543863466164280)) (node (node (lf 11476885643) (lf 7896017206044386557996) (lf 11476885643) (lf 11476885643)) (node (lf 91882494582086001678942224) (lf 16845135932) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8523571287) (lf 8560009908611962896406) (lf 8523571287) (lf 8523571287)) (lf 3162383)) (node (node (lf 10268876947) (lf 1116988373153005614) (lf 10268876947) (lf 10268876947)) (node (lf 1126004372998013082) (lf 1044959918186889238) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642341) (lf 891800693324169248) (lf 66528037642341) (lf 66528037642341)) (lf 3211601)) (node (node (lf 221199) (lf 9150620987438333214772) (lf 221199) (lf 221199)) (node (lf 15638012103) (lf 1044959920468590648) (lf 15638012103) (lf 15638012103)) (node (lf 16175194287) (lf 936857580318883910) (lf 16175194287) (lf 16175194287)) (lf 1026915282100977708))) (node (node (node (lf 1155205) (lf 1008926172224684122) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 1135039055815114830) (lf 11611234443) (lf 11611234443)) (node (lf 5839052823) (lf 104463134588942) (lf 5839052823) (lf 5839052823)) (lf 1024123)) (node (node (lf 5301739535) (lf 1144008871808253996) (lf 5301739535) (lf 5301739535)) (node (lf 12148170899) (lf 124803965747212) (lf 12148170899) (lf 12148170899)) (node (lf 53332555800657) (lf 972859988790181910) (lf 53332555800657) (lf 53332555800657)) (lf 3326241)) (node (node (lf 117657878806662) (lf 8486511175887282241582) (lf 117657878806662) (lf 117657878806662)) (node (lf 1564849) (lf 1022418281220735008) (lf 1564849) (lf 1564849)) (node (lf 9150666052579048063144) (lf 1044939578161299492) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359079)) (node (node (lf 12013854883) (lf 1117012562409111606) (lf 12013854883) (lf 12013854883)) (node (lf 13624713357) (lf 124808529952848) (lf 13624713357) (lf 13624713357)) (lf 958515) (lf 1026916381478387758))) (node (node (node (lf 335889) (lf 1080989263820882020) (lf 335889) (lf 335889)) (node (lf 792728653582860428) (lf 8855446081551400173658) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101272279) (lf 720657308266528788) (lf 15101272279) (lf 15101272279)) (lf 17114718399)) (node (node (lf 5436088337) (lf 1144008871808450604) (lf 5436088337) (lf 5436088337)) (node (lf 134702322458773) (lf 124804099964942) (lf 134702322458773) (lf 134702322458773)) (node (lf 1859747) (lf 104463939895322) (lf 1859747) (lf 1859747)) (lf 3457327)) (node (node (lf 10805780629) (lf 837768490630168628) (lf 10805780629) (lf 10805780629)) (node (lf 11953940559313576148996) (lf 124807321780260) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958091) (lf 882802288551755824) (lf 1958091) (lf 1958091)) (lf 3424627)) (node (node (lf 8412490009117514285188) (lf 981886979388588090) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712209) (lf 6124994649384040972300) (lf 1712209) (lf 1712209)) (lf 8121131109) (lf 1135006070465789957))) (node (node (node (lf 1646737) (lf 1135039056419192944) (lf 1646737) (lf 1646737)) (node (lf 105015105904807) (lf 9298240000213807661152) (lf 105015105904807) (lf 105015105904807)) (node (lf 137453651968154) (lf 1044916484390223892) (lf 137453651968154) (lf 137453651968154)) (lf 3227907)) (node (node (lf 5570224147) (lf 9371972904725949218860) (lf 5570224147) (lf 5570224147)) (node (lf 11511025036863824265240) (lf 124804502618132) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 57731273252903) (lf 855785095008026656) (lf 57731273252903) (lf 57731273252903)) (lf 3244349)) (node (node (lf 10403094669) (lf 1135006070466002996) (lf 10403094669) (lf 10403094669)) (node (lf 8486466154191170060422) (lf 1022418282294476848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484325) (lf 8560226100085774745656) (lf 16980484325) (lf 16980484325)) (lf 3359103)) (node (node (lf 1035923583015338118) (lf 8855446063959214129210) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107619411) (lf 5903624714399380570126) (lf 6107619411) (lf 6107619411)) (lf 8121147495) (lf 102263507501114))))) (node (node (node (node (node (lf 155655) (lf 1008908580172857402) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 9371981919621785370682) (lf 7046766631) (lf 7046766631)) (node (lf 1761491) (lf 8559955861018387841038) (lf 1761491) (lf 1761491)) (lf 7986667575)) (node (node (lf 1138699) (lf 1144050653720461432) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 9372026978707803340900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510305367) (lf 5903651740395191353366) (lf 6510305367) (lf 6510305367)) (lf 3211529)) (node (node (lf 10403111059) (lf 9372062976718496792620) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 1022408384944848918) (lf 16711622837) (lf 16711622837)) (node (lf 128108608413863) (lf 972865486348320800) (lf 128108608413863) (lf 128108608413863)) (lf 3195205)) (node (node (lf 10738679948) (lf 9150566944242804670516) (lf 10738679948) (lf 10738679948)) (node (lf 5973286983) (lf 1022425978875985968) (lf 5973286983) (lf 5973286983)) (node (lf 1941677) (lf 127556100358204) (lf 1941677) (lf 1941677)) (lf 3539327))) (node (node (node (lf 1204363) (lf 136347495546887) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 1144034160575987790) (lf 15637881001) (lf 15637881001)) (node (lf 134154915823812) (lf 720654009731645454) (lf 134154915823812) (lf 134154915823812)) (lf 136905775325369)) (node (node (lf 1206973497100812292) (lf 8855247897879028072492) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879702697) (lf 1022405085738827788) (lf 11879702697) (lf 11879702697)) (node (lf 8523538511) (lf 6789194535126662774806) (lf 8523538511) (lf 8523538511)) (lf 3195157)) (node (node (lf 1253525) (lf 8264979110216524578862) (lf 1253525) (lf 1253525)) (node (lf 68723570860077) (lf 124804905009178) (lf 68723570860077) (lf 68723570860077)) (node (lf 108807456308923179341512744) (lf 6789194542823244169252) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227993)) (node (node (lf 1297089471455625232) (lf 9372080995515052818484) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638077641) (lf 108858295500860) (lf 15638077641) (lf 15638077641)) (lf 62129454063665) (lf 1135001672419213319))) (node (node (node (lf 122887) (lf 1135026961791287386) (lf 122887) (lf 122887)) (node (lf 6862972516324592599178) (lf 8855419057754612645974) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1108004270019068102) (lf 8560226076996030562318) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2089211)) (node (node (lf 95667176464518) (lf 8412553061706957799468) (lf 95667176464518) (lf 95667176464518)) (node (lf 33538930286629) (lf 1022407284896333838) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709622460577) (lf 1044939577221775382) (lf 123709622460577) (lf 123709622460577)) (lf 3309861)) (node (node (lf 5972893719) (lf 9150611976940543574062) (lf 5972893719) (lf 5972893719)) (node (lf 1450145) (lf 1022424878290599968) (lf 1450145) (lf 1450145)) (node (lf 909421) (lf 104464745201702) (lf 909421) (lf 909421)) (lf 3260777)) (node (node (lf 55528894341157) (lf 1144037459110920246) (lf 55528894341157) (lf 55528894341157)) (node (lf 129756332376260) (lf 1022435875957178438) (lf 129756332376260) (lf 129756332376260)) (lf 2007251) (lf 1144009971790233646))) (node (node (node (lf 79791760605869320014184452) (lf 1135032459483644004) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062946280693858444) (lf 9150612001129799385178) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16711950553) (lf 7674584206371291693076) (lf 16711950553) (lf 16711950553)) (lf 2089209)) (node (node (lf 14026940559) (lf 8265123224305089069100) (lf 14026940559) (lf 14026940559)) (node (lf 1098977826827436180) (lf 1022407285298987028) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 107598678076771388835266596) (lf 7674584212968361459744) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424565)) (node (node (lf 14564139161) (lf 7896044232040197341236) (lf 14564139161) (lf 14564139161)) (node (lf 1646789) (lf 1044959919126413348) (lf 1646789) (lf 1646789)) (node (lf 1663147) (lf 1044931877553012784) (lf 1663147) (lf 1663147)) (lf 3424633)) (node (node (lf 30239724216359) (lf 1116994970222968890) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396644407632502259728) (lf 6789140486433576091660) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16712114405) (lf 1144013269854748679)))) (node (node (node (node (lf 548875) (lf 1116994971095728186) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 9372080998813587701818) (lf 3825606697) (lf 3825606697)) (node (lf 14698602707) (lf 6493929531958414721038) (lf 14698602707) (lf 14698602707)) (lf 17114783975)) (node (node (lf 1812062219) (lf 783720896786710572) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 9372026979807314968678) (lf 1450033) (lf 1450033)) (node (lf 6510272591) (lf 7231817313704694988822) (lf 6510272591) (lf 6510272591)) (lf 3326217)) (node (node (lf 14161240211) (lf 8264952088618760306734) (lf 14161240211) (lf 14161240211)) (node (lf 11585104750433446281258) (lf 124804636573718) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1908841) (lf 936853186835775520) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 2214813711) (lf 9298167918430513791028) (lf 2214813711) (lf 2214813711)) (node (lf 7047028805) (lf 1044959919931719728) (lf 7047028805) (lf 7047028805)) (node (lf 7584210991) (lf 118753430536252) (lf 7584210991) (lf 7584210991)) (lf 94566925910060))) (node (node (node (lf 1597587) (lf 139647037456462) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 1144037459110920270) (lf 3959791659) (lf 3959791659)) (node (lf 134154513055892) (lf 792711603769704462) (lf 134154513055892) (lf 134154513055892)) (lf 136905641238713)) (node (node (lf 1155211) (lf 837764092583657516) (lf 1155211) (lf 1155211)) (node (lf 8855234388183685070992) (lf 1022418279878557708) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1843297) (lf 828744798835245078) (lf 1843297) (lf 1843297)) (lf 3326229)) (node (node (lf 3691192343) (lf 1135002771931119662) (lf 3691192343) (lf 3691192343)) (node (lf 12819325103) (lf 1022435873004388378) (lf 12819325103) (lf 12819325103)) (node (lf 128108608659657) (lf 828752495416639524) (lf 128108608659657) (lf 128108608659657)) (lf 3195229)) (node (node (lf 15100813457) (lf 1144016568389681206) (lf 15100813457) (lf 15100813457)) (node (lf 1663171) (lf 118753900298300) (lf 1663171) (lf 1663171)) (lf 16175177905) (lf 810743599498428462))) (node (node (node (lf 1171591) (lf 1035951068658057312) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 9371954913417183887446) (lf 33538393350157) (lf 33538393350157)) (node (lf 1108004270018969750) (lf 675621311992741908) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 14020088513050675347548)) (node (node (lf 2214731791) (lf 9371783753541599313964) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337380) (lf 78071969841166) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 827491) (lf 8560226081394077073430) (lf 827491) (lf 827491)) (lf 3309863)) (node (node (lf 3825475609) (lf 9150620984139798331438) (lf 3825475609) (lf 3825475609)) (node (lf 13356277955) (lf 124805307924512) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133264657432618) (lf 1044939578295517222) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457387)) (node (node (lf 99517413499043) (lf 1144039658134208566) (lf 99517413499043) (lf 99517413499043)) (node (lf 129755929673868) (lf 124808529150032) (lf 129755929673868) (lf 129755929673868)) (lf 2023603) (lf 98964972617780))) (node (node (node (lf 1646727) (lf 1080990361923141639) (lf 1646727) (lf 1646727)) (node (lf 11142328842871013457934) (lf 9298239996915272777818) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 9150593986187843141784) (lf 7674638249566820237332) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2072817)) (node (node (lf 11879587985) (lf 9298140892434703007788) (lf 11879587985) (lf 11879587985)) (node (lf 11437512781245968695318) (lf 81370504724500) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 128108474179749) (lf 8560036935707285307424) (lf 128108474179749) (lf 128108474179749)) (lf 3227961)) (node (node (lf 14698111123) (lf 8855274923874838855732) (lf 14698111123) (lf 14698111123)) (node (lf 98530627489893313900199942) (lf 124805710315558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194605) (lf 936849882932019256) (lf 7584194605) (lf 7584194605)) (lf 3219847)) (node (node (lf 88859811120682653817520134) (lf 9298122885732774887482) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15101206729) (lf 792710504258076684) (lf 15101206729) (lf 15101206729)) (lf 2072821) (lf 123154362794038)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119855693643854) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1117010363385823310) (lf 11879653543) (lf 11879653543)) (node (lf 14698569875) (lf 7674521152677973508110) (lf 14698569875) (lf 14698569875)) (lf 66528440295481)) (node (node (lf 10403045515) (lf 810742494550982700) (lf 10403045515) (lf 10403045515)) (node (lf 62125695672361) (lf 9372063014101892137072) (lf 62125695672361) (lf 62125695672361)) (node (lf 794703) (lf 720658407778156566) (lf 794703) (lf 794703)) (lf 3260685)) (node (node (lf 10182836929063844724740) (lf 9371756733043346669614) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015911276715) (lf 1130517865746268182) (lf 105015911276715) (lf 105015911276715)) (node (lf 66528037642343) (lf 7674728328156437577760) (lf 66528037642343) (lf 66528037642343)) (lf 3260743)) (node (node (lf 270351) (lf 9298185932829023305780) (lf 270351) (lf 270351)) (node (lf 13490512069) (lf 1022425979412856888) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 8560181070686570725444) (lf 8523735087) (lf 8523735087)) (lf 981879285692973100))) (node (node (node (lf 172037) (lf 1008923973335646294) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 1117019159478976590) (lf 11745468587) (lf 11745468587)) (node (lf 5973401671) (lf 8560081961807954444302) (lf 5973401671) (lf 5973401671)) (lf 16711884985)) (node (node (lf 1417357) (lf 1008900880973873196) (lf 1417357) (lf 1417357)) (node (lf 3959873587) (lf 1022425976460066828) (lf 3959873587) (lf 3959873587)) (node (lf 6510288977) (lf 882787994900594710) (lf 6510288977) (lf 6510288977)) (lf 3211553)) (node (node (lf 83573018345606) (lf 9150566940944269787182) (lf 83573018345606) (lf 83573018345606)) (node (lf 12819308705) (lf 1022408385615937568) (lf 12819308705) (lf 12819308705)) (node (lf 136904835899593) (lf 936838887815741476) (lf 136904835899593) (lf 136904835899593)) (lf 3391845)) (node (node (lf 11208532131) (lf 1117010363385823286) (lf 11208532131) (lf 11208532131)) (node (lf 14698504331) (lf 127558583386172) (lf 14698504331) (lf 14698504331)) (lf 16174948529) (lf 95666571952174))) (node (node (node (lf 598023) (lf 1144037459110920199) (lf 598023) (lf 598023)) (node (lf 90673421238059478307651596) (lf 9298276023513268551766) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12691792317210438467608) (lf 6051252713483388846100) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2089087)) (node (node (lf 3288473613) (lf 1080958476085739564) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 1022425976594284558) (lf 101716973740197) (lf 101716973740197)) (node (lf 1876195) (lf 792718200839471130) (lf 1876195) (lf 1876195)) (lf 3522861)) (node (node (lf 10805780631) (lf 9298276001523035996206) (lf 10805780631) (lf 10805780631)) (node (lf 1613893) (lf 1022418281489170468) (lf 1613893) (lf 1613893)) (node (lf 1941707) (lf 7674674293757002055728) (lf 1941707) (lf 1941707)) (lf 3441009)) (node (node (lf 125906229469349) (lf 1135043453861691446) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535523106831) (lf 6493893502061884063756) (lf 44535523106831) (lf 44535523106831)) (lf 1728691) (lf 1035926879402246196))) (node (node (node (lf 1646725) (lf 1144040758115811430) (lf 1646725) (lf 1646725)) (node (lf 97318524477583) (lf 8486529217773582450784) (lf 97318524477583) (lf 97318524477583)) (node (lf 51133398278171) (lf 8560117993903508357140) (lf 51133398278171) (lf 51133398278171)) (lf 1144052860462170336)) (node (node (lf 1204243) (lf 9298167914032467279916) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 1022425976996937748) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003056068993060733092) (lf 7674638256163890004000) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440955)) (node (node (lf 981886983751221386) (lf 981883680853704756) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 127008023044291) (lf 1022435873809694758) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177957) (lf 1044939579503476792) (lf 16175177957) (lf 16175177957)) (lf 3441021)) (node (node (lf 8486285992611741450374) (lf 9150566947541339553850) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16174948497) (lf 104463000371212) (lf 16174948497) (lf 16174948497)) (lf 2007221) (lf 138547391594550)))) (node (node (node (node (lf 1138823) (lf 126452897726542) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 1026940568519524430) (lf 12416524453) (lf 12416524453)) (node (lf 16443449541) (lf 7231817309306648477710) (lf 16443449541) (lf 16443449541)) (lf 13872496543863466033208)) (node (node (lf 13624369291) (lf 8043591158634331406380) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914795094032) (lf 1022395190134030348) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 745559) (lf 738672806287671318) (lf 745559) (lf 745559)) (lf 3211535)) (node (node (lf 12147925139) (lf 1144009971319881774) (lf 12147925139) (lf 12147925139)) (node (lf 1126002723126591642) (lf 1022405086678351898) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 62129454227529) (lf 8560181050895361425440) (lf 62129454227529) (lf 62129454227529)) (lf 3244369)) (node (node (lf 188431) (lf 9371981916323250487348) (lf 188431) (lf 188431)) (node (lf 14027399365) (lf 12751495228) (lf 14027399365) (lf 14027399365)) (node (lf 17114718439) (lf 8560226107782356140102) (lf 17114718439) (lf 17114718439)) (lf 1080958477495304236))) (node (node (node (lf 1220741) (lf 1008926172358901850) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 1144046255204073550) (lf 11745452195) (lf 11745452195)) (node (lf 119311441748167) (lf 1044913185855340558) (lf 119311441748167) (lf 119311441748167)) (lf 1040507)) (node (node (lf 5301985295) (lf 837764093925867564) (lf 5301985295) (lf 5301985295)) (node (lf 12550824099) (lf 1044959917515800588) (lf 12550824099) (lf 12550824099)) (node (lf 53332555800609) (lf 82469546590230) (lf 53332555800609) (lf 53332555800609)) (lf 3178789)) (node (node (lf 1253401) (lf 8855446057362144362542) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 87967574491168) (lf 1564833) (lf 1564833)) (node (lf 8855486620552901755048) (lf 6789194543922755797030) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408231)) (node (node (lf 12013887651) (lf 1144034160575987766) (lf 12013887651) (lf 12013887651)) (node (lf 15906513093) (lf 124809066823768) (lf 15906513093) (lf 15906513093)) (lf 974899) (lf 1035923580867362862))) (node (node (node (lf 598033) (lf 1080989262411497479) (lf 598033) (lf 598033)) (node (lf 1062946280693907620) (lf 9150593986731289870426) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14564384969) (lf 855771900062990356) (lf 14564384969) (lf 14564384969)) (lf 1148555360443678910)) (node (node (lf 5436219409) (lf 8412679162496524402732) (lf 5436219409) (lf 5436219409)) (node (lf 828761849185206420) (lf 1044959917650018318) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1876069) (lf 6493992592248802672672) (lf 1876069) (lf 1876069)) (lf 3211569)) (node (node (lf 12416393365) (lf 1008905279020384308) (lf 12416393365) (lf 12416393365)) (node (lf 1459221259480481796) (lf 1022425978070679588) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1958059) (lf 891809487940714544) (lf 1958059) (lf 1958059)) (lf 3473779)) (node (node (lf 8412526037914533249156) (lf 1008908577555464250) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62127843434569) (lf 6493929530858903093260) (lf 62127843434569) (lf 62127843434569)) (lf 8121131061) (lf 1135006071070359604))) (node (node (node (lf 1384601) (lf 1144046255673950320) (lf 1384601) (lf 1384601)) (node (lf 105015105904783) (lf 8855473108646722584676) (lf 105015105904783) (lf 105015105904783)) (node (lf 1126020317460381850) (lf 936853186030469140) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293443)) (node (node (lf 10134659219) (lf 8855473077860397006892) (lf 10134659219) (lf 10134659219)) (node (lf 94300641405253634983526424) (lf 1044959918052671508) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 108203214782563847118798886) (lf 7674674284960909033504) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309885)) (node (node (lf 10805747853) (lf 1144013269854961716) (lf 10805747853) (lf 10805747853)) (node (lf 1035945575462789254) (lf 96763667513392) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941733) (lf 1044936275599786040) (lf 1941733) (lf 1941733)) (lf 3383707)) (node (node (lf 1384489) (lf 9298167921729048674362) (lf 1384489) (lf 1384489)) (node (lf 5839151171) (lf 6493920524759159963662) (lf 5839151171) (lf 5839151171)) (lf 8121147447) (lf 102263641718842))))) (node (node (node (node (node (lf 548871) (lf 1026922978548154426) (lf 548871) (lf 548871)) (node (lf 3288670245) (lf 9372026955618059157562) (lf 3288670245) (lf 3288670245)) (node (lf 1794259) (lf 5682272792713718054926) (lf 1794259) (lf 1794259)) (lf 17114800375)) (node (node (lf 1006739467) (lf 1144050653250650119) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 9298276031209849946212) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510305359) (lf 6493947550754970746902) (lf 6510305359) (lf 6510305359)) (lf 3227913)) (node (node (lf 12013723795) (lf 9372080991117006307372) (lf 12013723795) (lf 12013723795)) (node (lf 136901614280857) (lf 1022413882503069718) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076870068535266394310) (lf 87967104729120) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227973)) (node (node (lf 10335977612) (lf 9298140896832749518900) (lf 10335977612) (lf 10335977612)) (node (lf 7047028807) (lf 1022431476434206768) (lf 7047028807) (lf 7047028807)) (node (lf 7584211047) (lf 972891874627551292) (lf 7584211047) (lf 7584211047)) (lf 810742494416699397))) (node (node (node (lf 1335435) (lf 136348502523982) (lf 1335435) (lf 1335435)) (node (lf 8560118009301034123428) (lf 1080987063388209230) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 118761350267028) (lf 855771899660337166) (lf 118761350267028) (lf 118761350267028)) (lf 16712114409)) (node (node (lf 1206988890263601156) (lf 9150395803058917769260) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879686313) (lf 1022407284762116108) (lf 11879686313) (lf 11879686313)) (node (lf 712783) (lf 792716001816215574) (lf 712783) (lf 712783)) (lf 3227925)) (node (node (lf 12147957909) (lf 9371783754641110941742) (lf 12147957909) (lf 12147957909)) (node (lf 68723570810925) (lf 1022424877887946778) (lf 68723570810925) (lf 68723570810925)) (node (lf 108807751456828358694338600) (lf 792723698397610020) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277145)) (node (node (lf 1319065) (lf 1008908577555300406) (lf 1319065) (lf 1319065)) (node (lf 15638143177) (lf 124807857881148) (lf 15638143177) (lf 15638143177)) (lf 13577312605488510992464) (lf 1144008872278605868))) (node (node (node (lf 188423) (lf 1144034161046044762) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 9150566962934502342742) (lf 1417261) (lf 1417261)) (node (lf 972895731106496662) (lf 5903633724897170210836) (lf 972895731106496662) (lf 972895731106496662)) (lf 2056411)) (node (node (lf 95667109314694) (lf 8855274919476792344620) (lf 95667109314694) (lf 95667109314694)) (node (lf 33538930286613) (lf 1022408384407977998) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101272225) (lf 7674737329858134196246) (lf 15101272225) (lf 15101272225)) (lf 3162407)) (node (node (lf 2214797333) (lf 9298185929530488422446) (lf 2214797333) (lf 2214797333)) (node (lf 104465954111648) (lf 1022425977802244128) (lf 104465954111648) (lf 104465954111648)) (node (lf 892971) (lf 972868784883204134) (lf 892971) (lf 892971)) (lf 3309929)) (node (node (lf 88253503491431971867082756) (lf 1035953265466703926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114362766885004) (lf 124807858061382) (lf 114362766885004) (lf 114362766885004)) (lf 2007219) (lf 1144009971319816199))) (node (node (node (lf 1187975) (lf 1144039658134208517) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 8855473103149164445786) (lf 1433647) (lf 1433647)) (node (lf 15101272217) (lf 8560036929110215540756) (lf 15101272217) (lf 15101272217)) (lf 2089201)) (node (node (lf 10805715085) (lf 8412697176895033917484) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296204436) (lf 1022408384810631188) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 130307766132901) (lf 6494001599448057430048) (lf 130307766132901) (lf 130307766132901)) (lf 3408183)) (node (node (lf 1269787) (lf 8043618184630142189620) (lf 1269787) (lf 1269787)) (node (lf 15369576645) (lf 1022413883576811558) (lf 15369576645) (lf 15369576645)) (node (lf 9224444023323630321834) (lf 936853187909517360) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3449251)) (node (node (lf 56628540203047) (lf 1135009369000886330) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396716465226540187664) (lf 855774098549407756) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2040053) (lf 1144013270459334708)))) (node (node (node (node (lf 286739) (lf 1135009369605242938) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 981902372551442510) (lf 7046832169) (lf 7046832169)) (node (lf 14430134467) (lf 6789077437138304417806) (lf 14430134467) (lf 14430134467)) (lf 17114783959)) (node (node (lf 9597722763) (lf 7895990184446622285868) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688749) (lf 9298276032309361573990) (lf 62125695688749) (lf 62125695688749)) (node (lf 8523620439) (lf 7674539171474529533974) (lf 8523620439) (lf 8523620439)) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 8412526041208705155118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104750433446281242) (lf 137998776107030) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 62129454243941) (lf 972881983854805024) (lf 62129454243941) (lf 62129454243941)) (lf 3162439)) (node (node (lf 270363) (lf 8486529193584326639668) (lf 270363) (lf 270363)) (node (lf 5973352521) (lf 101161714024504) (lf 5973352521) (lf 5973352521)) (node (lf 7449927759) (lf 1044949475510779984) (lf 7449927759) (lf 7449927759)) (lf 837764097616855084))) (node (node (node (lf 1597603) (lf 981902375437156438) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 1035953265466703950) (lf 3959808043) (lf 3959808043)) (node (lf 134154915709076) (lf 855780695753490446) (lf 134154915709076) (lf 134154915709076)) (lf 136905641107641)) (node (node (lf 11610988683) (lf 94563234922540) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 76972458213388) (lf 1466419) (lf 1466419)) (node (lf 6510321753) (lf 855785094336938006) (lf 6510321753) (lf 6510321753)) (lf 3162391)) (node (node (lf 5838921751) (lf 9150548926545760272430) (lf 5838921751) (lf 5838921751)) (node (lf 17114325179) (lf 124804905271322) (lf 17114325179) (lf 17114325179)) (node (lf 132506789404841) (lf 7674674287159932289060) (lf 132506789404841) (lf 132506789404841)) (lf 3277149)) (node (node (lf 1843361) (lf 131948912164918) (lf 1843361) (lf 1843361)) (node (lf 1794251) (lf 6644531260) (lf 1794251) (lf 1794251)) (lf 16175145169) (lf 95666437537838))) (node (node (node (lf 1237127) (lf 1080987063388209159) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 9298185951520720978006) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108003719927611542) (lf 855766402504769556) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14020088513050675347516)) (node (node (lf 3288473615) (lf 981879282807193644) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 124804099702798) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 843875) (lf 6493974574551758274586) (lf 843875) (lf 843875)) (lf 3326247)) (node (node (lf 5972959257) (lf 9371981913024715604014) (lf 5972959257) (lf 5972959257)) (node (lf 13624729795) (lf 1044959918857977888) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 8560181054193896308774) (lf 1958125) (lf 1958125)) (lf 3285391)) (node (node (lf 125905692565667) (lf 1117019159478976566) (lf 125905692565667) (lf 125905692565667)) (node (lf 129756332327052) (lf 1044959922079203408) (lf 129756332327052) (lf 129756332327052)) (lf 2056419) (lf 98965106835508))) (node (node (node (lf 1187973) (lf 1135033558861054054) (lf 1187973) (lf 1187973)) (node (lf 11142328842871013425166) (lf 9372026973210245202010) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1794139) (lf 792714904452071444) (lf 1794139) (lf 1794139)) (lf 2040049)) (node (node (lf 14027071633) (lf 9371927868729675431980) (lf 14027071633) (lf 14027071633)) (node (lf 11437512780695877238806) (lf 124804502355988) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003074085041039229124) (lf 6789194540624220913696) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309881)) (node (node (lf 12550627467) (lf 9150422829054728552500) (lf 12550627467) (lf 12550627467)) (node (lf 98531217785703672605851654) (lf 124807321796646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501029) (lf 101161244262456) (lf 8389501029) (lf 8389501029)) (lf 3375485)) (node (node (lf 88859811120685952419553286) (lf 8265123232001670463546) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16174948553) (lf 855780695619272716) (lf 16174948553) (lf 16174948553)) (lf 16980549813) (lf 125353251864630)))) (node (node (node (node (lf 1138821) (lf 119855827861582) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 1135024762163740750) (lf 12416524455) (lf 12416524455)) (node (lf 14564352197) (lf 5903651735997144842254) (lf 14564352197) (lf 14564352197)) (lf 66527500640313)) (node (node (lf 11476787339) (lf 6862999537914772619308) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672337) (lf 9372081028500401651824) (lf 62125695672337) (lf 62125695672337)) (node (lf 1040481) (lf 855771900197208086) (lf 1040481) (lf 1040481)) (lf 3293453)) (node (node (lf 1243022085866012676) (lf 837765192095285294) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1126004372998078634) (lf 1022435872735952918) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 62129454243913) (lf 8560172043696106668064) (lf 62129454243913) (lf 62129454243913)) (lf 3293511)) (node (node (lf 1812127759) (lf 9371972909123995729972) (lf 1812127759) (lf 1812127759)) (node (lf 14027399367) (lf 1022431476971077688) (lf 14027399367) (lf 14027399367)) (node (lf 7449731119) (lf 8560226106682844512324) (lf 7449731119) (lf 7449731119)) (lf 1026915279751708677))) (node (node (node (lf 303109) (lf 1144031962022789206) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 1135033558256894030) (lf 11611234467) (lf 11611234467)) (node (lf 5973401623) (lf 855785093800067086) (lf 5973401623) (lf 5973401623)) (lf 136904835801273)) (node (node (lf 1171471) (lf 1026915279751790636) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 1022431474018287628) (lf 12550840499) (lf 12550840499)) (node (lf 6510288929) (lf 891795194289553430) (lf 6510288929) (lf 6510288929)) (lf 3244321)) (node (node (lf 963853893275631750) (lf 9298140893534214635566) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564857) (lf 792721501991600160) (lf 1564857) (lf 1564857)) (node (lf 136904835899561) (lf 90166127984676) (lf 136904835899561) (lf 136904835899561)) (lf 3424613)) (node (node (lf 11476967587) (lf 1026940568519524406) (lf 11476967587) (lf 11476967587)) (node (lf 14027415749) (lf 124807724646468) (lf 14027415749) (lf 14027415749)) (lf 8892402629997261095088) (lf 981880385204600878))) (node (node (node (lf 598021) (lf 1144037459715145824) (lf 598021) (lf 598021)) (node (lf 90673421238057828838834188) (lf 9372062999808240975958) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12691900403601495359512) (lf 6493974571253223391252) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1720444884832141422)) (node (node (lf 5435957261) (lf 1116987273641574444) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 1022431474152505358) (lf 101716973625493) (lf 101716973625493)) (node (lf 1892579) (lf 7674638252865355120666) (lf 1892579) (lf 1892579)) (lf 3359023)) (node (node (lf 12416393367) (lf 9372062977818008420398) (lf 12416393367) (lf 12416393367)) (node (lf 55530236715075) (lf 90166597746724) (lf 55530236715075) (lf 55530236715075)) (node (lf 1941675) (lf 8560118009296671146032) (lf 1941675) (lf 1941675)) (lf 3457393)) (node (node (lf 125906229502117) (lf 1144050653250650166) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465167) (lf 855762003921321996) (lf 5436465167) (lf 5436465167)) (lf 9224480056518695862450) (lf 1080962875541815348))) (node (node (node (lf 1253521) (lf 1144040757645852679) (lf 1253521) (lf 1253521)) (node (lf 105015240155279) (lf 8855464099248444571744) (lf 105015240155279) (lf 105015240155279)) (node (lf 137453652033738) (lf 104463537242132) (lf 137453652033738) (lf 137453652033738)) (lf 3162371)) (node (node (lf 1543675923) (lf 8855464070661142249516) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136297) (lf 1022431474555158548) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003074083391570215076) (lf 8560081971703559094304) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473723)) (node (node (lf 10805797013) (lf 1008905279020580916) (lf 10805797013) (lf 10805797013)) (node (lf 963880284776317062) (lf 124805710577702) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1974509) (lf 7674737348549831868472) (lf 1974509) (lf 1974509)) (lf 3473789)) (node (node (lf 1035920284480454790) (lf 9298140900131284402234) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1080987069898621072) (lf 936825693676208140) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2023543) (lf 139646903238710)))) (node (node (node (node (lf 1204359) (lf 131950321729614) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 1080983764853276750) (lf 15637749925) (lf 15637749925)) (node (lf 14564237461) (lf 6125039686479826386958) (lf 14564237461) (lf 14564237461)) (lf 16712130777)) (node (node (lf 7453250302387237781643) (lf 8264952087519248678956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914660876304) (lf 1022398488668962828) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8523571279) (lf 855774099220496406) (lf 8523571279) (lf 8523571279)) (lf 3244303)) (node (node (lf 1220755) (lf 837765193437495342) (lf 1220755) (lf 1220755)) (node (lf 9224227823600260169882) (lf 1022407285701640218) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500738633) (lf 7969930276531855818784) (lf 66527500738633) (lf 66527500738633)) (lf 3293521)) (node (node (lf 1318945) (lf 9150666023434607001652) (lf 1318945) (lf 1318945)) (node (lf 14564270277) (lf 15235268668) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 1044949469739319376) (lf 16040911023) (lf 16040911023)) (lf 1080958476085460999))) (node (node (node (lf 1351813) (lf 1035947770123173978) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 1135043453861691470) (lf 12550791339) (lf 12550791339)) (node (lf 135804250415303) (lf 882809990099271694) (lf 135804250415303) (lf 135804250415303)) (lf 1007707)) (node (node (lf 81605370723237347941498886) (lf 7896044227642150830124) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824083) (lf 1022398488803180558) (lf 12550824083) (lf 12550824083)) (node (lf 53332555735073) (lf 1044917583901851670) (lf 53332555735073) (lf 53332555735073)) (lf 3195173)) (node (node (lf 1677910037) (lf 9371954891426951331886) (lf 1677910037) (lf 1677910037)) (node (lf 12416589985) (lf 124805307662368) (lf 12416589985) (lf 12416589985)) (node (lf 9150634525732254580904) (lf 792724797909237798) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178857)) (node (node (lf 8338730055520019054755) (lf 1026943867054456886) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027366541) (lf 127558584090728) (lf 14027366541) (lf 14027366541)) (lf 111830139851395718072385586) (lf 1080959577006932014))) (node (node (node (lf 335897) (lf 1117018060839911524) (lf 335897) (lf 335897)) (node (lf 8707655931444491223180) (lf 9298167939321234718810) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16711885015) (lf 7674566191972782178324) (lf 16711885015) (lf 16711885015)) (lf 2089213)) (node (node (lf 9731956877) (lf 8855401020266358947884) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319140) (lf 1022399588717477908) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 57731139018789) (lf 6789140497428692369440) (lf 57731139018789) (lf 57731139018789)) (lf 3244337)) (node (node (lf 14563877013) (lf 1135006070465806388) (lf 14563877013) (lf 14563877013)) (node (lf 1459221259681832964) (lf 1022431475628900388) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1859787) (lf 936845484885508144) (lf 1859787) (lf 1859787)) (lf 3252619)) (node (node (lf 8412526040113556504708) (lf 1026922976333381690) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62128917192783) (lf 675616913946230796) (lf 62128917192783) (lf 62128917192783)) (lf 8389566565) (lf 1135006071204577332))) (node (node (node (lf 1646745) (lf 1144046255808168048) (lf 1646745) (lf 1646745)) (node (lf 105015105872015) (lf 9150621013826612281444) (lf 105015105872015) (lf 105015105872015)) (node (lf 68725987057755) (lf 1044939577087557652) (lf 68725987057755) (lf 68725987057755)) (lf 3416479)) (node (node (lf 10403094675) (lf 9371981911925203976236) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289616048152) (lf 1022401787874983958) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 131407277777095) (lf 8560118000500578123808) (lf 131407277777095) (lf 131407277777095)) (lf 3350935)) (node (node (lf 87971266199692) (lf 9298122882434240004148) (lf 87971266199692) (lf 87971266199692)) (node (lf 1646665) (lf 124806381404208) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 108864402407484) (lf 15906676909) (lf 15906676909)) (lf 3408255)) (node (node (lf 2751782949) (lf 9371954898024021098554) (lf 2751782949) (lf 2751782949)) (node (lf 5839151123) (lf 855765302590472206) (lf 5839151123) (lf 5839151123)) (lf 8523800663) (lf 963872583899070522))))))
set_option maxRecDepth 524288 in
private def p22652 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x139626684e49cfb014c73e4dff809e37fa209c04d0825166626b85989c5316147144e678aee399a6fcc2131bf137ee0288dfa9beb014c6fa4e27809e389a081c64702050c5e32483169bd3084c6f44dd1844a37420f9c05103e507d602881f483ef01440fb41fb80a207ea1bdc05306f50de6029837886ef014c1bb437d80a60df232ec6450cb907e602881f883b700fc0ed4da580a2369223bc64708ed11f6323847c9c07191c70141bf89b606fa1a9c4d906a5031e02680c68a17135c2854137809e04da09dc04f027504e60278138818b013406240c1809a0302061c04d018504d6027813489e3135427844f589aa13d2284c4d70a11141e26b850683b300fc0ec41e1807e07820eec03f03b9077e01f81de8633192418c4db58c7636d2279c4d509e513de26a84f68c7f18ec31f4e73807e39ca277c57509dd39762bc8e5c9c67191c7194e1d80a2387233bc67700293a0e06c80dd19f9026606080970132159a740c5d7021e027a207c561048609042eb840f082200c204fc5610abe027c70a4e7f9a7e354c1748ca69cfb0d3c1bc463f8c7e19044fb4e7b895612a450b4e798ae207141284e7780a6111a515ca2b1ceb124c2448a22945728ac24f8a5e9ce701ac01081dc9cdf342c61383d51a191a0631d86808c07133c2c886031cdd39c62ef822f1cd939be0f384fc9cdb16542dec63b0b7939a601e80411cd139ae2ef856f0c9f18ec32746d38eb21b4a734c465084d399e01d804107e20f3a6fec03d007e2bbc5ac82c9172136c617882dc8de308bc6d845bd8c9e37f42de46818d021bc2732c2c10bad398e320822f0619398615582649ca700ec01f8e529cb700f401f8e5a9cbf00f401f8dc09cbb00ec01f82a3046a097a72dc30505b9396636d86f68eb71d9c1fc875a8daf1df436b4e57838a2d6272ac1ff16f1392e0328e4b0151394e11c82628b3316642844533880e10b2277c4d50bca14cc27745638ac60f3239cc7590e711a1e3af868700c938de71b80649ca31cdc3b387749c7b055c041427384e607d2357c76b0d5d20260b08e3c8fab202419187d48d131a240324e4f8e461a963b686a491870c8c4614e4d91560c8c4664e4b9c821a12392c7250ebe293635b81a494232844242848709122862508ca11145a12645264a118936127c5084a43943612945214e49949212345124df1891e124c50746919be21a42723c49f12f51ba63b386e89c8b1d9c3adc75b0b7d390e3af87248d371dac34d4e418eda1a4271fc1631c7b03b40414e3b81de020a344c68902261d3c3544df780ca37dc3934e379c6e1a1a71cc38f029e130422c83eb0e4a38de3af871c8d831d7c360464381ca020a29dc165010510be321853a884f109c2e2842e86a30d441a684249c630afc15e8e188c0b18147184e03880e11da3bdc0f101051be638086f88caf190470145bd8ef61bc431e86570b7a0c3271acdc50edd38ce2af85d108f938c609782ee882b0d84018441381c6030a1d9c3a101050c763248413063a105415e82bf07651dc66fb8064882719242b282410486104a3a6c6b70ddb1d7c37646ef843e15022a6c7310ddd11ee282853e88f31d342a6431f8c9205cc23d84790aca175418f467f8cfe1dc2717c0b5035e0612340c6810ede193a18dc649047e0cb418d4e2d847e159a715c3690789369e2c28da69c5308e46d34e27820a04ea712c6490635388e1468346889b10242058030888f11342e584469c43165470fc63d0c02195a70ec4d709b607d23a5c6810e96153270dc54d0ede1df43a54e178c920c721dac6491c2d0ece1da83b3006138661d883ad006138162c28e049c2f05ac18e4e1589b2136c0184e138ee21dcc3a94e119b461d42707c5891c1b18f432b4e0b816a097a704cdfd0ef5381e115828f04d5381605a82629c070ad41864e01845e0ad41894dff82b204d26fec77d0edd1b6e3ac86da9bf707cc2cf81f69bf301440f9859f1b9937de3a786889beb0d341bc42e7807e084c0da81dc85bb0b742e382e69be71a946f8c76d0d69040e20684788203040c08085d6862f0adc18b4def9bde33bc1088cf69bdf08341078cfe9bdb37b469183911a3d37b61c9838f1a4137ae01e815d010537a60da81da9bcf0b8416e85e90be6087c29f4de58bea0b826f0c0531bc1345e68583871a25345668a8d17071234826f1cb4707062d226f0c34f06ed34561c8838d1a29377e32482390acd3776100820f19d93376107820b19b9376e02882170105376610682fa98b705ec62d4dcf875e159a000c2070016000412481c71b9e0a626ebc0530736020a6eac4d70c8a18342eb4dd3866e0d046794dd1874a18cc2d785409b9f1b7435fc76d0d7d37361098051036a07da6e5c27300a208540fc470f8ed61c3a6e4c3ed0105371e1d280829b8b1df43784dc38c7a0ad430083131b66195a6d4c6491b5136be26685e30ae236ba6e0c2b705c936fe26a84ee9b7b101c6d6c6471b5936ee09481829b730c141704db786c600c26dac5e10ae60c9c3274db38efe1bce3b986f29b630acc18646538c86194a6d7c1c509c936b61d7847c9b4f02d413045ef8bde190c6d34dab8c920c5a6d4c2390635160632185810a75369e2c086529b4b0af40fb4da38efa1dea6d0c12905c114ee2f68652882b11f42ea831c882711f42098415006114e629c80810a75) (ReplayFast.packedGroup 6 0x3946138055001e0e04685824b127e343c031837f0392137402b84f90a0a3d04674405780f214fc22f837c80ab021c1c08d0b049624fc687805d00c60dfc05186930d2e1a3c36086e300aa07240d881b319d214140fa82670536168c1be845f0a8101561c08d0b00ba015c02a806306fe13741ab8677036206cc674850503ea14f413385a305353d46280853e9e93092c7a480091e993d3e34980a89e9b24fc687806100ba107c62e81130d523d2e34a80a89e9301e4125893f1a1e3cc4030805d083e317405186930d4e046416182c919f63d1e31b83089e8b1b0434980a29e8724fc687806100ba107c62e8d1181463bfc089493f927e344279cc0f9022524fe1c28d0b071634241bf8df5071e34341c28d0b0726344c27c84ff0a0a33a449f83f3070a342c1c58d0900a60e3c68683931a263cc45a08b430766087c11183bf076e0ef46718cf317c6159c0d9824b1e723d0602e806304d2021c0f580a31e7b3904364493f895e0e1468583931a26140427f837f071e34341c58d090cba141467480531e623cf407280f1184e0a246798269125212ac49f4f3d876614bc1fb4f3186fe3cc4687838f1a1a01dc1c98d131e563cc4687838b1a120e14685838f1a1a0e4c689807d06fe049479d8f3c9e7f1a940894f3d869a27041bb4f3b89d2179c1f885429e73309c04b80c29e6f018403181cb02323cd636286aa9e673174030805d077e2f8c04381131dfe0292798c46100ee0dfc7978d0d1e6234241c68d1308ce3caa798c4611e5e34341bf8ea71a2e01f41b4846b0b5e150a797c37f07060e246858ea71a113cb60ce8c269e5716bc1fb4f29810e02fa793c05d00c6093414c4f258882067464b4f239c820292790c08f01be030a78fce0d1b6736cc1864f1d84c2098c78dc21b03b93c662fa81291e2f0b84172821d03b53c560d981cb03da137427c853e876701041d94f138e62186a788c5f5089a10aa787c0cf019a33d21f4c0db01a230821f1c3e300ba0fa2786c38f179d0f9e0ff83e69e1708bc136475f872a1d7a784c7310f01096612c81da9e0f010401d83c89e0b055409c4f0381c20312780c197184d3bfe34a86a89dfb041409b4efb85620bb277cc22b0b2d3bde2fa85d69deb07042714ef3838a178c2714ef185623912378c3230de13bbe19586fd00293bb606980a89dd705a4188440f856e103c18b4ee982523792773c4dd06b53b9626b86110bad3b8e2f98dbe9db717842b98eda9dc3023c0184eb98b423ae276ac32d1da93b7e0a981349dbb075c2784edb864e194276cc5f5025210aa76bc50d0a113b5611f83169da708b419286568b2f02f42cb826c9da302d42c28235054209826dcc1ab010517a62f48db89d9f15941304ecd82b204e2765c1bd00613b262fa812908512706202842890132704334880913a53b1e1b084249d8b09046d54ec3816a3b0609481889383380c4e0848b13713afe15b82e09d7b183c32e4e8f9d1e197275dc15502693ae6198865c9d6f1a943414eb5875e3aaa759c22d05660c42758c2b70bad38de2c280b5079d0f9e71b83e69d5f1dfc33f864c9d5b15bc2ef864c9c070ebc7014e89865a3a22755c585016a0f2a704ce090c9d3aa60dc81d8863b05cc18e4ea7869a0dda20ac129057210542164ea58b3a18341cc83a70a0d3a8e20284249d430d6437f80648ec3186439d87609d3f15f41b38dbe9d3b0bc416f4e9b812a030274cc0fd02693a5e33f87629d2b04140ab81349d27089429e4e918472385a747c55d1c493a361438289047a07da063c095018d1db62be876c9d171a14371829c9d1308fc6d54e87880e0da42124e85881a381a730c369080a116c2f884249c5715f47154e4b812a104a71cc0950185381e1d784769ba70acc18947738afa1dca62dc0e5018926be111853c854f0aa41538082901312ac4d7477d820a04d23b9c5f10edb0da46df476b8d0a1b8c14f476786d217c427b476581c603123afc34d06f51d7633b867c8eb300cc7254099809a02623abc0db1c711bc632086f08af315e4730427380a209ca3a7c22110111d262c68e068e8f05e462d47458686374a270c4cd09c1072601b81c8839700dc0e541c7806e071a1aec03906b90d6601c835886b700e41ad40a78066029a051c0330145029601980a4815300cc0544131808e04c208ac035022902fe02280be83d701240f541ed809207b20f4c04903d1046601a811886bf00e41af41ef809207ba08bc035022d044e01a811286df012c1b7437180960dc21b6c04b06d90dce025837289fb133c27e47358ee61cd239dc77d0e751c263a787088d871d3c36146958e9e1a523a1c74f0e891b863a786e08e2b1d3c38a467b8ebe19ea389c75f0e851c1e3af87068d971d7c36546a78ebe1a9a380c75f0e251b5638086d488f31d6423c47378eb21d5a398c7670ec91b963b386e48e1b1d9c39b46ff8dfe1c32396c6ff0e911cae37f872a8e431bfc39047198dfe1c62382c7310e8d1bf639886fc8dc71cc437146cd8e621b32362c7310d8919e63b686788d8f1db4396468d8eda1c1233bc76b0ced1a2e3b586c68b7f1d742df40658d1a0192342c68b00c91a0e34280648cfb1a0c03240158cfa005233dc67b002919e633c8014861b190418643138c820c4a187c641061d0c4632083108c9b18ec32646518c761942271c4cd09c5)) (q (ReplayFast.packedGroup 6 0x101477b464d8c9a3a5c30c4f7982ae04e239dc73b0edd3dde3bb87370b4d3dd603b8134949b1a1c5264f738a3618627b8c7810e6218623c2c6f90f0a383236ec0d50532028c72086dc9ec33d8430c4f6f8c361cc43aa45bf88f216fa7b6c22d06193dae286828d0b513da60da81f29eaf16242fc851b1eae38327b3c36106a53a763c187810e721cc4271861b03823a727afcf5f0f05075e0eb857f04b91d4e39a87529e273c4c3c04f658a36138c7b0861a8edb0da43b68427085a0e9c7b1c40508d9138628d84e09ec31cd43b14ef58e723bd229bc2bb023a0b8229ac57d078a0f346df80eb0a6e14d40414f5f8e6e16a27aec5e10646193a7adc1731b793d661b4842c820705cc0814edd8afe3b72207c649081d3d5e70885a69eab041c08486218c5618842eb41c78592071a7a9c109020e175a7a7c0d1014a1a4c38083d506d907a60f4867c879f03dc08a43c7879e15541e34f4d857a090470b4f4b85f63d162a686aa9e870e041a581130c120d6279ec4fb03d507a634581e904ce030279bc03301ae19f2799c4ff06f13cc6280843f06f53cbe2ab856507951c9639284549e5b15f42bb81f09e4f0d2c1ac46bd8b3a19721abc3570d793c961ac86ff0d31345e2a0807d08d9343e03b846c9a1703ac1fb4c5d8c12044a49fc54f0ab60f2a304c6ff0d5914c60b1846c887b020403c83f6878318dc2a043b9870e1a1a17ec3b90782159a0f8c225074e18dc2a14059829603dc21c813080af06cc02c805b0d9a153436281ed05fa14440e5405588da179c30485d68037105c20e85d680230044679801b01e234340718c270706342c49f8d0f1e4a3cba00dc01119e60dfc02a8d09071a0e246898d0d0b660fdc79880551a120e04685838d1a26004467982231bae006c49f8d0f06fe116c1bb4055802233cc798804100aa34341c183911a16344c1118dd680ab01040088cf3127e343c798837f00aa088c041804f009a325c613841f1e86317202acd17002233cc1bf80411e62014c041821b19c6085467481b3044233ec02b8be31a2624fc687806100ba018c20f8c5d05923cdc08c85130d461aa4345869503d602941338085010e0304613401183e2342c1c18d0d00222f8c1c0805483e300445f1893f1a1e07c46868f2f08823c847968c9686fb0aec18443578d1607aa0f8c01117c6015c075893f1a1e0dfc0f8845b1e5507c60088be300ae3cc401d80eb1bae24fc687837f06fa14c4079c4c308d9015e6898391071a343402ac3bf1a11004602b805519c600fc1468f3106fe0044015801f01ea07c410f808301e6309c0728d0d071234242768f4d048e076a079c01f06fe00fc798821f010603d405080b701e60d5c68583811e6634221abc37f06ae10f2370c10b0bad10f6016837683e3004402a8ce3007e24fc6878f3106fe344c68b8391071a3434684843d004a007c07280c101063a9c6fa859f03e210fc284401180aa338c49f8d0f06fe00446898d1707220e346868d090dc201e41098ea71bea116c21f859907ed2d0e07b81128dc3345c689838d1a120e446868053007e3cc41bf808301ca10f66138ea706af24fc7928d0e80230154671803f127e343c798837f043e004431585f1083a17d429f8d091ce607840ee82e709f20e240418247036233a468680e51e9d004602a8ce3043e015c62e893f1a1e3cc4030805d00c60dfc5a08b430022342c1c183811a1a342420b84ed087a175c0dc81dd03b60b0c16a8247023233ec35486ab0dc2153414f835705fd10f631085430a7e18441f8846c802324fc687837f0022140421f837c80230154671821f1e6200fc6eb805700220b0c79e8d09071234340728c27087a3c9c133826903e633a2793c2c300ae31740308d011e4e046435386de9e7b014c10f8c5d007e24fc687806100ba2d045a1841709da0d342eb811903721aa40ed80310d2a091c04280a280230154671821f127e343c5a08b430022342420b84ed0bae388e0dc81dc80230154671821f1e6200fc6eb805718ba0e2468680e5184e10f40ee81d9048e1374043806100ba028c34986a70e0e044c008835c887b021c02a8ce3127e343c02e806306fe2d045a1802f036206d40dc8ce90bae09a421e837b09f2029479e81ea85b7087c015810105b613ae27581dc86af168c1bf86130a42344c10f834989da150a02bc05519c600fc49f8d0f1e6201741bf841f1a120e341c083891a26342c686821f1bae03946138087014a1a4c34b87070dc6340402b850519d209a4793405780ae13741ae834906f101567a2805506ae31747a582251c453d2e01e893f1a1e3cc46eb8d0b0702107c6844f4980c2017403181c70d8a1aac34b81150012028a7a1c0f71e650d5e7a2805504963cc47a483571a160e0468483b3009e013464b8c2701ee021c7a14d1180c20174005800f1a210d5e02a8f451e62014c1258f4906fe020c00c893f1a1e01847a586a906ae044a7a7cf41184d3d2e02e8f4a9e9301840318219044a33a467d81b30592046479a81c69e8b092c02e8d131a2e3d3c49f8d0f071a342420f8c5d1e620184353811301ea0d5e07b8c970537110409b4055849601546898d1707220e346868d0901ca309c043893f1a1e0dfc20f8f4318ba03dc64b84411d4d01567a48d09071234340728c27010e092c02e8f4500f23d2468483891a1a) (q (ReplayFast.packedGroup 6 0xd4016825b1aba1406280837886db153417f4265874e3cfa12dc38506d904ae12d855704c901666358059194e3b9c359850319e2055409582db01ea006438186891ab603246eb8f431ab93b9e5bf8b81029605246b08d531eaa406c6f3c44320551ace01586b28e070164653850319e205540958c6b05b603d400f8b7f170202ec1d98d5d0192012c34446b3809601246ae902d1a7d1ac606d814705b603d401286218d12011480e450380b2329c08284e7831e3352095c059194e00b45bf8b8106fe140c6ae80bb1ab60e2c6b0844106ed01665bf8b8100b235741cd80bb1ab604ac1c583891ac20f3e6af9031060f058c0778ff483df058c818412b98d604fc02382db01ea0094015812b09ce07bc0ec83070d1202d45f68261019608d40608c2c860f04fc02382db01ea032434441ef825613746358b8116fe01646ae80bb1ab604fc16183cf0d521c241af412b80b235741cd8c6b027e011c095803505b600ac0ee82c305760f3c35186a90d161dc406483071bce0b8427c85050b8a34fc73f810f03de02e48044307803203246eb802b03ba0e6c0168b7f17020c1c29f850105b210441bb44eb804a007c00c802b1e2102ee1cd8025003e006401584ed089a077415d85f51bca175c3118f5080b331ac012801f003200ac28180591ac202ec6ad84ed089a07742fa842886fb035c6af40bb887204fc023803505b60094015834b06da0f3c16181dd09ba0d6c381868d0e1e02ec341436d8872011c16d80250d461aa4387877101770db406480bb20390166281805918d600ac1d3837d1ab61ac431084eb03b91ac6095801f003200ac064808302ca058c73f8cf103e60334803462189ba0d2c09f8047006a0b6c03286ff06b5140e1c283811ac20df46ad405998d604fc023803505b601646b083a706fa356c1a5862100ca1bfc773802b0a060772310c025003e0064064808302c633c4066901c8a0731ac02c8d6109d70aec1d38025003e00640158b7f170211342fa862105c240ac77b853e86fb00ac27681dd05760df46f24059827e03d401580590d621a942758d5b09da0774161811489d7016435886a5027e1acc1e784dd0586077216dd02f1aa608446b282091a4e080c69f81fd00562dfc5c084eb05b6140c0fb4f47832e30b2359c34b00b21acc1ad4f3f82c63f9a275d02f09d60aec6f244eb803e00640158025089a40bc6a982111aca082469381fd03ba13ac276842c88af115c79f872286fb0e845c081650c6e40ac20e8f4706fa0b9477b903389da14fa818c19319e140be19b8d589e8f05947a3427986e209e41ad502d8a0a07da80fc025203d40ae0b283a71ff73fec23650299abe0e5c1bb502787360dda812c70f06e2408e21881388c5f18bc7a95007a00e30b2810c34319e1407e80a901d818630b280dc10900563d4c16c84eaa03307dc69f5017985a40560c8818d194e041466a500f8c2e403a809c0d70149404604480a4a01f0d0c6a9500d87060db2805c33d1ab1402671c8c2ca00f09fc6ac50059e4230b2801c1651bb5400635a81a49fff03f409b4ffb88b6131c7fd8cf09ffb0ddc6ae4ffb831e064c6538feb19a93fe61d184c508d93fde02583b89feb006400f80829e8b06e41604017802e007404142d985b20b542eb4dd982920b1c6ec8f4502313a86025834b1d411b06031824b1a22072436086c30d261aa4051800902253fce0a38f389fe300d40d286b50d6e1a94002c687000a044a762c2131d891a2601a86889fdf00d40a5838f0d113fb61a584fb06dd3fae0ac8efc9fd310142274fe78076039c0414fe586b209e6346871084e309c413c85669fc703e47a14fe18d46044a7efc0f9059204527eec39b0a0a39f21a4c3a106913f6e3428fd98a9a0bea7ebc0f91c9f052c0898e4f08a93f560828dfe9fa707fc0d981ca8857101422f85e708553f461fb857707993f3e04b827101813f361ca8ea69b8f03c46e3473d80720e2c3b8473589c61cd439e4bbd977a13045dd4fcb812a38527e2c5611f893f267db8b5517220b2c5754fc7819a2b5a7e2c2631e3609827e1c5a516913f062c18fbf8b86194a7d9c4d509ae263c4c98515132139567d98e5516c93ef62d8853895f3053c0a38af89f77037c7d54fb9807e00ec1314f1b89aa136c78d499f933e266a7dbcfb715de0b145724fb7858e0b245ac4fb596da0b1c5734fb3841608145a84faf9f5e1a0a7d8c0d301b62ada7d7c6a502313eb616b8f929f57023c0604fa99f4e2e341008b789f4f083c1028b669f4b11e437b83109f4709a456e4f578ad23d5a4cfc50f133d3e4e26a84db1f2529de53b8a750a3629e253bc5110a2a29da7d0c4df16891ace38486b29f3f012c0238b109f3b17242e884d709b20de42254bd19f3a130425f8bd09f3b2f3425e8bca9f37135426d821f03b93e6638286849f1f00f47c74f9780ca1bfc1af4f9583ee0a0a7c9c21d03b9290e32a8a1114853e4659d8b3305922b8a7c7c0ff012238527c6c4d509ae01fc03e853c9f170e942d98f8981e20fda0b8c17102da00c27c3c5890bf2383276ec5f31db911ee1cd847a9bef37dc22a4f8585ce3b142bf8dbe8537056414d447b843211ea7c1cf5302693e0610b81f69d8b06d40ec42bd857a3b127bfc4f7043e36fa7bec57d06c613da270c5db09c13dee2b785111d393bde26b86111d2f) (ReplayFast.packedGroup 6 0x88c6568ca705920f8e1258f4880b332f42588bdf0a860ecc2d185991822021c02c83d70d321c841f1459981c2062227fc391197e0e3c65d806100ba0dfc2bb8f2d195a0b2408c86a90d2a04cc0548c110496329c07182231bae11ac2a140bb869a014c020837f161e2c3430f84ff19720e3c1c88cbb197e13b410f8f310036107c0dc80bb127e3cbc0ed8e190b0a159a27fc37f1d4e37d43088625069a0ef40298041161e2c341db836909fe32fc1c98cbb08b6006c0dc803105760b9c7118599087913fe1a680530082087c27f8567036e00c40ee8121017518961bf83bd0c3e2c3c58680271d4e37d4312823b04c203c410d801708c232ec1c98cbf076e13fc2b3462580820dfc7538df5080a1844224845b06d2076c6f4843d043e1662310c0ef0311187e30f83bf1971187e1a6805300820dfc5878b0d071e0e4465d8cbf083e13b410f8f310176006c0dc81db015e00c2281cf390226322407a809b006113a60aa8e3a88f7192475844579d22377c1e9c16f02d63852138c27101c602621cbc39706f10f3e1e78a19094229221e7c4a7093a2892144c07b1a1d0a06144855d050109b62c6826c86fb1684198823f068a0a1a1b7c0e11c710d7e206847685b708bc6e1425b827e2d0a0adc10d0dc104ce043805881cf15f43b340138026402c67840598196029200cc3d32019004e0098079203d004e00980ff01fa33546538019031633c202ac39901050066009815b00323fd407f8cd501fa329c0708f468033004c07e8ca700f603fc66a8025032e4072009c35f0266055407380131aca01546b0839300b231ac16d80f5003e006434481130096011400386a91aba30b438480e101060e541ac8d5a8267039c0098d6500aa35841c9805918d60b6c67881331abe13047f8413386be04140bf8c6b01ce004c6b280551ac20e4c02c82db01ea0094075862081cf03241af801f0032039c041815519e20334069836e81cf004c6b280551ac20e4c02c8c6b01ea039c6af80db19e2358c25d81130d5a1cac807845881cf01fc0738d5d0026359402a8d610726016463580f500560e746ad834b1fc21c3c099825b06e104ce811835e81cf03241af802506fa04cc7fa83971abe030c073437d8192004c6b280551ac20e4c635802d06fa33c4358902886fb0d7c064815506fa3fd21afc0131aca01546b0839300b231ac16d80f5005a329c023868906be10c421c8d5d06ee0df61cb8d5f01ae03441b7d00517d90d7e08986ad0e560e4c22b84550c2e068c8108d52860f1c64032425b89f213ec80c40e781a230b202ac05519e2039c6ae8399005a0ddc22081ef8326329a098c10502fd039e02a8cf101ce357c01290150a0630b2073c0590026359463582db00aa33c406d83870096039a084c6290c3e3d4a02ac05918d6007c00c816300aa35746dc80f5073e3d0c6ad40e781ea1a2202ac055194e058c00f80190732020c070819d185901560b1801f003200b45bf8b810212041c0738d5d07321104041837b035a0152073c10519aa004c6b2816300b231ac01a82db003e00640738d5b073e3f9c0418bed019202247fb86930149039e0828fe319a90166635813d00c2051c09f814b029233c46538d611aa6041466a805917da02240f78d5b026235741a580e71abe0e8c183413196fe2e041cc8441026218bc7fd41ef820e2dfc5c0839f003604c631284431ff5039e792901280b331ac0a58d61028e33c4030813d00263594012801f0056039c7f38399073e0e8c6ae8d5b1abe0d2c02c8fe506963fb41b78d3f09f207da02cc3d52039004e635801f0262004c0a3814b19e209946b04013826201646938c6b003e00640f780131ac20e9c1328cf104b6020c06f901684b7007c1328cf1074e0b6c07a802b02b205946a982c9022a1a8c354868b0d86356412d81f304fe405a12dcd3f1cfe3c52009c1ef02621acc63582db01ea006408986a30d521a2c384837d04b6356c1c5873d1e4e0d7c1ac8d5d09ba004c1cd8dd708f614fc69f84f903d607b413383cf02aa058473f43cf99e203347d58c2c86fb0b6c07a80c901d63fbc6af425b81ea044c356872b0d660b6c00f83bf1ac6357c7f7838f0976032406d8455076633c42188155194e10e47e68d5c83df0164309863301ea31ac08986ab0a9a349c16d8d5305920bfa098c25b0c4e31ac3598bed04b607bc6b0814b06fa03d416d802d079e04c43818689070a3ff21bec2db01ea0dfc1d2837d0d1104c62188bed01ea31ac12d81ef1ac2052c08986a30d5e171c2e285c1079e3fd40998ca7021e04c4225802b1c7240b46168e7f202a058467843cf81ea052c08986a90d660b6c0648fef0e7a357c6ad84e907ea150a0f7c6b305b603d400f8019074e18ac20e8d5b1bce329c09f81ef010603243448389079d379e1d386b305b603d400f801902b2020c0648de70d120e046ae84411ff5379e0828cd5011200641d3801f02b2020c0308147029233c46a9830701c240ac6af8c2d086211046ae834b1e9d096e6358b7f1702096c09f814b0292329c6b08d531eaa379c7a9425b97da096c0648703819630b401280c284b72fb463586b301ea0b6c344837f02261aa434a8025005a2dfc5c080a5001a02240438cd5185a0414086810b194e175c12d8d611e6235741c18d5f0a070394061425b81ea0b6c344837f0226)))) (q (q (ReplayFast.packedGroup 6 0x388e017836319791d4e3a985a69c3f1b6c39b826b0b52078c76b4e098b3a183428442638aaa15941314e019e4206126fcc03f007604aa6fac6250a7137a60ba80ff031130be0ca8c2e9bcf00b40ba4dcf8aee373a6f0c5fd1de1377e6678199192130960e68262984730940ce8c948a07064c2814c0f981e324c0ce8c22981f064c0ca8c0e988f02d40c44bfb988e06745fd4cbf8be632fa6e4c51b151d159e1dd83c30acd371e0e082d09b7315a47b24db78a9e156c1e24d658b1a16a265fc57d1b7e32fc2784d6380ca1c841f24d5d8a1a0704278437580a60dd40184d5b842e07d269fc50f1525345e71c82809a2314545414a53947a29bc24c8a5288270a0c209828a9a1f3dfc2a08dbe99ab0f1c1e580411c3132fe0e88db6997b13dc7bf81d89977146c2ed856917be3e1c14687831dea0972375c1e705d609ac36d86ea99731ce439b84e3049216a265bc56f0bbe138a65ac3af016a16141e64cad87e63722653c11d030532763278e350cad313628d8c119e263e1a5f6c6411f492f7e2c485691f0e146c7af46038a22180a5c0c5e30a361d3a5a1c5851e391db67b785a88e6b15a428787350ed92c3e3a78f091f0d2926193822b051e36d473c86d58daa1de250cce091c191e162b585e10bf23e1c28d87830f021dfc39c87310cfe138c30d82c50c9d1bc67ae8e350de11db628786028ecf0acc1908f6c8e9f0bd42fe861a8bcb051c7f845358bca14d2297c56b0a5d1c661048fd88e130e0475047078be21db229dc6010a7505861c981608e070e9c68b46e18b12387a031c39300c502760a4809c89d3013c27446c982923f7a360c14702251af61028f3c838f08240e343c1844a0f0220dc21f083508f610f823c8d67058c7fc44eb824213aa358c1531ffd0d2610f83488d5f086481644e18ad21382351c5511f891a661cd8f328d23032c794425984360962317c0d11e1d0fa606e83e88c5717c47434273842a09ca314c6411c01189e1098f688c4b183435e4621836a37e230fc3951be9166601f8de88a771e1432b452f9d5e387a27fc2bb09fd0ed670c8e31076914162a285471e3d1406110853a89eb086c0ec44598446150a211c5f109e9106e1d0903287c7011c0a2868686b3076477181da84cb039471c423d89da07720d8c0f90296044a0b0c21101770544343406382a2185c22c400780721c1c343800706b101660718e9a801f003c65a838b19760e2465c84c3001e32d41c08cb7071632ec1c68cbf071232e41bf805900c6313401e815f0176003c65a83890c4232e205dc05301060fdc7e8852f1cf9018e0078cb5070232dc1c68cbf071232e4031803f043e02ec3108dd68177003c65a838b1976118403b8059070232dc1c48cb906fe37847e84063993a003c65a838d197e0e2465c80631f16329a031c05917be003c65a838b19760e3465f806100ba018c12586c11a223d2426e82c9015232b434b81f10dc6168c14f409d8592046202cc00f196a0e2465c80eb071a016465f40998d22069202cc37f1e55003e0078cb7070e32fc1c18cb9070a32ec20f8c4d0132327402c82250432088c6568ca1194e0b240d983e3013901661b4800f196e0e1465d8387197e0e0c65c837f00b102660078cb7070e32fc1c18cb9070a32ec1bf84ed043e01662d786310a85003e02c806100ba003c6448099197e0e4c65d83bf17be022405286930d4e3ce420f8c4c8133016404e837f1bea141465084f9013206c4013834d00b20ef479980bb193a2c3c586861f0ace08dc11e8625194e092c7a08c1101ca030204cc059013202761df8bde81330dfc1a68059077a3ccc0078c8901763274020805d00c62c3c58680890c3e159c13280a5189a1a4c3658df509f2141465081b303d6099c04e8ca70b3230440728098813b3a9c6fa8611069a014c02082230c4a3e2c11d8f3b020200c2049c2231b8d003e00780931899026e04e809b0acd024e1bf834d00b22c34587841f19760e4c65f83bd1e6603fc0298041076e159c04d8031037a108c20d85010bad003e0498bdf02c232fc1c98cbb0c4e02ec64e80530082018402e806306fe18a464a81630c561b2431786930d4e044c08c800f059232b43a78ddb194e328412586c10a263d040f58c1104ce3a6a317c133014a304404280c28c57018402e837f1c821a94089811900120b240518cad04961d3c65346298c4e065471c8c108c4f0164310c0ef01ca3254281c1951821058604981110c3e2f7c02c80bb193a0d34029804106fe2c3c5868f330a060ef42b3809b006206c411b823d0c4a329c1258f49059232b43108225076605840c4462581e2088c2d982ac8c3f0edc02c450386fe0d3402c8f3301262f7c05d8c9d00822c3c586802b04ca0edc1de856684cb014c030805d0a061aa434a81330152304412580e51f9e329a049c3bf00b30d341bf8cb9071e32ec1c88cbf083a3cc405d8c9d00a601045878b0d00b20eec1e1841f0036024c01280f502b6187c13281828c3f3134030837f161e2c3403c8219044a088c6508cad194e06cc16481150d461a2c659859918223ccc2b3827d01811666031837f04d207ac27c83788127014c2cc80931d951666799856689ff0ae4018405981762f7c65c8391197e0e3c65d8c9d069a014c020837f083e0da462684ff07960ddc7ee846108be32840d98059044a) (q (ReplayFast.packedGroup 6 0x184c32a8581039a168c33a80fb02d203ec0e68f870efe1bcc3c187370b12160415a83130452151c00a83fd0462176c2ee849f1466075c723423187fa005415a81cd1f0e1dfc3798313045a08c4119854b0a8e0c3c16d80fb0bfa1e0437482ef0e6216043208e45080610041fd82f705ea1d3c73e82ed05d618742918521028a07ac22a872b0d9d0bde7c387830e720cac37d8e430cf60bdc01c850d0fb50ff607d8641056a07347c387810efe1bcc189854b0bfa176472284710a5d005615a81cd1f0e1dfc3798313045a152c2a380fb0cfe1e042fe8641002a17647ae8e4507f60ff43c38f5f0f250ff632082b51f0e1e042a585fd1c8a0fec2008403045a08c411985470dd20bbc47e86790e460bdc286877311423d7c46e42f79f0e1e0439887830e6e16242fe85a70c3230441c782f908a9005615a8f870efe1bcc189822d0b0200542ee88a909363d7c4714015856a3e1c3bf86f3062608b42c087a3046208cc2a5830f05b617f43c086e905de1cc43208e450806100417b801505ea1d3c3668e7d05d6148c0f542f78f460bda177c049008e0bba17bc7a51ddd03ee0d781cd01f60bdc27083fd039a06bc07d82f70ad63e1c3bf867f1eba1bcc3c187370b120ad416d83130452075c1ffced11c06242a1fec1cd035e03ec17b84e1039a06bc07d82f70ad63e1c3bf867f1eba1bcc15a82db062608a47618ed10b0a32ec48742f78ad63e1c3bf867f1eba3dbc2ec82f707fe059c0c1812907f90ffe2f88f870efe1bcc3c085fd056a1904189854b1c8a0fe41fe81291eb10ff6701889c85ef15ac7c3877f0cfe3d747b785d90f021ba43c187390bfa0ad432084330bea3d7c094875b11ba060c3cb87990c0a059c7c3877f0de61e0439885fd056a190416d83130a9608cc1188e4507f23b2422883ff07fa187430c801505ee145436681ea886722843c4848081f707342a480fb02ce38ba07dc1cd0a921cbc2bf85f10b023e1c3bf86f30f021cc437486e50f061cdc2c485fd056a190418982290a8e152c39e82f50bba1d3c6f082ed0c3a1434290843301f613c47278dc68e7b075c70189868e5f15240d784e10a923e1c3bf86f30b020ad418982290e7a2354397473d856a3e1c3bf86f30626152c16d87810e621ba42fe864105ea17745c0874f1bc239f417682eb0c3a251c2868a810866078c2cf8a4e8e5f23444ca4549835e168c2c0872f02ce060c0948e030a911cbe7c3877f0de60ad4189822d1c0623b20ebcedd1ed6075a270c1671de912062ec852f1f0e1e0439887830e7217f45ef8c4d1eae13847b680dd05f20bdc39e872f090123f67c387810e621e0c39c85fd056a190426685db17be31347ab84e11eda391406e82f905ee0e2c1fd8df691bf17d4212842906ca3d92468c5851975073648088611ede0c8c0e688d1131623cc0948ed1016a24f47a7818691a307344808861064606bc4688ec31da202d44888f4f030923560d78ec291a324040e6886106463dbc4528f5f11be129446a42a3870e29320e6c8d10546234415581cd0ce605a46d389291e71234648081cd0ce611bc7b78f06839b240443083230ce623447018981054604a42fa883d055637e449882db11fa059c0d581a7030e02ac4a881d3039a020c2268f691d9125461a182dc91a324047b788d091fb23f416d49018b020ad45158a7b035e3e2c4a88f530efe1bcc4d08ed112013e2e2fe82b51e120b6c3bf81670de606144d080b5120128ae2c086731f1611bc5154fa58bae056c1604f8b8b0219cc7018a5e9ea717f47a94f6f864a21823adc731099a176c3ad8f6e9ee717743a74f6f89c23db41aa845108493db62ed8f729973176c65c4f69873e10b24d0c22d0ece0c4c4d081671b753d9609380829ec30d542164f5f880a116c7644f558c22187a430c5fd0bb214121abc1b306ae072a3edc0370fb6139476e88609ea73e1c7068593147515264c388ed1e4e29b2282c2b50a0a193c2a48a188b3f18442cf85089ea301e403b830885af0b5c0c44f4f82ce0b6e2ca82da9d9718642d384511d953be61478ef8876302b41d883ca86c715f470c83630061094e369825286c70d8c1e24efb85ea3bea50cc505143115263b785491b8a195a7a4c22b051e094a468c4ab11a13d1e15a83129973146c65c4f438dca0b32778c5771de124fe2a7893f079a3d061ce83f69bd708846f54f3f80ee0ab279ec04100760f32793cf271f0d3cee1938a188a5f16242974f398452370a799c51b1ec21382798c28f17193cbe1478bde8e6737143994f2d9d7a156c1af4f29832a30ea793c77f0de61d9a718c4cf1c6139b6192822d0ae639b253ac51b14e93c962b484789e3f060c0c4809102e916662e184d50b320b7a78ecf2105093c5630785d69e2708b464e4f11807e00f41724f0f8b2a2862784c5951c1924a62ca8928945b0fd46ed4a1b945a12ac2518a1a945b29842508a2c9253164c4944f078946239277ac0b5030938b632285a11c593bc603a8041007601bc7e88f0685470a8c11a8da691fb059c0c148f791ee144447e4ee784c60f32771c041007e13da76bc3af07953b2e1ed84ca9d6315f41e44eaf89be0d6a753c3910d0d09be024804504dd3a8602880530a153a460f387489d0f38e41434e7f87b63aaa73ec5150bf6186a732c02d005e399271dc0b51e5e369a718c58f0e95) (ReplayFast.packedGroup 6 0x136c0fd851f86662dba28cc4d709b6099c0fd894909aa100c542866d1a7e2da45b7821106760cf45b38b3516da03640a6851f0a32220c54488871532144c3b545198a221464433886b0ed62a2a28fca8509aa135c439887715062a44549851f0ed70c943b54d3f9292135426b81e715062a4c2b786f112a726740948db29293396419b8b6f066e2e7c4a4895303ce135c2ac83410ac2396419b82830ba636ac76d8e2f1d5a100c546866b060a34fc1918db09d5b0cdc26b85590682158472c82830ba636ac4a48953170609a456881e71db615443368a93064a23fc7dd826092a738bc26a84d7139a2744288850f13ae19bc4e949499c5e15641a085611cb20cdc14184d509ae254c4a789490cde14447564edb8c0a079c4934e2f866e38bc5df4ec39d2a2c6a757cd3f152d254e26a84d7129e254c28789489d5b2a444eb81e712ad397672e8b4688072a1426a84d713e2100c5464e9d9d3a0e4c1c88bca9d3b3c345e94e75870e0e145e94e5d966a13ec5a74e5989ae136c7c04d3f89aa135c69f4e4d9c1a2d3a70dc5610ba6386a717c63309ae089426a853f0f920e9c717473389021ccc3b34a6b89aa136c5354dcf8fce373c4d247e79c9a0c9c19289728f93135426b82250f91115e2ac855f0ba615444b987e708ae22aa3e4c3a10a7d0f4e3e287c907a5394672e87a69c932a9459c824b16651ea63d487a707a539162a8856104ba39145c64e47841208345a94e458b86174c16f8b9b16ca2ed4162824911550a7e10680d9053d38d65e384bf17850dee26b84d908820dea717c5d10b861092711c3271cad386e1e98e169c1b3e845994e0b82fa05dc04f4d3f9a7e2a2a055c5d311fa158426a855109b6170c16f8537127a385405582609b9f2a2c0e289069b63135426b8db09b8f18c42144db38ba6170c17049918abe15444c84a8789b613645434db1932e143c4ce4d1181b20bea65dc2b306460b3264ec5511f7d313610c8e1c952b135426b807b00f214f2542c4d715092a1e0b88e32950b2a1428d850f15212a1626a84d71a222a22535c21b03b529765a78fc31671293e00486c094730984517c537015638523b0c1051f9513f62fd85db0a221d8427e4a2b9f462de24f1c2b105d523361d183f6900b0e942de440f8bea3c4420746438746190a401c8bd095619a446647ff93c6201422d87fd0ffe380c24c88028c9b176432649e393c6380c401440d8c1e103443f49e3890e1ff218fc59d0c1a3a82081c9e302060c7a43fc04f00a6113a40fc821103e00c218fc31f13c621fc25484ab142521fe43f887d0639278e18f8a070956278a18fca2b065e0c7c515c66913c612544fd4a2981fa3b7a02ac05300a928962b285571e7928160708f51068d27c64f88e0314d5055e0ab8efc93e327c42438a3893e3380c53584a313e127e60a68a4c93e32a544f0c669122109ae2c8826a934315cc79d49119222380c52e47998ae61e624cac4cd1e49264605683cc8e9b13342b78e1b1cd51a0634083108b7b135c26a853e8b771d340d245b98b7a16e42dd8db28b7338342dc85bc92a315ac327434f8a1614241a7902684d708cc0f38e5904d5251e1128308927b087c0ed4931987634040c88cb292530c9c0e28d3292231284514490b867638a2480c091006123f62fa803f007a0b8a470ca111c911d6e285875b0a11237671a8e6291a3161477348a18b0a382a430ce351cd515de2bb83f10fb70ebc1e247b98aca0f123dbc4951449095e12b80d504a10bee0a681a50e9a0bea282c3250a091e9676888e08f4705ec1e5426d84560a3c1364799845a0c9464e47979da2241217bc50f05ed1e4e30085048eb70e6c10f85428e9f0cbc18b855d0cb91cf61ef8a2e8c9b17ec2b585150c991cee1d18f888e5f0384060472b835e0d1a37dc5150a1e2a1a367cf990a5119ee1cc837a8c0b181470189f085570aac6d346058c0a122c4fc4679820a191e04a81748c0b19a450284ab13c1180e1df84268be717c41b483c71efe32b22cfc39f0082013407185008b330ebc27043b58b0a08e470280b506d2073c1da83cc8b2717d417245879db60c9c0e28f430ee9160e094857b8bea3afa2a5ccb71ca23ab22a4c355022210b22a2c0f70d110d5e0ff83568a5f174c2cc452b871a3aba279c57d1c4513963238dce89c3399c77844818ae23bca1e0c3a7078107a602481e888e3177c7bd44338bb63a7220ac5c7082910be2c1842e88071444542440182ce05fa1ffc321120d0ff60c68f0a87f314542888990862715ec771430f8a5613ca17bc5870b4d0bbe756873b0c050b6e76888e884670ad47314231872637da114c1e30b3d075e1ef85aa81f716242d340159c06160400a8e751c0603ec00a84ad0c2608a40eb85f302520da4383842d084e05942ea82e083af21841918f6f03ad08a607d8f6f0452151c2a2856f1b8605a447342298bfa00542ec8f6f10c20c8c07d81d7056a190424488e7045238342c988ce845317d409484cd0f061e0439c87311c8a0fe4764842d08a20d5411841d78912227207dc1d7002a122407d82288463139430e81c11b6108a609480b50312061c0d581a702ce0b6c70180b51da21edc49987b9055615e471d81d307de020a0ebc8610646005424483ff05b6059c6de84ab12e9073605a818681f7005430986550b0212b42d18674802b))) (q (ReplayFast.packedGroup 6 0x11f62188f7882c30e1c02285d10b8611440b0842916763eb4599820b07c628a458043e587ca2d341f2847c8ca30c94328447d87b6120c2af85610ba6135426d85c302f232740be8e1717622bec7558f1709aa136c0ef87f916c50f962af83db08e615842e984d509b60f9423e848302f232740be8e17164a2b847558f1903be2c7c3fcc2cb0e37258c4bd832511311b1e08f840288fb2c7423e83db0907157c2a883ca88fb1bb40ce8b0087cb157c1ed85d102ce11f41f2848308fe3aac46784d5143a15842e984db1c2e3c644ed897503be0c9472b44838ba2157c0b3847d0aa2170c24186531445120e0b381690ac2174c64e8e1713cd0f962e8855f02ce11f41ed838301a201042b085d30aa2136c26c85c307ca1c6c36387f91c2e194c24188050ffa27741d881af0062047c0c1480582d20c9475588ce8907120c0b489e68ff32cfc19e8b9e8fcf135c30f443b815617242e884d70c3e113c50884379be2290a21ac43b086a10dc588443b978a10ec58b46ed809e041437647358c6214e230cc5d10b8610a21ebc3d707b22f0a239c473168a1cd4593861902ce0614239c1af08e516c62d889108fcb20fc426847f10e11f860be83cc8f530134770476b82be0e8c23645b189aa135c53b44fd81fa3852239c55f0aa20f345e08735164e11cc2af85d108ee16c457985610ba615442e1817d168a2e8c70b8653096620f44f78a5f06460c944c08bb711ca0cdc27e47358b622bcc1778ad302ee06545a242ef809a0bba376c4db09b200ec4804275842a09d470e46df841e3fda36ec2771d351866790818d15a516c608885918ba2170c216454b844a18dc402452f80920814341451f8ba6170c1708f1a8a1f05dc07e850e8a33157c2a883c48a27088c2d8853c8a1f013c04f4457819a03645644403807a382a179c5110a1e27c2145c2f303160634560425d8ab2158402680510515054e2d48e1312a102ae26b815313a21fdc3fc84d5139a32744ec825d0ce219bc4e289d30a1e02ac2c881c10a9611fc54389bc8157054c12e866f0ce2271464e89d90fee1fe43188f8d01560cec1a28093177a2d0212ec4d502a632744ec84d713ae100c7de80ab815613544e689490ac2174c2a885c304b902ae3fc894901563e6a201c4d702a627442fd84d5139a144464e89d90bbe1fdc3fc8949177e2e6c19d833d0b222ed45c68b4f0382083406c8cb70a961ce43b486191c3612f44d6832305f5097612e82df1176388c4b043d389ae136c10a81f686ff046402583871d6d0bce580819715850bbe01e84db09b2025407f80308543135c26d821903ed054e177894908ae0a845cf81531f82100c5c885d30b8614ba0a9c94917220f4c0a982f31bfa386a179c94905e62e441e987e31c350bce2e98b9109ae170c16f82e11b9a1cd20a9c9490ba6170c1798b0d02a628a4170415386762dfc0a980cf01aa2b3c7908ab082a725245c8815305e62c3419d8b7f041a269426a89970ade177c4b9837f0dbe3c4c14c437f92922e4419d8b7f041a28a457781490fca1f8426a86ed0d4e144c34382ff176a0dfc30985bd022a01f407a81348a271f844cb85130d0d0bce0a989491722174c26a84d709b6170c02382e902862db40fb81fb04fe372c6e681fd04322b3c5bf82df176a033c3f089971b62144c745415392922e441e984d709b60bcc0a98b6d03ee07ec13f8dcb1b9a01f45678b7f16b23f2474c8b0d032e2c947c78ab10496021c36e415392922e4416184d509b60ba45868519026a01f40a981dd1f6d146616189491722135426b84db09b203f47db8f9b03ba2ed404084fb06f22e9a1e9c04f00a22182150c51f05de15642b0855109ae100c3b586a307a60a8428c825c87a715842e98959122a0c8c1e989268ed715842e983ff1d120f4e1e98e1687ff1f9c50683ff134916464a485908807252426a84d709b63f0433681df0cd614e42018591977e0cec722451f8b8625242e98da089fb174c47e85c3145d115e26b845715260bbc4a789490ba6170c27e8b910a3e1644297c2e10a5e1cd651488608b23135c47f84d51506136c0ef8e571339147e26b85590ac21544150825d04c214666e68f1c89fb135c2e98e890c0a21d443c89490ac215442e18325064623fc4ce82a11471115e17784d7129e25242e985c31f823a24336866b0c0a100c6d0886a85df146426b84db04ce07ec26a851f10ce16440f38b6f06760cf459a8457140628343b585df03821cd4503866f0ce6282c4ff82ef097a13f222bcb6d16ce15842e98e1708ae21cc554824d0f5121ce5b6894916d2174c26a84db0b8621cc0bd82e103be22ac1248b5088af174c2b08e1712922da42a882471f72098443985d30ac2385c4a485c308ae05ec75f487382f63ed2433c51909ae21e443a8e1b0c09218658682e916d9147e26b84db04ce07ec26a8fc10cda19ac201853916f22efc0f3833b11fe3cc454645199292174c26a84d70b86146428f88611f8219b433588ff10d62a3429c82df051e29ac5c6451f8616135c26d826703f6079c28f4861856a135c26a8a831526219c4308e6290d7135426b8a8311fe1ccc4ce48679292135c19189528ed72d444a485610ba613542a885c316da097416f8dce8a33099c4a485d309aa135c2e185190cd619bc757876b03ce2a0c2b786f11b4226723b5c30b09ae) (q (ReplayFast.packedGroup 6 0xd0459d4117969e2d241c88ae3022e2a9406b825f06e605240a58b3b0b3e2d2a1b9c1c7166609d459a8049169e082c01b86831c820dcc8088b1c86e7038c36e8b4084bf2d2408b8aa501ae2b8c5a78391038e2ccc105804d008215642b0855114ba16dc724825f0f3e06043b08b01027e1d6208bcae31692013402085590aa2136c26c80df011e00c407a83730292052c59d8b4b073e167c5a68b3914ba16dc258811686e72d241b980dd16723eec13b8b4086e72d3c0e38b3304162d241c88373009a136426d8041011e00c407a868915c50dce2e885c30096011c5a38b01072a0dec21441c7969e013402085590abe13542a884d709b613640e38b4907220dcc59d821107b22b8c28f803502922ce452e85b70796037406f808f006203d41f28b4b07ae184c344886d05e621721ebc39f16922ce406e8a5d169e0e4402084d707ae117c235875f01062d1c109804b1cba1b3a1f2cb3b169e17242e184510c2e18e41eb43d986e62cec5a781c70b92135426d85c3083e0bbc5a586390c2e0f5c12c818487af15642a88a5d0b6e27c21b9cb4f038e135426d821d03b6157c75541c7809a01042e8839d01ca071c10e8f930106059446f41c7877e2a940e3824714d62ce41268b3e838f2cec10884d70c3e2d1c1c3804b077e2a94031841f15c6147c0a48b39014f03543ac4063877e2a945a685d10b862d2c21482ef163a022405386931c8612bc031400b883e2b8c552804106e61aa434a86c30152029c06a800b1672071c2cf8b3a86e72b8c026825b16021d840c0433f877e0e741b58335154a2ce406a841f0a962b8c59d814901521a4c353811905863e6c7c8433589aa136c123893d1c91045e5a48b4f0722157c26a84d701ba083c1f5871d0d4e1c4c08b811304b604f40a48b0101062cec1bd8217043a39745998a7d0a52071475588f685c3135c4cf8fb282c3157c2e885510b860584214425d89ae01340288ad515ba2b6c56384fb0fc905860be83ca800311cc000816108e6097426b861f07ad097623980410ba2170c1ce80ef077e0cd421484c507ee0b8412e8a8685c317442e18429067e0e7407784c507ee058c26b861f0b9210ec227866108d9097619e866701560d0c12e806b0ac2174c26a855109b6170c3298dab0ffe0b840ee86a31f921eb43c587df0fa615c41928e70867f058c1df877d030d0cd623983bf016e01042878473083e135c30f84c9086a157c2e884770b92112c05b86c7106a121c418416189ae187c1ec8b46800311cc26b800102c2187c5a3416188e605841df87e7156a04cc34986a7016e0cfc588804f0d8e2bd45dc8335172a2e9c0a482c702310cfe09986930d4e065c12d8b2902ee2bd20fac0530b9217442e985cf0b86027c08f842906f63a020b0c4730fce120c0bc819b1651044651988d3064a277a05fc61f1785000623983e50002058205dc17d0905000600080bb067a2eea05dc0bf02661a4c353811101760cfc19e8b8315e22e4c28f809d16b502ee08880bb03ea0cfe19f8335170507d65bd8339172502ee20f8e75017e13541ce81330d1e1a6c34882671c821a4c0658033008a010426d81f509d2387409481dd1caa1a0c05d8143162d07d602280b700d607f434180bb02862c5c07e8402822302fc099868f0d361a4413386930d4e39040658033008a02dc26b84db04d2044451581f5042e084c0fe8b9b16ca02ec04e8bd3083e2bf2088c3bf0ba2135c26d85c3070e083c341837302220aac0a48429030e3f545828d5b16110dce1df804109ae136c2d98373009e027c07e81fb15cd0dce1df804106e6107c08f809f00a22dd40a28b048b6704f43be817706e7135c26d8ae715be07d410b814315d502fe1df8045157a0e1c1a28aab019e083c05f83730a8b05543be4373877e2a840bb8a9f055704fc2a240bf873a0efc0208aa3017e065c55040bf9546023410780cf070e03bc02280b7009e13a40aa809f01ea03f454f868902922ab46ed821d15522a9c13481b3017e1af436686a080030e8400080cb019e0dcc1df836b1555000626a83a10ba215842a884db0b860aac349869f02660dcc1df836b155616cc05f808d154605dc21482611562152c49e8fc900022a9a2d9c26704d2313455442ab8d4e13542e885610aa2136c2e185b305560024043808d06e60efc551817708522a7c130854b022e24f47e442ab8556011405f869d1c8202941b983bf0b5e1a9c26a83a109ae14f474981fd043e2ab45538037013a02ec54f841f15710dce55b855f0ac2174c26a84db0b863aac0bc8c9d02fa24f41b945b389aa0e842af85610ba6136c2e1836b09063aac0bc8c9d02fa09641b9ce1705ca2eac57b87f916bd0aae1338c4d05562dcc1348b8706722eea155c267189a0e841df836b055600cc554826915550dae26a84d706d50aae1558267189a1a9c0228b6716de0cd45b4820d01762dd420f8ae7013a36cc7cd8b508557011413483730b662e0c155833516f50aae35384d50ac2136c10180bb1712107c574809d055624f45a940bb870a02ea1b9c4d50742135c4d7833d1705058626a84d716920e741df8aa50066021c06580a50d261a3c34d80bf04ce05846268b3504d22ce41b5c5b3135d05863538701008a2d3c1c381611696107c571825b16020dac59d814904221a1a1b5ce59169e0e1c1b58e5d06e6) (ReplayFast.packedGroup 6 0xfd454a40bb844a0eca04fc04f09f9002e00084730082174426a84d70b86027c1d084291d9204947cd80bb077e05ec0588171001616f429e8dd7009e013402180510c26168c0b08115022e2f2c5b08bc515b22dd41c1803707aa0f9a08bc7571656062c58940bb813e17442398ec91f36170c214811f024a0e84000855f0aa20f2c0a2836b03d202ec5c48b8b16a6053c25e82a1022e07fc5b3411787420dac5c484d7054204d45b38f9d160e01243af8117170902ee2e885c30852047c092813508e6010404f83a10ba2170c21481251d923e6c2a8855f0796052c05d800106d607a40a284d71f3a05843af811b162e2d8412580a90d2e1b8c0ae8b99053e0a642d181910316099c54a8ad91d362cb20aec4d71ba1052e1b584d509ae07f47238207040214f45aa8a2d16a1046e7cf811b04962d8c5818b5d097a045a08dcf9f0eb202a41c28e41178e1ad425e81a48177000404f85510abe0f2c2e88ec915722aec25e80ba822f0e1408b40bb88e60e841b58aab1f362a9c10381450002053c23983a106d607a426b861f156a012c1c28a4c813f17442e18429024a047c09a84730176174476484d5077e158426d809f02362d0c0ef411b8002033426b8473073a3e743af81c702c23e7c1df814502362af455c8abb15422ad455384bd0872082c6fb411b88e60efc0a28001019a135c26d81330d261a1c0fe81f71ca9027e26b847301760e747ce875f0ba2170c214811f024a3b241df800109aa136c04f82ef02361a8c0ef409f800211cc1df839d0ba2170c21484d71f3a1d7c0e3814b008213540ae811b1ce6027a0aec00101a600cc26b8473073a3e743af8f9f09b20efc02084db009a03940188083010a07f40ae414b953a2a84177814a83d303640698aaa82bb05840ae41c79cea2f141c98bc882c3053c0a08b1682bb1a0c72080a51542052e0c58aa2823705147cf8add15b22b6c5628a9d15822b541c9814f097a082c0698117887237da05dc00108e62f4474e817102ba045c08a81c701762b645628161029502ee00084730082154426d84d90176053c57c8141162e03f402783b1006102ee0e3800108e605c40ae8117022a02ec74e811b03d2082c107834116a507a6239817102ba07a4022800117a229320f4c03701aa05140bd8b1e838f000408b80bb15ba046c59881911d85052e0a78037029505de025804916e1045e2af85511e420f2a05dc47302e2057405d811682e301ac005415d8abe135426d8eab03b5045e000811502ba3a745e88473022e2b745658ac5042200dc52681618086002a0aec14f029a2e6208bc6190002157c2a8811b0f46045a0a5c20b1499051601b8033154d046e0c68000822f06445148afe822b036c7e340d5806a00dc57240bb88e60134005c0410ba215442e184290762047c70a400188e6135c00580010c3e02ec06a833d035e01040268a870b9215642e8865d088a1ac421d40d58c3202ee070841f0113022406140a796360e1c5884089811e02540c3406389ae3ecc17082f30a362662000c0630016000423980890ba2170c05384c70851029e0448add014e2b6c55f856109aa154426d85c3068a0d0c6d98acf0ca62b246d38acb03be0b1c56282491152227423f889e814f01042a884d709b613642e18e3302e205cc567865300a2014c5638ad509f60d0c6d987d510e1022602085510b8602ec0bb8e3302fa0e7426486530d8e07d412e40638002002c031833d15a1018e23983a1014e002c2ac855f0ac2154402680e1011203540b183cb0766023c10c80630181035600581610113002c0708473074213247954063867a0a0a005c00108e617442e18ac300160e8403180a701aa022419f842881ab18cc3e440a789aa135c289408988e60004561806300160e842e885c30112371c2de408996762ce41068b4901ba2b8c0a4803509b20e8402680410abe154426d8219043e2cd45998f91009202245a583cb011e00c407a81150d521aac3b887191bc60ba41bd8b008113114430c406389b2002c02680410abe154426d841f1696018c5a483cb071e037c047803101fa046c0908b0107663e6c0a281fd044a08641118b3316762cd459c803705d206cc06e81e880c71354005841f16960e8426b83bf0b5e187c6e8836b154a14f45a38b3b16720cd40fe804b070a0544053400b809a045c1ce80e5001602246f5841f1696135c30f800b04ea39740e38b33169e172426a85c3167618e430b806314fe0714094899a8113045c00585b5073a03942e885c30852130c1fb400b877e071c59985d10b863924044800b085102261df8aa5167203540e38e49169e135c30f839d01ca2ccc1058041083e0bbc0318b1d167602240ae80a51bb61a4c59a8e5d0d9606cc0f5826718b5045e5a781c71666082c01b804d00822d241c88117083e2d2c0a58b3914ba037412f83e3160203f470a85510761097e06e841f16961c745a684bb07d5052e08b841f16962d245a7804d0082172426b84db09b2170c13a8b350296035c552808f006203f45808341167618e430b82e9139e187c72e414b838e2ccc13a8b350366038c08b841f16960bbc5a78b490722082c01b804d0082136c26c814b154a023c01880fd160205140f482e916820cdc59d414b966a012458e8b4f16920e44599820b006e02240a58f230d05052e20f8b4b02a2))))) (q (q (q (ReplayFast.packedGroup 6 0x135412c8ac509be00ec064804f02b214040418acb042a2b1c27d805b0e1614aa02dc1b300ba016c36686c50e0a07b47e982f50a4d017e26b84d9072d002e13b80c080130e941b5400583d23c8422b4001801211cc000805f000a2aec0b88b2f0082002c58c804f0ec2065456d400b83260002002c473077e0014000800909722f32004c00509660002002c00100be051c01a800908e600141df81e9001607d404c86b50d6e021455586df156902660008473000a0efc00481e90131002e0008473000a0efc00481e900be051c00580a72002000400481e900be051c352808502322ab416182c91f362a9a053c00108e600141df800903d2017c0a380a680170004239800b000a0efc00481e900be051c2a580a7957a4004042ce410d4a293c05240058012157c2a883cb010a029c00280b7179e2e34054820d173502de0028009017e02dc108820f16f502fe23984d707220e1c05f40b7810a017c2f28000800b154405380850abe0f2c05b80e5000a02a606a804b070602a2072c00909ae136c0fe81f71f5102a6000805f028e046c1558b310dda2c6a002c0b701520e0c025800b02ca154400480a7010a11cc2af83cb0002017c0a3839f008202c46ed814502360aac0028b210dda2c1a054c0b70152002c0b285590aa2002405385b7010a11cc2af83cb0002017c0a3839f0082135c06a80b11bb616c47d3800508b61d7c5c240d588e6002c1cf800117920dec1414005806a0e442d283eb0e3a1a9c00240b78152002c0b285590aa2002405385b708e6157c1e5839f0082135c5c38bcf041e02c46ed8b73009202dc1c38bc30ebe116c2d840b7800202142a8855f0796017c0a3811b05562cac3768b12815318d400540a7801611cc05386370f91029e042800100be051c01a847300160e7c26a84d70c62106c29f81fd0432187c0bb80a70d4e1a1c0548383172e02745af40a980be2d7404e8b94814f1adc04280010133017c0a381a4810b002400080db01b22e1a031c0d90349017e23984d70c3e11cc005841f0002002457480d915ea018c57b838315f612fc04283eb0e421aec38f86e30aa2157c1e581a500be050414e8adf04ce1bb4570818d1f762afa042c00908e6002c20f8ae909aa135c2d185a50e6a2bf2031c001001211cc005841f15d2036426a84db077e2a7c0318afd0a962bac0a68085034a1ad472080a9048e092c49e8ae4810b11cc0058117073e12b4795406388e6002c20f83bf153e00cc000804b00122ba406c85590ac2135c1078387010a2bac72c806315ce03941f984fb050a2afc09982690d2624ec0d08686810b0024239800b083e2ba410783bf153e00cc00080d9029a3fdc349813320222afc1328ae080c70e1c00484730016107c574820f077e2a7c000804b01b2067c020816500c62afc0268643043a2b941258759030205043b08ade80c711cc005841f073e05940208ddb15ce13ec54f800915d215642b084d7016e04cc13482850d261ef436580830d7a08740d98ae4801311cc005841f073e01042af855101aa0f2c078836b00122bf40fa8af500c608441028aeb20062b9a031c001001211cc005841f00c62bac0a680d5153e034c019839f0aa2157c1e5836b15fa052c02582a280c7000406a84730016107c0048a9f01a600cc1cf85510abe0f2c1b58afd01e201042cf8501157e013c021805302662b7c57a869302820ee2004c14b08e6002c1cf8551083e157c06a83cb06d600042e984d70b86002406980cd157a2a7430f82750b3e2ad4554851f05c62ab427d8aa7059226241f8846500c5002600480990001002623980d509ae0a6412f80090c3e2ad2004c29904be0974000814708e6002c1cf85510abe03541e5836b008205c40528085000600243448193014e013c1bd8e15020a2ca2053c4d70c3e029a14cc47300160e7c2a8855f01aa0f2c1b58001157a05c40998b3104ca2b72141c1931635097e0258001028e00d42a884730016157c06a83cb01e20e7c020838704ba0aac34186890d4a002408c80a505862a8478d804f154e140404e8aac84bb1544239800b0abe03541e580f1073e0104108820b040a0974556900315510976239800b073e15442af80d507960dac00081331dda091c5358e5504ea2b1204cc147029602620fac7e708e50456078811482e3034c7f98eff2021052e256855108e6002c2af80d5079603c41cf81158b6a0fda06ac0e909b6135412c8473077e002c1cf841f000201042e985c305ca03540b8859f0a020454027805303ea09740a58b1115822c0c58683d505961f3a0a5c001028e052c12d425d84ba00020fac05300a2010c0278001022a38d40fa825d95ae064458941f5800212fc1c18b6316322ddc0ff82aa82e300040b884b903e908961c1877083eb00042398171077e12cc5e641c7870e1dc20b8c473000203a41df817101b6045404780c104ee2eea0b8c47300160354000814709b6135412c841f1f92058608c814b8d4a400206ac4730016107c26d84d504b2035407483bf073e00040208afb15ee12fc06d814b009e05641bd850101062bd457581fd00960e0c4fc414b800211cc005841f077e2bdc06d8afb097e136c26a825915ca2b7c0a58fc915d60f4c1048ae702bb0ba417d414b800211cc005841f0b3e064455f414589aa136c7d482591ca9046e07c8688822f) (ReplayFast.packedGroup 6 0x1ce2fa82de80e317d415d82e4808304ac13081b703b900f601d804f1c7900ee01d85f5007a010412e8f1080df02f4621403b807601bc03a829903d900fe2b586f0807701c401d86670fc500ee333803b007e15e403887a700e201cc4448327051621a40e2807300e2222401f8e670b32214c69b847f108d01ce32f8072815708bc1354073816e01c4434866b110a176c336887d0a3615a405587c50b1a01cc03a8543007a03543f180e50f4e37e414683410b521d5438684e30013002414240e5815601bc01f8073048e0a3c0e282ad1a55035605b807110d219ac44285db0cda21f428d856901561f142c6803d007e09d416e87a705e21fdc14785fd0ed901c60a5842f029603cc0c080e500e203540a580f3051e19ac4f840d58296035407981770cd61f620bbc0f3029605dc0c0c66b0f4105de038814b01e6060403780ab00e60ab401e803f038a05da0c0c0b70cd6217a079c14b0c2603ca06ac07101ca165406a803d007e09d417782dd05e209dc2fc81e90fe206043c685db0ad2146c147876c83d301c407280d5002a202c3c78f2f03d109de01f803d05ba0bbc13a8e5b01ca165401d87a10fe620341158dc3068610020a5c0710caa052c14f417798c6349c1638d25066e34a20a5c0d50ce20a0a038c66f0cda03540a582cd0fba09dc03881c50516218a038c0d50cda052c1668071007e01cc18481771a59052e06a866d029609dc01e803f049209343378881053a1f742fa8dc10fea0054407429d81aa0b0c151414b8cda035401e803f02961f742fa82dd1b821fd4182880f002a22020a5c0d5029606bc141414b81aa09dc0a58321101e00f401d817f02e6128c422414b81ca09dc11585a301aa0b8c336814b053a218c17d886f01aa22042fc87dd0b2a1fd40bb82b10dd5052e06a866d05c61f7407282770456165431e8571038a052c1d4803b007e010469385b50b5a0f22171c66d059b039413b822b0b2a035417787f50a76203a13ac03d007e37e41a082dc81cb02ac06a85810f810026162800881ab0a6406a85a304e9035606a80e504ef09dc3c88599059909de01d803f04c61382072c0e501aa00fc3eb879d01ce161442d856f01561efc3788e531015039606a80e504ed0b3624f879481cb00f401d803f0af20b74072878c84ef035401e803f0fe20b74072c30505c50356055803f01aa03943df80e710b6177c73682ef1015039614585f501560bbc07287bb0f621ebc2ef82e081cb15cc2ca822b04ee03940fac3250b7103963fd849f100103562b980ab01aa180407287bf0fae16542f08f3a81cb19bc055803f00820cd4072833f1b6a0ac417a83270eea1dbc37287311b460b347b98e21038a143421187ba81cb399c0fa40d586261fc419f8e670caa07d41b584a501aa3a14072436b8bf236d43b78da301563c243d9433f866a02ac3d58e6d0f961f3424f8f5b0fa10cd62ec85e10fb10c4e33787f085f715d417d430f8bea370217dc03f00820c3a177c5f51cbd0b8e2fa803d007600fc17180151b821e3c2bc880a85c700ec01f89f10af21e82170c6010a090aae2c485a8853b010443184ef10f5045e02382aa81570a74734829d008200f4215811701550a8e038803b007e01cc184817717c90a1e1438dfb05010a7614c829c85430bd415882cc853b02ac32a80f30cea166c14e41f580de00ec02080751046127c0fa8840853b0a7451285c309ca0392141c851092620a213ac07500de07b601d804103d902ae13a8283015603cc14fc675053300f401d8041084e130c1e340f380e200f401d804100ea17b4213842d078e1014079428598ea0b2c6b840ab84ea166c14f85f50bda1f8c444829901560a14733884708fe214a14fc283053b01c401e804100ea109c2168e671ec50a6613a8283110a0a2c43485db1ca21fdc15882f50b0d0a2e01f80410be215d427b4285944a1392141c03d0082179c2998275108e09d47348853008200f42158485106d09de01e80410a6509d6020806f007601d4334866703d909ce0cc8c0884bf337c1658cf884bb175421642598b82172c21641f799a63c0464b41f5875e3f441e341ed87ee0f1a0f4c807016e203a0c0c7ef016e1fd20bbc7f50fba0bd4440414b899a1d2c3688e78822f045c408848f1031045e24984a510650396072883b09262052072c489093e206206ac83700820354408882f092615dc41940d58946127441b40b78bd60c4a054c2b306462862053c4a30956205a02fcf350d9100261648c7a800b00041aa855f0aa20f1400280a7017e05f406a817b016e136c26a825900020d540be80091c9a174c0bd85611c2e2cfc2a885c30ca6135c13a80a900be397408e8605131e0c8c54040d5814e02fc002817d1672033c561811f015102fe00083550b2102de1458b1c815300ec26d84d90f51029e0008355010b157c2a883cc800b02140698005019a2a747d88ab304ee316a042c085013300041aa8518810b136c00280cd09ae3c84042827315a102160668f21010a017c56a8001000a002456e84db09aa096456284df158e13ec1a08ad915ba172426a84d70b8618e4565861714fd02160668f2100be2b54000800500122b7426d84d504b22b1426f803b0192135c1d1808515820f4c56384fb10b2140456582e9138d02161d18001019a3c8402f8ad5069600140048add09b6)) (q (ReplayFast.packedGroup 6 0xe8c0b282130baa1dcc05a85931e320874010808282c301540b283a3098618d47b1821280ab04a43018188800705840c585a50006015419e8d7282c304a40c585a5000601546398035041e0b0c67e8e83028e046435481611aee12bc77441618096071a02ac05501de168c0b088cd05fe3b2213fc147023237cc031416182c209fc27482ff8baa3ba213fc129031616940018c73095a0b0c67e8e830145058626480548147051c0b040559dd21754109400383160b0c10784fb02920464355854d05fe184c37e84c51dd2175425985a5051a04a42fa85a31d920f6413f80030192033c14b83f702520b0c05184e500aa0cac174833d1a950cae19e8cc28147060c6818c2906563a6c32584ee8007062c25984fb1dd2175409485f5085a0b0c107814902321aac2a682ff0a421aa434a86a5006a16941b687710a5e012c00184fd04260efc272805517b6328412680a289fb3ba427e84e500aa328a27ec4af1a3109fe161820f098a052409482dd0b4a0a340d78f5f1b761cac2618e2719320db417480cf19d630a413f862689f704a40c585a51dd2175425984fb0bea10b427f84fd03120cf463e8129031206ac2fa8ee90baa0f642d183f689ff04a477485d50bea10b40c18187077e0cf463e44fd82f20efc62f44fb9dd2175409481af18be130c76444b3829a03640c5820f058612cc27d836d8232045c355852106d913ee2d28ee90baa067c109819f025206240c88f21180512ce77485d5050a053406c819f0316083c16184fb006a046435486ab0d4a153435a82ff034a14843b8804b09fe12cc2578cc889f73ba42ea8129033e062c2d284fb0426314227dcee90baa04a414284fc842704a42fa8189077e10b20c5c21302520b0c77482850baa13ec67f8c7501b2051c08c86a50d6a069427f8cb10316064466c8c3904ca35ec25f8d7c89ff04a427ec5f509f913ee774821309f613fc0a1820d0baa04a42fa82c3031210b425783bf0a0200d4262825b05d21aa46768d4f036e3542280cc611902320c25f820d18ce31841748d1089ff084c6dd82131d820b0c106821309fe052408c86a9006a3ba42ea81290bea3b2421684af1faa326c66581b7077e3332257c053095d13fe77485d5050a04a42fa8c5309fb37fc21444fb84263ba42e6812905ba01443108dcd0a0e12be0948189095e060a277c347066219d2257c5d5025217d4048842d069a0dea109c4af00ab014409481ab034e3ba416e8dcd0b9a175431082130a0e020c02a83951db113a62638ec8895f12bc19e8d74895f12bc1468201058613a426282e9067a3532274c129067a31fa272c15509c30a1409a44c582923d2c08c44b1806a35d46a6814900923eba257c1a7050a04d419e8cc48927318408b8c9a891f122c3db44898092011460f42018912123c10782011a85123e2448d3d040a355a244c203042208346a040f38c1203ca241c2111d4d120628d873288f7322c6698191183507de0fb818d0316304a239c18f04e711cc0cd827288e7305c0ce8c8488e3050409f8c5688af0d84018439b8a720e6c30f8d0e83eb08b40fa42e19b6a178403a845710aa0b843f540758eee1ce403a848088af36d43bb87390902199c33289110a36213c03a42a38756162c151444d837a175a222c3a51e5510ee03e8f3e886f30646678191190d0b0601382c0886b0acc15a896081570a3c05540e381c6020a219c1bd048a0b0601282c0885f014410c8082885706e40ef4403845a3d1a186c30d08051056108814d0b760bfa207c07b01020ab2201cd3504962fda200c909111a0c8448b429f942210dc14f8a60863b26b4158897283ff178419187928393100c0e488f10ce223e43cd88b7080223ec00a88c5063a239c24f88d28393100424488fa836706cc0ff81c91e6a096a200c4010cd223c2201ce0311cd100624a88d287970d941e543f3841e37da1f8c5d7084a0d5400043eb85ea17f430e43e787160d6a1f2c5d50bd10f8e44e832512cd0f667b4842883e701cc15c81f283030c8c0c043d7851e3592131c0b504c63aaa1e9c3d31a3612ec68c43d3897a13046cd409f8ada027a1e5c0b10105027e01980371e9100ee01d809e80ab00ec02a43c9807617ca1dac03b07690d8e01d836286eb00ec1ba43b9807632fa1d9c03b19590e5e01d84e886f700ec27f431d80760c72049c03b01250dce01d853486d700ec20a42a780760a9a1a7c03b1c7d0cfe01d8e18866b00ec226431380763852188c03b1bb500c601d8030810700ec041430d849a09245f442fb8ba23d8400042ef8c8a3c52172c03b07461dea171c0e314090b7e2b88cb8836f012c0db42cd856e103a151c63b0e990a7e25688e0853b15cc32842998ab60d3a005c0e300150a2e2fa847a850b17d429b42838bea11c213bc5f5086509d62ad893e84d7177458742618bb63cca12bc5dd1bc108962ed8db883db17e460841e980721c220eec03b074e088c71f41b781b608920c0c67f0de60acc7ae8547061902be01d83690816113470c80af079905de2c08674814f380c053414b829e053430e40a7814e215c42484871059046e0828f751d3503ce1a5838106b5039601980d70d09035632482b71ded02de1c483911b2901d6190822d056607142f185710eee1dd43b787390da61b946e28daf04a2095c65d82d306220e3410681490235) (q (ReplayFast.packedGroup 6 0xe601c80db0795015e05a841d073e105c332800300ae059412f843f0cd211b202bc669083e015c07b8e0307860eec1df80b1016a0da41aa8001083a0e7c20b86650006168c09e846d00fa150c12f86251e420bfc1a382ad1c5a3c7c07a81130d4a1ad406681a5032a0582066c0db019a068c09f8c4484fb189413dc5a11d19097e1aa80010c8a196c32c832f0662159c21985d6827b0d5400086450279015e33480b506aa000420e84170c8a000c02b813d85de10fc32d8567062a0cc4219405786c20f0c1dd80ad077e02c405a836906aa000420e839f082e107c33280030b4611b403e8069027a05942a181e10cbe015c312875f1e420d1c61182ad1c5a2fec12f8e6f0e3506f612f82dc80af0cec1978def06aa0004322865b0cb2159c2eb81bd048a09ec018827d00ae122407a83c105f60fa4344400f858e003c2f2444f831e321a21fc60f0c4a10fa07bc14701ed10fe30f844e83ef06540fb44379932067461444098c8a0cbc32c8fa487cb3d142eb4207841e081c10683d91a610f4e1ec83d287c310ac0ef84db0bad0f660fe8f8504010f4e10482111a550f2e1c48a4c8783315c2d28c60871b00dc26f838d1f2d015e7e683bf1a32326462f8cfd1a423394675838704b6045c16482e900ae1aaa1bfc049008a302a1b5c051042a020a17dc3db1a2a0e441c18fcd1a39097e12f82c70592338216ec74718b20b1462a42d588623f3213fc4ef1f7507de0c98c0c83e3045c0f88045181107c601a8fae827f10244884133805605d2071c149028e04fc64940e1809a038a051c6a90d2a04ca00bc1f708f5000e094800301463b2405a85d5002e0622051c5a301c20e8c05181af038f06ac1fb40e18006028c065c3451c75028e0948c47000502260e9830105b9000e051800301c204a404440038146168c0d78003038e01560d581af1199000e051827f068a000c76485d5002f0d0c77440038252061c7ea8003035606bc0d381290bea0d0c19e85831dd20a142ea83d90106005c05381750cca3cb4298400380aa000c09482c303fa0c0416a80cb06d6032c17d8c31186a07c460640cb8196035c618436b85f62ff20cbc19719550bee019804502661a4c35382fb189231b46388c690286120a182c21b04420b7217dc25b0232052465242d597b22f545f98bf117ba03440f8427f8146015413f83430781028e0948189014609fe035827f06fd028e09480a3031107c61c8811682c312e40abc193182903de0a681411895037e23984368147015409485f507820c0c051804d01be0f4c04187731e320f6401584071f763b5478f40a382ae07c4094818301220f2c02a83c1060a04a40ab800305860cdc1a0816107ca191417d80a305f60b541b58c21192233d467b804508e203dc1f0868919ba08142498ce68147028c48842fb8c5e0fa461840a3887e148c29082fb0146045c648443f99ee028c63844098a2a29d21f2c5a3060a17bc33a436b86d630c425f8c32879704a4187cfd503050b566378c6d097e315a0f8c0550252060c1e0815700060b0c2568f5f08c6119c77e830f05aa07c404180c901d2037c19b82fb01461d12187c1290bea164c038830f0baa0f2c21643d3809a09fa1e5cf1f077611da1e0c12905ba3ba415c877303b50bfe17f8bfe82af3b242ea815706ff0c04774415780aa055a1b6cc21033a32421b5c19119510bee62b82ff17f9055e76485d50252109c0c48157079607c601087731e31055e76485d506063ba202ac12900aa055c05a8189030e07c431b83a708d6160c16e8ee9050a087c2ea81ab002e381c0ba41f182520f94764415782ae01520d6c1a9035a020a0abc1290bea0c142f482dd0baa0ae421684ed127901560ab81290b460c0c17d83a703e2101423681af00aa06220f8c2fb03e204a42fa8f5882af168c0ab41538ad617640a94157825217d477482dd0baa055a195c2e91fb5055e1a4842c8007000c0ab8633065604a42d1836d03e205941b5870686db168c00181570c660bea1b5c4c703110cae0ab85a30006015631982fb074e07c41e0816501ce01540e885cb080a11b426184c71b76024419a8ea10ab638aa17dc1291d92109c2ea83490b2509fe15d85d5015a0daa109c541063e020a0abc0030252168c77482dd0baa015609485f51d9210b4318834880070db46dd800300aa055c13f85a5042509fe19b8d1282af055c001863502ca0154161827f0b4a0cac1e9837f0812064c2fa812905f62c5466384af073211b421f8e9687a704a41e944938bea0bec0b28051036a0cd41ec82d908da18446e643d3866e31f2195ce95000509fe001805505860cac1e9833704fe12fc6c94409895a09fa1e9c3371b1d0cae0018129066e31fa0abc1571d81084e19b8d0c82af36ec09480911d921024205832b042616947648405025201540018157084e3f341618337099231f41e98d0d06ff00d410780d9028e0dfa1e9c3d31b31084e02a84931d92101409484271f9a000c161815704260cdc2598d91098212f46cf44c9866e31f413f8c991a3237b468f80f7087310e472744b3866e09fc63f432b80a20caa249c0d901ba34821b6c34300050cae1bd8031036a164a17fc191189d084e6ee8d231a3a0e14249418b8322331202ac5a300aa03bc0c588cd038f04a40778f41084d062e0d78055800604a40c480eb00aa) (ReplayFast.packedGroup 6 0x2061d183c68073020401c8c69058a318a051c2031a91027610f8ea8812f039c7158ec5053101f60f78cf080df0cfc22b825e80af0dec6f2403981020b2c1638d24805f064c227402782c2081c692820b1aad006e11180e0801f15547674009845a2fb2003c0070686001c004817d083e131c2d181ab03450026013845f000e131c0b185a3067a00243838df48013168c00384c7004e11740b180f708be06ac19e83f71e5a197c1a2860f080a19142288003012e1894004800f030e3c840cb801b1d8a080403e82811b0200bc00184010e0e0a3c09f81bd04fd006e2d181ab07ee197c00180df0e0e363c0f881650582229c4bc8993130a006c1be896e803708b419282a2801f168c1fb816308a2000c0bc803901be359c18688a91146227c44e800f114d002604b8007098e009c0d5833d00060024037801b005f0c643b9842a8037001c0b184c7004e117c22e8345012e000c0048ec5067a197c0d5806f030e3c841408201038218942d183f71e5a02fc307864508a21c1c0ef842b04b60974017801b06f202dc02b8d6901ba12c463f405784ba015c2fe82f51ad630e46bc822507aa044202bc2fb05c20f7c02b8919149222ba037c0030b4611741fb860f08be10140b1864502f200e638383c7083a0f82004c027000e058c26380f708be117419e8625012e1014228809d00120c6421f80388013009c0038163098e03dc22f845d067a114404b8625013a061c790865f068a04640c38f2100061c1c12d825d001201bc1ef871b1b0902762d181ab067a0fdc32f8345000605e471c80a3057a0df40fd822701060ba438383c704b609741aa85fd013a09840e487d3064e2192051cf2d0052183c16e409d9a7230f45fc8c7b1ae2028c04e4097800e131c0138345039a168c22e81ab07ee02fc0018179025638a41e3860f0c8a107400d815b1e89009e33280268103349c6a982c918d5009e00384c7051214c40408ea5068a0cf406580c50b42030c01380971f29031600384c7051203140654009821e002469d410f83e216946ac8323064e09f446440cb800e131c19e83450a620e7c35980cb01ee043c0be83c6821f14c4752839f0732020403686b30b4604cc13d800303c200e40fc82ff078e06fc0bc80ad066a043c19f825e8197199400386b30195065e66b819718610bee4e183df13650b864df89a7116a0b844e142e98fda0f7c3f442c18b460fe428d898e84fb07c428a83230c0903de00384c7067a3c14221865d0ab6153c22e81630b460b0420e80f6827f09f40b28c811af637646c5406f827e25dc037890c837b09f40de80570a3632046ec8d7a858319742ac86451f0509fe4818323119109f66368d5f1aaa0b1c262425f80620cd41a9425d827e146c28a873c84b724441ef8a3f11ae24ac4bc8a491461001e0038a29061e001a06fc25b01be31e41648d3484b7037c16382c518c909161918327117908662b58f7701c507c637d8dc9150105960b2828f0392146c4534165921e146c48940f7879a342c1e240e38bc2254206fcd2f18e60b2c6b640078006199407b800702ca038a003c669000e037a0dec13f12ba269c4e183231b15055e1d386ee826717c43128259085a1974202854f0e0636fa003c0f7000e000c09984210832047c32c864502ae0f8419786a307c9055e32c864509aa175c1978f4481bf168c0ab40b781be02dc6ce83811b2d06ee0c88c408267001c0c440f7800e199409980f70cd2168c0018f51034723341e341338cd204ca0b0c20707a504ce2d1813302af055c39d8346805300a46f34157800e062420f83c682333ae413e860f023104ce09980070cca000c2d18189083e06140ab83a70a8601e422283c682af1064210815709ae38246ea81bb0811055e20f8645065e196420c842105f60f1c1d182dd0ed504ce33480070b46199409980f70c4a17c421184f70e06153c75e41338cd217c40038665000604cc21184f7074e1554197815708da057c0c441578be2135420282ef0582062408f818506be05d2099c00701ef107c0c440e3843a0c2205bc383016d037e28e85210a2e29fa03ecd7319860ba46a54057936e272c4e389c9001f11fc32640078cd2015c2d1800702f60964007833704b636dc32e400f80ae001c0bd82590cd2168c00783470cba03a42a7855b119a0f1201cc5c704b9003e02b800702f6096475c80910c8a196c197807d085a170c00782fd016a380c0998244801f168c334865f0cca0cec13f8039000e05ec02b8003065e01f421685f1016a024470181750056077c2d186690cbe199419d827f07d2303c07180f703ee169410680df074e150c10c825f0972003a071cc0f07d205ec0018bfb18460db40de80e30e3608341ee81f0807310dc0ca8156801f003c01c81951801037e0ca8c0502c2003a03ec40b080e3c7a003c007066e0c52003c6690cbe015c33286450006168c0c184210832047c1b0834704fe196c32c832f05f6001c3b580ad10fe0c4c018844d05f9001e003807d04e5001e1f48273181e11cc06f81a3029a08341c480070d6e12e40d2436186760c56790801685ff155c3dc42fb89b2399216ec3791fd1096e1d18d0a837b05ec0de4119810211b203ec18f00f9003e0d286b50d4a096c007811884bf011c1bf41a3983a0644646413d832a301a066c0db0722293203ec193191d)))) (q (q (ReplayFast.packedGroup 6 0x740d44081803a0202140c01d06bd097e00e82c684b7007414c423b803a096a109c01d0475079e00e8cd480af007402b41dd803a097a037c01d00dd02ee00e80ba815f00740574175803a0b920b1c01d03b9009e00e8026827b00741da40a9803a0d8a053c01d0771024e00e83b2810700741bd406d803a024a035c01d054d01a600e834e80cf007419f4031803a00c2029c01d0105014600e82cc809f15b40b1404d8326309a011c56905ed008600183691c6e0b4a00fc3230669007601086690042013402780231036014409e801d0ffa05cc2458816803b013c026813d1036007c00e830b02ea1034248881280a30c7c40e806900ce0144026806b00da0cf41a286650cce0a04413821310421fa40f387b4804700840118495107a1034253883480470084029804f090e126441a860f1fd10086053858100460084054837f093e20e2054c58100461264010402380460c2422d80a6804716040108e03109212944184021803e00740108023105a20ac1c0881b0706205c0548673103d02a674288130bfe16240018dbd0f9e05cc05487fc870720b424d837f10250e0625680a686ff116c18441e78a2a01440f38d4c86fb00044a341d78b16075a1bcc5f91ee23e1a1b9c5f506f607d21b6cd61096e33c21b0ca29030d0d4644a832512bd0ce63348338866b0cd470189850673122c48843359c0626144bc8669093e268a187c199196506ee68681bb19850a0e46e864e84fb0d4422541138b8209f2079c0f3022505461c781510d0906e651483bf030d06b61d2842e810308e432480b51c52381410d836103720af40d482a9065e0ce40c481251452020c0408283061e0cd20d4c2391c0a38a410d80b506da06a40d683b306cb0d941e3436d84723814714821b016a311c09283b3078e0d941534361847202d41da8b4282c708ac147816286bf0a9c11d412f825e0aaa1acc1051e3d0d56191832511150d4e00188a683e708540f942f385e60f8c193832311810bce4fb88ed0642261a128c57305e61b541284309809e39da14ec3691d4500262c784cf075619042b9822d00120c242df876f08ea0a7213bc5f904ee3e1a189c6011e1d0c3630585e7080a07d20f9c62703e50bce2b9864e85df0bbc179894b0a362532177c945061a250a10bc2171a2d0b661748a5283430f3c0d084a3079d0aae2fe8efa85470bc40f6429f936228d40f3892a834312ac0d0400180020a8a145c00105dd09c600082708137000404d422780020a2a084c0010211089600082d88417000474b4101800204020fac0010bad07a62b580fa83c308bc6e94145828a27c20edc61b07e618720d0c4a9141d051653789b9002a27ca05fc2ab031e064c6444099936625ec17a8a3e810b12ac50a4043808607846694043831e065460d403b8b8e0892013c57d079100162b981f48003001400083550abe15443f080be800b009c000835509aa135c26d809900d60144029835f000a39745a788591c1a082c0ed40058132013c002802706be014c028804300d600ec000835509aa154426b84db03d20d84042820b028a0d640d0822683d3009c04c835f009e013458d819115b906fe0df867c813300041aa89910626047c05f403b853e130c04c40278abe00041aa8551079a009c0be80be804f0a7c3388027013203c42da88cc804f174c1b680271bca01cc000835509aa136c1058991023a076c0358312804f135426d837300020d5405f829f06da170c3188027132200ec1a980050002135c26c845f03d219ec5e48f9f044d0dce10581de86db18d414f43619222212c288884c86bf01b403585bc86a70d4c59d814316010d4e0a0814d1611062e621818b1a250d2e475828f1269028e10880a2866b10141f884251eaa111a18ec405085908c625e8230862b35146ac826918750c3e2e085c50891089621581b904490c3628a851b128101062c28040861308b43208e308157282448189f112aa27540558a8e85fb17741f542fb8ee60722087c569021d0ba6174849f0936284a174ca1f094a2912170c5d91346178454c42558ada0a3c1158254815f161405742d38afa0b4a16ec6f70b3a058a169c3690be232f2165c0d11ac50b1e1b483728583126451342ab99a2066464a407780fe01da151c62d0c46175a14fc5d30b8617442e785c907e10a6619a8ec7006109de28d8276818b15fc062428985320a2419388c2853326344b48325113d0a2647a832113f901de03b83f68507380c14f427d8b96109211dc585001e369c1e6823b046e115a13dc39d079909ce463832712d909861df825d82f6109a0f7c57303dd08ce1198d8d1a0e13046c4425b87ea0fbc0414233846612f425f8d868467341425d8d02844f00041c681e916b908962be8cbc841700041aa80b50109081e6d7854905a508062b9822d0d0102061cf808083f3122c0fbc495143d07c64f98933046626e20f7c56f039107860cd8c26839b0d2c1c08370837f1c3c1b841a38b4610f209ec1a304e6064c09e41bd8a06308a0d1c16708e5065e21a831c82f315b41eb41638b1a387a0b0c5fb050502a62f080a882b7286c24b848e827f30bc679413399de052462b41198aa6158a013c3d9004d04461c88526821f1d4c27140f780a600c419a834d0859037e2f88f588197383c70882aa818b073c27b40b783ee0db2017c02f1bbd) (q (ReplayFast.packedGroup 6 0x192077c0ef01e62fbc1248be681e7093c1268d2881df34cc6ac824b17e903b60238143065503960808f4503e9019607384f300c903860e2870d0dca081a068c0d119f50376092809281b71cc43728f731aba017a05bc02f018e02da06cc0b5030a061c1a2811f00c1023e047836081a70e9c1d284ca81a330dc0c88cae819f0c0c180805281871594121824103b9030651489c0817b256405e8a40817701e410b40a382060b62047c54514520622046c08d143e1214509408d891a121c522408780b20612038ccc1187e0644684406d97ae2f840c88be280d71dcc1b4857d1c560f341d28d0a80cb3b14032403b880a17c41b480e700760a2a034c3af04be11ac31540658a16409c28440638afa0b92030c0b50425017e2ee82a080bb0eb47b3405b88d211ac029405780b6192c02b8327064622b202dc8b913560c844af405786a2256a024c5450091012e48a8959064e224a024c319057e3aea01ec30f19b500d61b48e2b0afa3dfc049402d826a04e420881070515006e05a812b04c623441ce806a803302d4140400b80ce3ac2000c001167a0cf45ce40018002064c585400180ca002c2a28b2301f200045d08061099e3c1421880190e2207345d28441175a3174183401980022e8434680fc80172cf40058bad1faa063c591400b801628a45768001174201841c582790d1a1bfc39186ad08aa3fcc218805c8017002c25b8bac801728a45768001174201842668dff1d9a110407a80f31749000600d8ba90032000425c8b3c800301245918a2915da002c5be8a9b02aa3c1475d802d0056009408380351766000402d8b8f00ae1b0c11e86a9009500d6782801914522bb401a800b16fa006c5d480dd041e051c25a8bac803328a400d8ba900162df426784cd003205547828ebb020e00f43a186c300b62ecc10783910b4a149202dc025005600b45768a9b00022e3c02b820d039608f45ab403d80323aec0838025005600b4782815500922c8c5148aed15361aa401e8bb300022e3c02b823d00971b245ab4001882200041be8071044a184420d403d8e4e0064782843114522bb401a800b16fa006c5d480dd00c2083c1c8814708aa2eb200cc00b16fa018459e80190d72018a00cc01b1752134438a803d1d9a10c42208019174900f638a8a2915da2cf401a801b1752002c5be806109a2133c5d6838f00962e9401e837108fa2e3a025c01b17522eb41c7804914520b545d68aed1fae2c8a024ca2915da00d40058b7d00362ea406e80610a8a3a547ea8e27167a2e3c5d68431098208341c7805f0e521c9c3628705036e1dc40e5829b174a01245ab8bb316d606d4357401b80362cf42a281b88037006c5d6819f1faa28a41df817e80370efc00d403d841a03640258385007a1dc421886a9027603d4360401b80b62b3400d8a290429016e00d8195167900f626884cf070a06fa00dc39d00162df403084d309a205541cb854501de07f45918ebb1452009407a8aed006a006c5c780bb06222ecc5b583930092030c56680cf011a1d7200dcaed004a133c266801b1766087c0d68b5716d60b241ab826704d20304566401b95da2c8c14d87410d4a06c2005c00b073a00f45c7801b167a05541cb806d03fa086c5d98b5700b62eb414d87410d7e072c032ca2915d9016e0aa8a9b00b604dc08486b28037002c00d86b115da0efc557817100bb389c591401b801600f45c7839d00b62eb400d84bd175d016e078815902ea01b41b581fd04362ecc5b5805b16ad00f6110803c803710c400d805f072601745d9405f80c2115202ec00b15360e145d2834d0d320ef40ca83b704e22b3200dc4510862018472186b7003601740d2401b833e002c02f80d3077e2aba005c0650036002c2188b3d17522eb4260838f01b6017e5d68b3d00c21c92005c065167a002c566813b020a0634591400b80be2abc047800b1739017e358806502760284098401b80ca2cf41a08b8f175205641cf805f1766006c0ca8acc80bf056406d806109a61344108839100be2d5c10d805301c203a45668aaf008a00cc79b8087028e19dc07a813680bf084401b81471fd61ac45918aed00be072a032c341171e01945d6839f02c601a40a48bb30146086c5b58b571d9a016e01b84cf099a05040a3805b0e2d0196076815506822e3c5d4806109a6133c1c7831f06d6014c5b581fd0446086c0248bb316ae0a6c01b873f0e5a1c14032868b01ca03440f58aaf159a099c7d5431f871e055426884cf07420e545d98ba50536409439f403d873a03c401e41cb89a6133416481ca860f134426683e68537133c266861704220e4c293427989a213341ad421584ca05fa0a4c21500d1051e2208ba5009601840a08387060d050626884cf086211045d2838706e103f626884cd06b901860a48b3d02822c2c0a38aed01fa053c5d6806109a2133c26686b1053610c420f8ba504f22e820a4c343171e05240a18aed14522c2a0cdccb3033a30ea0ccc31f03360664609431f98360674645410f8a3607140874313848605bc71243098bc2176419a82f7800627c2172c0930fb63b5c1b382d38162014a166c2cd1242129c48f42cd859a24947018923090e247a166c2d31d0a0b32169c669124d0b36491849f123d08de11b8c24858f37a40c242a7864e0c4a14cc5dd0bf226820bac15902e9007600e83728353) (ReplayFast.packedGroup 6 0x1a603b8009801601a401a80e70ee6087c03f80090a8205dc306859d00c9002603f80e70ee6087c01a81d900d2380c4f88369016e0e9c1d2852d078e05f40bd8f4d00de08cc00489fa80ff1dcc01a80690016021c03f802702fa034a043c0e70ee6087c1b48541011a044c0af8086811b039c3b9821f01ba025a034c00b00d20ba4046866314a501de08f80e7039e0312037c27306460c94452403581ce07443b9821f06d215f401a80df084e102c1d380671c560f34075805308ce01da01ac0e703a217c4090812700ce00d4035400b81ce1dcc10f83690afa17c404a8649013a0adc0e880d5061a15040ab839b074a13ac061806f0016024470b409d812a1924202877301ce17c414e813d08be055c04e8ee4818b019c0354095880a17c4073877306d20a7410f83a7063a117c23081570252014c30880b10232039200ece39012a007417140b7816e04e42508154816f3a140ac80b7028e19a424881c4816f12a40ac40b39e523402055c0f71d1d010e0c28fbb0085013e055804f066902ae10b8334814b168c0bb400994f2289c0e288f314b6262c2fd85d905660022050c109117e0c8c44d408b837e04241908134805f063c33989f1005e282c0018335011600fc4ab408b93ae1e5c0178a0b031e19cc100402f8ce606bc4f8802f02d605bc045832d1daa3a2415e85c7055e17540d48335031e24146da8775064e00c411e80e109e62a22045c67313e200340d48904805f060c18d800d002624146d48a29067600ba043c2d3004d01f60b58ca680db052c06640398426005402b40338166014a00bc5f106d20314057842480270a347148011801a00441a584a111ad004600681eb11223d6c464803f06a50036009800d051e255c48d81930dc21dfc001867f1b6a0cd2006c0130b4601f401c80a101560d040bb84ad001a3eec043400d848e10ec0068335009e0af404584f501a20b1405b400d848e10ec20782c303e6138400b80d1001a0ab410d8305016e093c0bd806c801b032407880e90376035c05b806d006600340088c9719d201c610180ec801b053420a81a503161ad41a484591c821a3403884dd014a0e24006835a81af093c1048beb17c205745f140b799c6327c0c88c2a8157028401c807d048e0d1c09f8fbb01de02ac02782d7066902ae1a3821d1f760af416b81d88143004c2d181af02ed00e619e833b0071022e514877d030500e6009833300fa15b419b80b7145215ec19a8039064e07040cf8193031e08ac0478e210142094c3c1407d848e01f42d18d5908760d143b28d01187624c40c6877d19b501f619e833b19e201f4273811b032a30b2027c3270642072a009c24d0026022c055804f0ada0142055c2430025022e00982430c1a004c185824d048e15b42d180ab00a31bc40e6404f80260c2c126822b051e15b412385a3033e02ac16e865680270934009825f01ae03dc0458051066a07744d88db50eee1b6c0278e911469035e12f89e48117022c12583348117004c15e8007010a0934115858d051e19a4488856d03ba18ec6da85e1064e29243bb825100021b4c39b8037038611e412a81790b56022c06b80a507221a4c389811109f207ec412829f0d0e114c6a3425f849a0a3c33489110ada075c3a886d71df109364958669092a2442124c325045a168c32b86f90ef2097a009c5a3065e0cec334833d1222004c0c9891b059a0806184879880270a3c009820104870c840e6420183960c9c0e6c0030669004e1b680131bfe01f2027c59d009d021604289b50486098c497824913d60ad41268167039a199c3d283090401090e12489eb039a0c8c1214263849a059c12489eb0c521be43bc81cd0cce27c412fc30912a109366de89e10916291a121c243066909261248f5b148d09262458248849703dc3a74249922219a4042424385ee19cc3338911092e295a042c08514ad03de334832f0c0e183430785cd0b8236ac15e8319048605ac037825b0ebe03dc3b582fe80f301e41528e86824b019c1e64019835e02d46238125023e00641f6836481530ec405440e39416281c07189ac83f307e452d84a1144d06763078eb91e0502360468a5b0582292a026c19d0099038e001897313d217f4071850d0a361dcc50140e38b16058c2b582f5058617643b68f73051a1da43b187370cfe169c07183db1c76084a022c045059502f62c080bc8097160402540578b02015a120c58105e502662c08098847b160417042258b0239ea055c5810155088e2c08288842f160413f42158b021c6a109c58107fd08462c0863e841f1604545420d8b0224da103c58113cd07f62c08a1683eb16044bd41eb8b02240a0eec581147d07362c08a548397160450441c58b0229ea0dfc58113d906e62c08970836f160453841b58b0227da0d8c581136506b62c089d8833f16044ea41938b0225520c7c5811531061e2c08a3682ff160449641758b0225620b8c58114b1058e2c08a0c82b3160452841558b0228ea0a4c5811481051e2c08a968287160448341418b02288a09dc58114e504e62c08a6c826f16044d241358b0225fa098c581130d04ae2c088ec8213160447141078b022362082c5811195040e2c08a328203160450040fd9a0213046c040f99c02010a079c0f3116a19a445d80f91162129445740f9915e3a1425088b281e7125445740658be2))) (q (ReplayFast.packedGroup 6 0x60404c87750ec61e6400d404181520cd200ecef90081001e00e800700863b4402e806900f201ec001805901461d9c24086f5013a17c42be80da800f0074003805b003a128402f4007803a01dc74280b300d6003c02e826d0db21ba4003401d801e007402481cb0b1207ac1168e03036e05a46e1819e8093012400c80168093018400a804901e5018600e84a31c0606d2013c2850bea06bc2be80530a1a03ec1ed8027076201cc7be808280a715f42fa80a709e202b41d881d501260622024c017003a128c1128e031ebe06d47938130803b010c7ad8081012a3e1c3c186db094608340958ef90281006e5c085dd0039003e00c8061015d002646a806f016a161411b800f0246047400d81e703a6005c004400f8b0a02d40448189034e06ac1a280531c76003c13d4007800e0122054c007015102460038090805f001c0174035800e00d2059c0070179012e003804a815f001c0ad40ab800e065a052c0070869028e0038212813b001c107409b800e258204cc0071239025e0038332811f001c3e3408d800e1f0a045c00712290216003893880ff001c4de407b800e06b203cc007031d01de003817480d7001c0b84069800e058a02fc00702910176003814280b7001c09d4059800e04da020c00712f900f600389728077001c4554031800e224a016c00711b500ae00388ee8053001c4cb4023800e380c0ad401d85620bd42fe86e50dd2017c16782ed03660baa00bc0a5000f01ac0038023002e0cc4014805b1c060072014c1bd018e02fa00eca290145001e0038023002e02ca003c02d0cca016c3228e3904ca01ec70186790052191c07a810d01fe001c307801c800f001c011801706ee00aa016c0231c0100ae6598d811b0635fc63b80fd071e10e2011c33d0046005c3128665068a069c0168ebb1e0a1704015819d1d7207ec18a85f100fe01a46c24023802e066c1b7803c802f000c701802300b6191400c80b50b0a005c1a282a900ee036404d82c6802f02d400b8041034638ea011c05b00ba016402d80850cca01e402c805b009e11bc02d80230b160f7c018805b012e04140dc810f00760402042ce85048101e602d849500eb091410a405980b6016402ec6690445016602d849101160284193832512c901367018007034101260d6818f000604bc09b4023840e008c0a04043865a00cc021805d02e6056a019c043035e00cc0268fd50996098404740338086031c0198e4b0087010c024831b06261cbc0cc40438636010a028ce950efa01e41a340339daa19c415e831b047e06bc1a380331ea238e2019c34700660a1a01fc059009900c625080238006001c011803f00b608440fa803102fe07d42ee81b1013217f402886e70ec6278c7b98e7d03c61434704818680a305a437984031da2041a018c1690b1a08bc0f086f70e6e00c408185690902265428d85a7013a041a01fc49d03f9008e4f0805b004612544f240238916014430780ab0ad6210c510858b07be000c19a8f5d064600fc10c8777126a143439b85a10ee6075c532828d00ea008c4758a69046a0234450405180a212740424051815615ac02d89f5015e014449a40af9da20ce4055805b13ea23ac12489ba815707740db8669090e2442054c9570de2282a026c04d1826065464b4081810208e4485831681470d640c140618032101c6d6816d00c102761d48e7e811b0b9c0464017816a161400b80e706d2047c0e78124812f17642ee81b88127048c04940458e6e16ac1c886db04de1b4c115809f0e9209b400681e50089025600681ea808b01b459b8cef08f20be41e8804480df000c03740619d6a32d41ce811500c102462d180e2811b168c3ad40878b460c2203fc5a305dd002611d800880f3168c21d40778b4609d2037c66f001101ae333800880d3168c29c40678ce60022032c5d90bc20cd202ec6670012016e19782bd062603dc32e80ab0aba05ac6d585c7000e096a02ac00d112100e612e83c6806b0c2c01c4033844202ea018c5f10539002e0a782308013002c00484a1147a0024237866903f1009e2be81d10151002e25180099c060024522800b0922296a005c00b1c06009c3348144804f19a4004830b0145002e70181f70ce2296a004ce03004e0024499832d06363a2415e810b02de171c2e680310066002c22f825a8067101422d80c104f9002e0bb80271c0600244998e890636042c19682bd02de00c411f84050b42104c03c8da506ea0172004c0271c06002c4c180b7006629bc19782bd0012020453181df125223a2019ce03101202dc00589830bc2009c004808103de0a9c474400b9c06009c20280b7044e035415b8ed50bee183c3058a67126629bc4f88f0902c2002a013ce030066009c05b89f3064a23a4191898302521914307820b05760ae42fa840500ce10a475580b500aa0622013ce0313e6202405b80270ede37140f88ed305b500ce70189f3028a380c22f8a6f080a202405b81ff1d92260a013c0b71cd6002e53180098012002c00bc0e7039e02bc06f400b801200d400580e70ee6087c1b4801704b2109c232846702ae024c04b40178ee6039c10f800906d2005c21383a702ae016c05883c7038e062200bc00b006a002400b855b00d5005e1b4825900c900263b98009004e0e9c00b402781ce00240e78773043e0da42f88069015e10940af8033004d) (q (ReplayFast.packedGroup 5 0x160058009008600042c48007001a0014001804f12a21dbc6d186e1135100360048043000e232400c877f03020d4a005c087000d00260038087001e005c004800b067606bc07c8051007d00260008589000e005c00c80090f061e043bf83db0dd219fc4a8800d010201540018013002a1e14008401591160b7c4874013804239841b48f4d009a00e2008c29901e607240978e61111d003600382cd001e000c1aa400980021624003856b00321e0c3bf87370cfe16ac4a88011001a22440098009003e0b32008c007003200043c1873703d214342c4856b0b563d5c0088081000600ac14c82fa802300042c48007059a001400a800f01e5002e005800f0035002e000800700321dfc33f8951002217e43c087310f061cdc36d86d30b1215ac00b81af095a36d404f828f0e9209b40bc826f0b56081405c852100da33cc19b800b19de3f6c03881331452324200dc0070ad6005c00d801d0de2200a00ec01b000e000400c877f0cfe254400887830db6005c00e80250006225c117859700e9009628d81c90a1a00ac003800100321e0c39b856b002e06bc2fa802700a63a7c1818301004a033c03180b1058d00760d781ed05e2025c1a3401b800e000400c877f0cfe254400887810e621ba437287830e6e15ac00b84ad061603cc00d82930522007401487890f0e0ca437e802b01f607b40a88378805714343b9816480530a4414985f904d604bc15582f505621484023812d022e076c01b82d0803b15ac0d782b700fa09dc0e48053004e1434151401b800e000400c877f0cfe254400885f90ad6032c2868bdf05f5004600080190efe1bcc3c186db0b12001c00b81af001a006c0078011003a3d6c25188ea803b025c4648cf307fa18a200dc0f30102002400f89a8803300042558f870946380c51040018006001c03280010086006c00c803c803700047688001008602ac00b802f000e019405189510eea1dbc6e2801b003a024200dc731003603ca00eced3045a3acc77581671b7a01fa00cc09b0f323b4401d4001802e00bc0008019010200ec045802902f21d4436b801c8053143428d87730051002e00b828f0bfa1634003856b0c7606bc2568737008a05e2000c01700323d6c019833b0102001c032863b035e00ac046808f0132012c018808505ea25440008775066e095c3988d5319f235bc1fd8f7305fa0a5414b800a80570cec003856b002e06bc256858d005608ac1478db5064e0cdc128815319e21ddc3ba8d53006e070c36d87370e621854137806d0b5500ae01584a100590066048800700ca15ac00b830b014a0104024808b0506006401a4049800e15ac37883231eba) (ReplayFast.packedGroup 2 0x118067004619c40048ed100060004002800b000e3e1c3bf867f12a200d40058007000200240028f870efe19fc4a887810dd217e4021858900ae003428685150a361814007889705ea04bc4f182290141003e14c877312d50036003856b0002002c00b80051f0e1e0c39b87810e6217e42c481af1d95))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22652 : (runProg 6 (evenMask 217) (s22652,get4 s22652 0) p22652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h31 h47 h64 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22652 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4390,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),Z5575,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2100 57),Z6893,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z173 68),Z4722,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1176,Z5855,Z1176,Z1176⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),Z7161,(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,Z3341⟩,⟨⟨(R u65 Z421 65),Z5188,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1431 96),Z6174,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2647,(R (R Z7444 u31 31) u94 94),Z2647,Z2647⟩,Z3620⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5390,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u4 Z1822 4),(R Z6456 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R Z7735 u31 31) u94 94),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4540 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z5729 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2178 106),Z6934,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3086⟩,⟨⟨Z228,Z5082,Z228,Z228⟩,⟨(R u96 Z1210 96),Z5962,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u47 (R u15 Z2416 15) 47),(R Z7217 u94 94),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3388⟩,⟨⟨(R u106 Z476 106),Z5226,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1505,Z6246,Z1505,Z1505⟩,⟨Z2683,Z7477,Z2683,Z2683⟩,Z3696⟩,⟨⟨(R u15 Z765 15),Z5413,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1860 68),(R Z6537 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2847 117),Z4178⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4638,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5752 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2224,(R Z7003 u31 31),Z2224,Z2224⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z328 u79 79),Z5107,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1282 u91 91),Z6034,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2472,(R Z7257 u31 31),Z2472,Z2472⟩,Z3491⟩,⟨⟨(R u4 Z551 4),Z5298,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6314 u31 31),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2717,Z7576,Z2717,Z2717⟩,Z3794⟩,⟨⟨Z864,(R Z5490 u91 91),Z864,Z864⟩,⟨(R u102 Z1966 102),(R Z6614 u110 110),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u121 Z2930 121),Z4246⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4685,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1126 u94 94),Z5822,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u106 Z2272 106),Z7080,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u128 Z3295 128)⟩,⟨⟨(R u68 Z365 68),Z5162,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1337 u94 94),Z6106,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2581,(R Z7401 u94 94),Z2581,Z2581⟩,Z3548⟩,⟨⟨(R u68 Z589 68),(R Z5326 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6382,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u117 Z2748 117),(R Z7647 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3858⟩,⟨⟨Z916,(R Z5537 u103 103),Z916,Z916⟩,⟨Z2047,(R Z6755 u31 31),Z2047,Z2047⟩,(R u57 Z2953 57),Z4309⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4404,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),Z5584,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6902,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z180 1),Z4730,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1180,Z5861,Z1180,Z1180⟩,⟨(R u47 Z2404 47),(R Z7178 u94 94),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3355⟩,⟨⟨(R u65 Z428 65),(R Z5193 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1444 u91 91),Z6190,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2661,(R Z7453 u31 31),Z2661,Z2661⟩,Z3637⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z5398,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u4 Z1831 4),Z6474,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2808 53),(R (R Z7755 u94 94) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4127⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4546 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5735 u103 103),Z1023,Z1023⟩,⟨(R (R u106 Z2185 106) u110 110),Z6940,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R u128 Z3090 128)⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z5086,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u96 Z1222 96),Z5978,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z7229 u31 31),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3417⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z5261 u103 103),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6266,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2691,(R Z7503 u31 31),Z2691,Z2691⟩,Z3730⟩,⟨⟨(R u78 Z797 78),(R Z5428 u91 91),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1871,(R Z6545 u94 94),Z1871,Z1871⟩,(R Z2881 u64 64),Z4188⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4648,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,Z5795,Z1087,Z1087⟩,⟨(R Z2238 u111 111),Z7041,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z334,Z5112,Z334,Z334⟩,⟨Z1302,Z6054,Z1302,Z1302⟩,⟨(R u128 Z2500 128),(R Z7274 u110 110),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3500⟩,⟨⟨(R u4 Z560 4),Z5302,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1659,Z6326,Z1659,Z1659⟩,⟨(R u53 Z2729 53),(R Z7595 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3800⟩,⟨⟨Z887,(R Z5496 u91 91),Z887,Z887⟩,⟨(R u102 Z1973 102),Z6646,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u121 Z2936 121),Z4252⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4690,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1135,Z5829,Z1135,Z1135⟩,⟨(R u106 Z2282 106),Z7107,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u68 Z372 68),Z5168,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1349,Z6122,Z1349,Z1349⟩,⟨Z2600,(R Z7414 u31 31),Z2600,Z2600⟩,Z3575⟩,⟨⟨(R u15 Z615 15),Z5333,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6406,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u53 Z2754 53),(R Z7658 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3862⟩,⟨⟨Z938,(R Z5541 u103 103),Z938,Z938⟩,⟨(R Z2054 u38 38),Z6800,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u121 Z2976 121),(R (R Z4328 u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4518 u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R Z5718 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2125 121),(R Z6907 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z206 65),Z5070,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1189,Z5867,Z1189,Z1189⟩,⟨(R u47 (R u15 Z2408 15) 47),Z7190,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3373⟩,⟨⟨Z440,Z5204,Z440,Z440⟩,⟨Z1472,Z6206,Z1472,Z1472⟩,⟨Z2668,(R (R Z7457 u31 31) u110 110),Z2668,Z2668⟩,Z3644⟩,⟨⟨(R u15 Z710 15),Z5404,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1837 4),(R Z6494 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2819 53),(R Z7789 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4146 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4592,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1041 53),(R Z5740 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2189,Z6976,Z2189,Z2189⟩,(R u128 Z3095 128)⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z5093 u91 91),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u57 Z1239 57),(R Z5990 u94 94),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2456 47),Z7246,(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3424⟩,⟨⟨Z517,Z5285,Z517,Z517⟩,⟨(R u96 Z1588 96),Z6286,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2701,Z7520,Z2701,Z2701⟩,Z3756⟩,⟨⟨Z811,(R (R Z5461 u91 91) u103 103),Z811,Z811⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z6554 u94 94) u110 110),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R u128 Z2903 128),Z4198⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4666,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,Z5812,Z1098,Z1098⟩,⟨Z2242,Z7047,Z2242,Z2242⟩,Z3183⟩,⟨⟨(R u4 Z341 4),(R Z5141 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1312,(R Z6066 u31 31),Z1312,Z1312⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7297 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3527⟩,⟨⟨(R u4 Z566 4),Z5308,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),Z6350,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2738 117),Z7621,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3826⟩,⟨⟨Z899,(R Z5502 u91 91),Z899,Z899⟩,⟨Z1981,(R Z6674 u110 110),Z1981,Z1981⟩,(R u121 Z2942 121),Z4282⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4704,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1158,Z5835,Z1158,Z1158⟩,⟨(R u47 Z2296 47),Z7116,(R u47 Z2296 47),(R u47 Z2296 47)⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u68 Z379 68),Z5172,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,(R Z6134 u31 31),Z1394,Z1394⟩,⟨Z2608,(R Z7424 u94 94),Z2608,Z2608⟩,Z3589⟩,⟨⟨(R u78 Z634 78),Z5338,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1789,Z6422,Z1789,Z1789⟩,⟨(R u53 Z2760 53),(R Z7695 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3874⟩,⟨⟨Z950,Z5561,Z950,Z950⟩,⟨(R u102 Z2070 102),Z6823,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u121 (R u106 Z2980 106) 121),(R Z4354 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4526 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R Z5724 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2166 106),Z6920,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z214 65),(R Z5077 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1203 u32 32),Z5872,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u47 Z2412 47),Z7196,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3380⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z5211 u91 91) u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1496 u94 94),(R Z6218 u110 110),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2674,Z7468,Z2674,Z2674⟩,Z3651⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z5408,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u68 Z1853 68),Z6514,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2833 117),Z7818,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4167⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4620,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5747 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2198,Z6990,Z2198,Z2198⟩,Z3102⟩,⟨⟨(R u15 Z289 15),(R Z5100 u91 91),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1270 121),Z6010,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2463 47),(R Z7251 u94 94),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3472⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5291,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1640 96),Z6302,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2713,(R Z7529 u94 94),Z2713,Z2713⟩,Z3780⟩,⟨⟨(R u65 Z845 65),(R Z5484 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1954 102),(R Z6574 u31 31),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u57 Z2914 57),Z4224⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4676,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1114,Z5816,Z1114,Z1114⟩,⟨(R Z2268 u42 42),Z7071,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u4 Z351 4),(R Z5146 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1329,Z6082,Z1329,Z1329⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7351,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3539⟩,⟨⟨(R u68 Z581 68),Z5312,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6362 u94 94),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u117 Z2742 117),(R (R Z7643 u31 31) u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3830⟩,⟨⟨Z911,(R Z5508 u91 91),Z911,Z911⟩,⟨(R u47 Z1995 47),Z6736,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u57 Z2947 57),Z4302⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4708,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1165,Z5843,Z1165,Z1165⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7131 u94 94),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3319⟩,⟨⟨(R u1 Z392 1),Z5180,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1404,Z6150,Z1404,Z1404⟩,⟨Z2613,(R Z7434 u94 94),Z2613,Z2613⟩,Z3596⟩,⟨⟨(R u78 Z680 78),(R Z5370 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1814 u103 103),Z6442,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2783 117),Z7716,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3879⟩,⟨⟨(R Z968 u91 91),Z5567,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2083,(R Z6846 u94 94),Z2083,Z2083⟩,(R u57 Z3000 57),(R Z4368 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4392,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z5576,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 Z2102 57),Z6895,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z174 68),Z4725,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1177,Z5856,Z1177,Z1177⟩,⟨(R (R Z2372 u14 14) u38 38),(R Z7168 u110 110),(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,Z3351⟩,⟨⟨(R u65 Z422 65),Z5190,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1432 96),Z6178,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2648,(R Z7447 u94 94),Z2648,Z2648⟩,Z3632⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z5393,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u4 Z1825 4),(R Z6458 u31 31),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2788 117),(R (R Z7736 u31 31) u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4542 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),(R Z5730 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2182 106),Z6935,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3087⟩,⟨⟨(R Z249 u14 14),Z5083,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1212,Z5966,Z1212,Z1212⟩,⟨(R u47 (R u15 Z2417 15) 47),Z7221,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3412⟩,⟨⟨(R u78 Z478 78),Z5227,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1507,(R Z6253 u94 94),Z1507,Z1507⟩,⟨Z2684,Z7481,Z2684,Z2684⟩,Z3726⟩,⟨⟨(R u15 Z767 15),Z5416,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1862 68),(R Z6538 u94 94),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2859,Z4181⟩⟩,⟨⟨⟨Z88,Z4639,Z88,Z88⟩,⟨(R u117 Z1069 117),Z5789,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2225,(R Z7007 u31 31),Z2225,Z2225⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z5108,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1288,Z6042,Z1288,Z1288⟩,⟨(R u128 Z2497 128),(R Z7259 u31 31),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3493⟩,⟨⟨(R u4 Z554 4),Z5299,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6316 u31 31),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2718,Z7586,Z2718,Z2718⟩,Z3795⟩,⟨⟨Z875,(R Z5492 u91 91),Z875,Z875⟩,⟨(R u102 Z1969 102),Z6630,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u121 Z2932 121),Z4249⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4686,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1127 u94 94),Z5824,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u106 Z2279 106),Z7083,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u128 Z3296 128)⟩,⟨⟨(R u68 Z366 68),Z5163,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1338,Z6110,Z1338,Z1338⟩,⟨Z2582,(R Z7402 u31 31),Z2582,Z2582⟩,Z3550⟩,⟨⟨(R u68 Z590 68),(R Z5329 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u102 Z1744 102),(R Z6386 u110 110),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u117 Z2749 117),(R (R Z7648 u94 94) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3859⟩,⟨⟨Z917,(R Z5538 u103 103),Z917,Z917⟩,⟨(R Z2051 u38 38),(R Z6784 u31 31),(R Z2051 u38 38),(R Z2051 u38 38)⟩,(R u57 Z2955 57),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4406,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),Z5585,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6904,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u1 Z182 1),Z5057,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1181,Z5862,Z1181,Z1181⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z7179 u31 31),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3357⟩,⟨⟨(R u65 Z430 65),Z5200,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R Z6193 u94 94),Z1447,Z1447⟩,⟨Z2665,(R Z7454 u31 31),Z2665,Z2665⟩,Z3639⟩,⟨⟨(R u15 Z706 15),Z5399,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1833 4),(R Z6478 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2809 53),(R Z7757 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4128⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4548 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R Z5736 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2186 106),(R Z6950 u31 31),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3092⟩,⟨⟨(R u78 Z262 78),Z5087,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1223 96),Z5982,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u47 (R u15 Z2421 15) 47),Z7232,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3418⟩,⟨⟨Z493,(R Z5265 u103 103),Z493,Z493⟩,⟨(R (R Z1526 u14 14) u32 32),Z6270,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2693,Z7510,Z2693,Z2693⟩,Z3732⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5429 u91 91),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u53 Z1885 53),(R Z6546 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z2883 u64 64),Z4190⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4652,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,Z5798,Z1088,Z1088⟩,⟨Z2239,Z7042,Z2239,Z2239⟩,Z3158⟩,⟨⟨(R u4 Z335 4),Z5113,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,Z6058,Z1305,Z1305⟩,⟨(R (R Z2502 u110 110) u111 111),Z7276,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3501⟩,⟨⟨(R u4 Z561 4),Z5303,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u1 Z1663 1),Z6330,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2732 53),(R Z7599 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3801⟩,⟨⟨Z888,(R Z5497 u91 91),Z888,Z888⟩,⟨(R (R u102 Z1974 102) u110 110),Z6654,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u121 Z2937 121),Z4258⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4691,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1151 u31 31),Z5832,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u106 Z2284 106),(R Z7108 u94 94),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u68 Z373 68),Z5169,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1363 u31 31),Z6126,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2601,Z7417,Z2601,Z2601⟩,Z3577⟩,⟨⟨(R u78 Z631 78),Z5334,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1765,(R Z6409 u94 94),Z1765,Z1765⟩,⟨(R u53 Z2755 53),(R (R Z7688 u31 31) u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3866⟩,⟨⟨Z940,Z5556,Z940,Z940⟩,⟨(R Z2056 u38 38),(R Z6809 u31 31),(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u121 Z2977 121),(R Z4343 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4520 u103 103),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),(R Z5721 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2126 121),(R Z6908 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3052⟩,⟨⟨(R u65 Z207 65),Z5072,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1192,Z5868,Z1192,Z1192⟩,⟨(R u47 Z2409 47),Z7191,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3375⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5205,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1473 u31 31),Z6210,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2669,(R Z7459 u31 31),Z2669,Z2669⟩,Z3645⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z5405,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u4 Z1838 4),(R Z6498 u31 31),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2820 53),(R (R Z7792 u31 31) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4153⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4594,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5741 u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2193,(R Z6978 u110 110),Z2193,Z2193⟩,(R u128 Z3096 128)⟩,⟨⟨(R u102 Z270 102),(R Z5094 u91 91),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u57 Z1242 57),(R Z5994 u31 31),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2458 47),(R (R Z7248 u31 31) u94 94),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3427⟩,⟨⟨Z523,Z5288,Z523,Z523⟩,⟨(R (R Z1605 u79 79) u91 91),Z6294,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2703,(R (R Z7522 u31 31) u94 94),Z2703,Z2703⟩,Z3775⟩,⟨⟨(R u1 Z814 1),(R (R Z5462 u91 91) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1914 117),(R Z6561 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2904,(R Z4210 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4670,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1099,Z5813,Z1099,Z1099⟩,⟨Z2249,Z7051,Z2249,Z2249⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R u4 Z345 4),(R Z5142 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1313,Z6070,Z1313,Z1313⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7298 u31 31),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3531⟩,⟨⟨(R u68 Z574 68),Z5309,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1706,Z6354,Z1706,Z1706⟩,⟨(R u117 Z2739 117),(R Z7633 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3827⟩,⟨⟨Z901,(R Z5505 u91 91),Z901,Z901⟩,⟨(R u47 Z1982 47),Z6682,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u121 Z2943 121),Z4292⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4705,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1160,Z5837,Z1160,Z1160⟩,⟨(R u47 Z2299 47),Z7122,(R u47 Z2299 47),(R u47 Z2299 47)⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z384,Z5174,Z384,Z384⟩,⟨Z1396,Z6138,Z1396,Z1396⟩,⟨Z2609,(R Z7425 u31 31),Z2609,Z2609⟩,Z3591⟩,⟨⟨(R u78 Z635 78),Z5339,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1790,Z6426,Z1790,Z1790⟩,⟨(R u53 Z2762 53),(R Z7699 u31 31),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3875⟩,⟨⟨(R Z964 u91 91),Z5562,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u102 Z2071 102),Z6827,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u121 Z2981 121),(R Z4358 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4528 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R Z5725 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2171 106),(R Z6923 u31 31),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z218 65),Z5079,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1205,(R Z5914 u94 94),Z1205,Z1205⟩,⟨(R u47 Z2413 47),Z7200,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3382⟩,⟨⟨(R u106 Z470 106),(R Z5219 u91 91),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1497 u94 94),Z6226,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2677,(R Z7470 u110 110),Z2677,Z2677⟩,Z3690⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z5409,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u68 Z1854 68),Z6526,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2836 117),(R Z7819 u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z4168⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4622,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5748 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u47 Z2207 47),(R (R Z6992 u31 31) u94 94),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z290 15),(R Z5101 u91 91),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 Z1271 121),(R Z6014 u110 110),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2465,(R Z7252 u94 94),Z2465,Z2465⟩,Z3475⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5293,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6306,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2714,(R Z7537 u31 31),Z2714,Z2714⟩,Z3784⟩,⟨⟨(R u65 Z851 65),(R Z5485 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1957 102),(R Z6578 u31 31),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z2918 57),Z4230⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4678,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1123 u94 94),Z5819,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 Z2269 106),(R Z7072 u94 94),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u4 Z352 4),(R Z5147 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1334,(R Z6086 u110 110),Z1334,Z1334⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7353 u31 31) u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3540⟩,⟨⟨(R u68 Z583 68),(R Z5313 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1736 u42 42),(R Z6366 u31 31),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2744 117),(R Z7644 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3837⟩,⟨⟨Z913,(R Z5534 u103 103),Z913,Z913⟩,⟨Z2030,Z6751,Z2030,Z2030⟩,(R u57 Z2948 57),Z4305⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4714,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1166,Z5848,Z1166,Z1166⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7135 u94 94),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3321⟩,⟨⟨(R u1 Z402 1),Z5182,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1415 u32 32),(R Z6154 u110 110),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2623,(R Z7435 u31 31),Z2623,Z2623⟩,Z3601⟩,⟨⟨(R u78 Z683 78),(R Z5371 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1815,Z6450,Z1815,Z1815⟩,⟨(R u117 Z2784 117),Z7721,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3880⟩,⟨⟨(R Z969 u91 91),Z5568,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2095 57),Z6886,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3001 57),(R Z4378 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4396,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),Z5580,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6899,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z3015 57)⟩,⟨⟨Z175,Z4726,Z175,Z175⟩,⟨Z1178,Z5859,Z1178,Z1178⟩,⟨(R u47 Z2402 47),Z7173,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3352⟩,⟨⟨(R u65 Z424 65),Z5191,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1433 96),Z6182,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2649,(R Z7448 u94 94),Z2649,Z2649⟩,Z3633⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z5394,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u4 Z1827 4),Z6466,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z7739 u31 31) u94 94),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4543 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R Z5731 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6936 u94 94),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3088⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z5084,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u96 Z1213 96),Z5970,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u47 Z2418 47),Z7227,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3413⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z5228,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1509,(R Z6254 u94 94),Z1509,Z1509⟩,⟨Z2689,Z7501,Z2689,Z2689⟩,Z3727⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5417,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1863 68),(R Z6541 u94 94),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2878,Z4183⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4642,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1070,Z5792,Z1070,Z1070⟩,⟨(R Z2236 u111 111),Z7025,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z5109,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1299,Z6046,Z1299,Z1299⟩,⟨Z2498,(R Z7263 u31 31),Z2498,Z2498⟩,Z3495⟩,⟨⟨(R u4 Z555 4),Z5300,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6318,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u53 Z2721 53),(R (R Z7588 u31 31) u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3797⟩,⟨⟨Z882,(R Z5493 u91 91),Z882,Z882⟩,⟨(R (R u102 Z1971 102) u110 110),Z6634,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u121 Z2933 121),Z4250⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4688,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1128 u94 94),Z5825,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 Z2280 106),Z7089,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u68 Z367 68),Z5165,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1339 u94 94),Z6114,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2585,Z7405,Z2585,Z2585⟩,Z3566⟩,⟨⟨(R u68 Z592 68),Z5331,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6394,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u117 Z2751 117),(R Z7650 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3860⟩,⟨⟨Z922,(R Z5539 u103 103),Z922,Z922⟩,⟨(R Z2052 u38 38),Z6795,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u121 Z2974 121),Z4311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4410,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),Z5586,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2121 121),Z6905,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z186 1),(R Z5058 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,Z5865,Z1182,Z1182⟩,⟨(R u47 Z2406 47),Z7180,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3359⟩,⟨⟨(R u65 Z431 65),Z5201,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u31 31),(R Z6194 u94 94),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2666,(R Z7455 u31 31),Z2666,Z2666⟩,Z3641⟩,⟨⟨(R u15 Z707 15),Z5401,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1834 4),Z6486,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2810 53),(R (R Z7759 u94 94) u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4552 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R Z5737 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6972 u94 94),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3093⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z5088 u91 91),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1231,Z5986,Z1231,Z1231⟩,⟨Z2454,(R Z7238 u94 94),Z2454,Z2454⟩,Z3420⟩,⟨⟨(R u15 Z499 15),(R Z5266 u103 103),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u96 Z1581 96),Z6274,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2695,(R Z7512 u94 94),Z2695,Z2695⟩,Z3743⟩,⟨⟨(R u78 Z799 78),(R Z5430 u91 91),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6549 u94 94),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u128 Z2900 128),Z4192⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4656,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,Z5801,Z1090,Z1090⟩,⟨(R Z2240 u111 111),(R Z7043 u94 94),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z339 4),Z5114,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1310,(R Z6061 u94 94),Z1310,Z1310⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7281,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3505⟩,⟨⟨(R u4 Z563 4),Z5304,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1689 65),(R Z6334 u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2736 53),(R Z7603 u31 31),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3806⟩,⟨⟨Z895,(R Z5498 u91 91),Z895,Z895⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6658 u110 110),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u121 Z2938 121),(R Z4270 u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4695,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1153 u31 31),Z5833,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2293,Z7112,Z2293,Z2293⟩,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R u68 Z377 68),Z5170,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1364 u31 31),(R Z6129 u94 94),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2602,Z7421,Z2602,Z2602⟩,Z3583⟩,⟨⟨(R u78 Z632 78),Z5336,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1787,(R Z6410 u94 94),Z1787,Z1787⟩,⟨(R u53 Z2757 53),(R Z7691 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3868⟩,⟨⟨Z941,Z5557,Z941,Z941⟩,⟨(R u102 Z2067 102),(R Z6819 u94 94),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u121 (R u106 Z2978 106) 121),(R Z4344 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4522 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z5722 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2128 121),Z6911,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3061⟩,⟨⟨(R u65 Z212 65),(R Z5073 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1195,Z5870,Z1195,Z1195⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z7192 u94 94),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,Z3376⟩,⟨⟨(R Z464 u42 42),Z5207,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1484,Z6212,Z1484,Z1484⟩,⟨Z2671,Z7462,Z2671,Z2671⟩,Z3647⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z5406,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u68 Z1848 68),Z6506,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2821 53),Z7801,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4158⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4596,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5744 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u47 Z2194 47),Z6980,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R Z5095 u91 91),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u57 Z1248 57),Z6002,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2459 47),(R Z7249 u94 94),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3470⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5289,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1638 96),Z6298,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2706,(R Z7525 u94 94),Z2706,Z2706⟩,Z3776⟩,⟨⟨(R u65 Z840 65),(R Z5478 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1917 117),(R Z6562 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u128 Z2905 128),(R Z4212 u103 103)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4671,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1100,Z5814,Z1100,Z1100⟩,⟨(R Z2264 u42 42),Z7068,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3211⟩,⟨⟨(R u4 Z346 4),(R Z5144 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1316,Z6074,Z1316,Z1316⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7333 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3534⟩,⟨⟨(R u68 Z577 68),Z5310,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1712,Z6358,Z1712,Z1712⟩,⟨(R u117 Z2740 117),Z7637,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3828⟩,⟨⟨Z905,(R Z5506 u91 91),Z905,Z905⟩,⟨Z1984,Z6719,Z1984,Z1984⟩,(R u121 Z2944 121),Z4296⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4706,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1161,Z5838,Z1161,Z1161⟩,⟨Z2302,Z7126,Z2302,Z2302⟩,(R u128 Z3311 128)⟩,⟨⟨Z387,Z5176,Z387,Z387⟩,⟨Z1398,Z6142,Z1398,Z1398⟩,⟨Z2610,Z7428,Z2610,Z2610⟩,Z3593⟩,⟨⟨(R Z651 u79 79),(R Z5365 u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1805,Z6430,Z1805,Z1805⟩,⟨(R u117 Z2780 117),(R Z7703 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3876⟩,⟨⟨Z966,Z5563,Z966,Z966⟩,⟨(R u102 Z2072 102),(R (R Z6839 u31 31) u94 94),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u121 (R u106 Z2982 106) 121),(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4536 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R Z5726 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2176 106),Z6924,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z219 65),Z5080,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1207 u32 32),Z5954,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z7205 u94 94),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3384⟩,⟨⟨(R u78 Z472 78),(R Z5221 u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1498 u94 94),Z6234,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2678,Z7472,Z2678,Z2678⟩,Z3691⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z5411,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u68 Z1857 68),(R (R Z6533 u31 31) u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2843 117),Z7821,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4174⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4624,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5749 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2217,(R Z6999 u94 94),Z2217,Z2217⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z301 15),(R Z5104 u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1279 121),Z6022,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2467,(R (R Z7253 u94 94) u110 110),Z2467,Z2467⟩,Z3488⟩,⟨⟨Z546,Z5294,Z546,Z546⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z6309 u94 94),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2715,Z7567,Z2715,Z2715⟩,Z3786⟩,⟨⟨(R u65 Z854 65),(R Z5487 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1962 102),(R Z6582 u31 31),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u57 Z2922 57),Z4236⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4679,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1124 u94 94),Z5820,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u106 Z2270 106),(R Z7073 u31 31),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u4 Z353 4),Z5159,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1335 u94 94),Z6094,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2560,Z7399,Z2560,Z2560⟩,Z3546⟩,⟨⟨(R u68 Z586 68),(R Z5320 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6374,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u117 Z2745 117),(R Z7645 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3839⟩,⟨⟨Z914,(R Z5535 u103 103),Z914,Z914⟩,⟨Z2036,Z6752,Z2036,Z2036⟩,(R u57 Z2950 57),Z4306⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4718,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1169,Z5853,Z1169,Z1169⟩,⟨(R Z2346 u110 110),(R Z7139 u31 31),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3325⟩,⟨⟨(R u65 Z415 65),Z5183,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1418,Z6162,Z1418,Z1418⟩,⟨Z2635,Z7438,Z2635,Z2635⟩,Z3603⟩,⟨⟨(R u78 Z689 78),(R Z5372 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1816 u103 103),(R Z6453 u94 94),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7728 u110 110),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3881⟩,⟨⟨Z970,Z5570,Z970,Z970⟩,⟨(R u57 Z2097 57),Z6889,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z3003 57),(R Z4380 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4398,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),Z5583,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6901,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u1 Z176 1),Z4727,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1179,Z5860,Z1179,Z1179⟩,⟨(R u47 Z2403 47),Z7176,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3353⟩,⟨⟨(R u65 Z427 65),Z5192,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1436,Z6186,Z1436,Z1436⟩,⟨Z2660,(R (R Z7449 u94 94) u110 110),Z2660,Z2660⟩,Z3635⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z5395,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u4 Z1828 4),Z6470,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2807 53),(R Z7754 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4125⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4544 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1018,(R Z5734 u103 103),Z1018,Z1018⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6937 u31 31),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R u128 Z3089 128)⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z5085,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R u96 Z1219 96),Z5974,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z7228 u94 94),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3415⟩,⟨⟨(R u106 Z482 106),Z5234,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1518,Z6262,Z1518,Z1518⟩,⟨Z2690,(R Z7502 u94 94),Z2690,Z2690⟩,Z3729⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5424 u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1864 68),(R Z6542 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R Z2880 u64 64),Z4186⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4646,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,Z5793,Z1076,Z1076⟩,⟨(R Z2237 u111 111),Z7038,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z5111,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1300,Z6050,Z1300,Z1300⟩,⟨(R u128 Z2499 128),Z7272,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3498⟩,⟨⟨(R u4 Z557 4),Z5301,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6322,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u53 Z2725 53),(R Z7592 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3799⟩,⟨⟨Z885,(R Z5494 u91 91),Z885,Z885⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6638 u110 110),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u121 Z2934 121),Z4251⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4689,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1129,Z5828,Z1129,Z1129⟩,⟨(R u106 Z2281 106),Z7105,(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u68 Z371 68),Z5166,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1340 u94 94),Z6118,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2599,Z7411,Z2599,Z2599⟩,Z3574⟩,⟨⟨Z599,Z5332,Z599,Z599⟩,⟨(R u102 Z1750 102),Z6402,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u117 Z2752 117),(R Z7654 u31 31),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3861⟩,⟨⟨Z935,(R Z5540 u103 103),Z935,Z935⟩,⟨(R Z2053 u38 38),(R Z6797 u31 31),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u121 (R u106 Z2975 106) 121),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4414,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R Z5717 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2123 121),Z6906,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z202 65),Z5064,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1186,Z5866,Z1186,Z1186⟩,⟨(R u47 Z2407 47),Z7182,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3372⟩,⟨⟨Z436,Z5202,Z436,Z436⟩,⟨(R Z1470 u31 31),(R Z6196 u94 94),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2667,(R Z7456 u31 31),Z2667,Z2667⟩,Z3642⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z5403,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u4 Z1836 4),(R Z6493 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2818 53),(R Z7785 u31 31),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4590,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z5738 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6973 u31 31),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3094⟩,⟨⟨(R u102 Z264 102),(R (R Z5091 u91 91) u103 103),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1235,(R Z5989 u94 94),Z1235,Z1235⟩,⟨(R u47 Z2455 47),(R Z7239 u31 31),(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3422⟩,⟨⟨(R u15 Z512 15),Z5282,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1583 96),(R Z6278 u110 110),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2699,Z7516,Z2699,Z2699⟩,Z3746⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5460 u91 91) u103 103),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z6553 u94 94) u110 110),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u128 Z2902 128),(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4659,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z5805,Z1093,Z1093⟩,⟨(R Z2241 u111 111),(R Z7044 u31 31),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z340 4),(R Z5140 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1311,(R Z6062 u94 94),Z1311,Z1311⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7295,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3506⟩,⟨⟨(R u4 Z564 4),Z5306,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1698 65),Z6342,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),Z7616,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3823⟩,⟨⟨Z897,(R Z5500 u91 91),Z897,Z897⟩,⟨(R (R u102 Z1976 102) u110 110),Z6666,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u121 Z2939 121),(R Z4272 u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4702,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1154 u31 31),Z5834,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2295,(R Z7114 u110 110),Z2295,Z2295⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u68 Z378 68),Z5171,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1367 u31 31),(R Z6130 u94 94),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2607,Z7423,Z2607,Z2607⟩,Z3586⟩,⟨⟨(R u78 Z633 78),Z5337,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1788,(R Z6414 u31 31),Z1788,Z1788⟩,⟨(R u53 Z2758 53),(R (R Z7693 u94 94) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3873⟩,⟨⟨Z942,Z5559,Z942,Z942⟩,⟨(R u102 Z2068 102),(R Z6820 u31 31),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u121 Z2979 121),(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4524 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z5723 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2164 106),Z6917,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3072⟩,⟨⟨(R u65 Z213 65),Z5074,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1198,Z5871,Z1198,Z1198⟩,⟨(R u47 (R u15 Z2411 15) 47),(R Z7193 u31 31),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3378⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z5208 u91 91),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1495 u94 94),Z6214,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2672,Z7466,Z2672,Z2672⟩,Z3649⟩,⟨⟨(R u15 Z716 15),Z5407,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1851 68),Z6510,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2822 53),Z7806,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4165⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4618,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5745 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u47 Z2196 47),(R Z6983 u31 31),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3098⟩,⟨⟨Z281,(R Z5096 u91 91),Z281,Z281⟩,⟨(R u121 Z1268 121),Z6006,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 Z2461 47),(R Z7250 u94 94),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3471⟩,⟨⟨(R Z543 u91 91),Z5290,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6301,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2707,(R (R Z7527 u94 94) u110 110),Z2707,Z2707⟩,Z3778⟩,⟨⟨(R u65 Z843 65),(R Z5482 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1951 102),(R Z6570 u31 31),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2908,Z4222⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4672,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1101,Z5815,Z1101,Z1101⟩,⟨(R Z2266 u42 42),Z7070,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u4 Z347 4),(R Z5145 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,Z6078,Z1328,Z1328⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7337,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3536⟩,⟨⟨(R u68 Z580 68),Z5311,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1715,(R Z6361 u94 94),Z1715,Z1715⟩,⟨(R u117 Z2741 117),Z7641,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3829⟩,⟨⟨Z908,(R Z5507 u91 91),Z908,Z908⟩,⟨(R u47 Z1986 47),(R Z6722 u31 31),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u121 Z2945 121),Z4298⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4707,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1163,Z5839,Z1163,Z1163⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7128 u31 31) u94 94),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3317⟩,⟨⟨(R u1 Z389 1),Z5179,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1403,Z6146,Z1403,Z1403⟩,⟨Z2611,Z7432,Z2611,Z2611⟩,Z3594⟩,⟨⟨(R u78 Z679 78),(R Z5366 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1813 u103 103),(R Z6434 u110 110),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7712,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3877⟩,⟨⟨(R Z967 u91 91),Z5564,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2081 u103 103),(R Z6842 u94 94),(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z2999,(R Z4366 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4538 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z5728 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2177 106),Z6933,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u128 Z3084 128)⟩,⟨⟨Z225,Z5081,Z225,Z225⟩,⟨(R Z1208 u32 32),Z5958,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u47 Z2415 47),(R Z7206 u31 31),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3385⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z5224 u103 103),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1499,Z6238,Z1499,Z1499⟩,⟨Z2680,Z7474,Z2680,Z2680⟩,Z3694⟩,⟨⟨Z758,Z5412,Z758,Z758⟩,⟨(R u68 Z1859 68),(R (R Z6534 u31 31) u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2845 117),(R Z7838 u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4175⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4632,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5750 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2223,(R Z7001 u31 31),Z2223,Z2223⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z304,Z5106,Z304,Z304⟩,⟨(R u121 Z1280 121),Z6030,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2469,(R Z7255 u94 94),Z2469,Z2469⟩,Z3489⟩,⟨⟨(R u4 Z548 4),Z5297,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1649 96),(R Z6310 u94 94),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2716,(R Z7568 u94 94),Z2716,Z2716⟩,Z3793⟩,⟨⟨Z859,(R Z5488 u91 91),Z859,Z859⟩,⟨(R u102 Z1963 102),(R Z6594 u31 31),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u57 Z2929 57),Z4238⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4682,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1125,Z5821,Z1125,Z1125⟩,⟨(R u106 Z2271 106),Z7076,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u68 Z361 68),Z5161,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1336 u94 94),Z6102,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2576,Z7400,Z2576,Z2576⟩,Z3547⟩,⟨⟨(R u68 Z587 68),(R Z5325 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1738 u38 38) u42 42),Z6378,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u117 Z2747 117),(R Z7646 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3854⟩,⟨⟨Z915,(R Z5536 u103 103),Z915,Z915⟩,⟨Z2038,(R Z6754 u94 94),Z2038,Z2038⟩,(R u57 Z2951 57),Z4308⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4720,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1172,Z5854,Z1172,Z1172⟩,⟨Z2351,(R Z7143 u31 31),Z2351,Z2351⟩,Z3331⟩,⟨⟨(R u65 Z418 65),Z5186,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1420 u32 32),Z6170,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2645,Z7442,Z2645,Z2645⟩,Z3613⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5388,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1818,(R Z6454 u94 94),Z1818,Z1818⟩,⟨(R u117 Z2786 117),(R (R Z7734 u31 31) u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3882⟩,⟨⟨(R u4 Z973 4),Z5571,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2099 57),(R Z6892 u31 31),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3011 57),Z4388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22652 ok22652)
