import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s39305 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3178789) (lf 8117504218126684389388) (lf 548869)) (node (lf 8412526040113757855876) (lf 1026922976333217797) (lf 7305631313796454940698) (lf 8412526040113757855876)) (node (lf 7047159881) (lf 1117015860944044078) (lf 7047159881) (lf 7047159881)) (node (lf 9003074085041039229092) (lf 8486529217773582450784) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1646761) (lf 3539277) (lf 7674593210272011567118) (lf 1646761)) (node (lf 15906218149) (lf 1035945568885194757) (lf 7305766425083811184672) (lf 15906218149)) (node (lf 53331750412361) (lf 9298194940028278063156) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958059) (lf 936830094608564244) (lf 1958059) (lf 1958059))) (node (node (lf 10403111059) (lf 3219847) (lf 7010483405318030360596) (lf 10403111059)) (node (lf 34638441930775) (lf 810742496161595436) (lf 8117396151526836600880) (lf 34638441930775)) (node (lf 135804250415303) (lf 963872580610670650) (lf 135804250415303) (lf 135804250415303)) (node (lf 974899) (lf 1022424879364341808) (lf 974899) (lf 974899))) (node (node (lf 6241394709) (lf 136348368306222) (lf 8559982887014198624278) (lf 6241394709)) (node (lf 4228309039) (lf 8855473077860397006892) (lf 8560262136579375169606) (lf 4228309039)) (node (lf 138553499295948) (lf 8855473095452583051340) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641238713) (lf 7969660049559096819724) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1204363) (lf 3506479) (lf 7969660050658608447502) (lf 1204363)) (node (lf 1384489) (lf 963882479503720524) (lf 7010591495007622332442) (lf 1384489)) (node (lf 1679563) (lf 8264961099116549947444) (lf 1679563) (lf 1679563)) (node (lf 9076843046387410583718) (lf 9298240003512342544486) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155085) (lf 3408215) (lf 7231979438893234110478) (lf 1155085)) (node (lf 62125695688749) (lf 1080987064797626464) (lf 7969930276531855818784) (lf 62125695688749)) (node (lf 132506252353681) (lf 7896125297933001785398) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177957) (lf 990874388038123542) (lf 16175177957) (lf 16175177957))) (node (node (lf 98966248267908) (lf 94566925844524) (lf 7231871355800711905300) (lf 98966248267908)) (node (lf 135802505322647) (lf 8855256905078282829868) (lf 8560262124484747264048) (lf 135802505322647)) (node (lf 66526963769431) (lf 8486466146488078221370) (lf 66526963769431) (lf 66526963769431)) (node (lf 1108019663920054450) (lf 1022425980218163268) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6375858209) (lf 1026919680013271092) (lf 6494001593950499291158) (lf 6375858209)) (node (lf 1597507) (lf 100060793061422) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 1080987063388209230) (lf 6510338081) (lf 6510338081)) (node (lf 139104597410012) (lf 6789095450437302304780) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 188423) (lf 3473719) (lf 8559964868217642598414) (lf 188423)) (node (lf 12416524453) (lf 123154362794062) (lf 8191345245313766752282) (lf 12416524453)) (node (lf 100344827939109294114897932) (lf 918833285265195060) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803303) (lf 1022435872064864268) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 79174434898054) (lf 3424613) (lf 7969930266636251168782) (lf 79174434898054)) (node (lf 3691421747) (lf 1135032459349426276) (lf 8560118002699601379364) (lf 3691421747)) (node (lf 46734814781461) (lf 1116992771199762486) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449927727) (lf 1044959918455324698) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893719) (lf 1035922481221517356) (lf 7305766418486741418004) (lf 5972893719)) (node (lf 12416639129) (lf 8855355984270085161004) (lf 8117540271112959230008) (lf 12416639129)) (node (lf 1117015867454570648) (lf 9150666026733141884986) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980549813) (lf 1044959922079203408) (lf 16980549813) (lf 16980549813))) (node (node (lf 270361) (lf 963870384741597238) (lf 7969822184643240591382) (lf 270361)) (node (lf 97926681079912863791333380) (lf 1080966172666970158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179297) (lf 1117010363385823316) (lf 123710025179297) (lf 123710025179297)) (node (lf 1729450434685173856) (lf 8117288045344570212364) (lf 1729450434685173856) (lf 1729450434685173856)))) (node (node (node (lf 598057) (lf 3195205) (lf 7010483402019495477262) (lf 598057)) (node (lf 1417261) (lf 123154228576340) (lf 8560036935707285307424) (lf 1417261)) (node (lf 8707854109071898132620) (lf 1035926877187506228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579047833768) (lf 936826796073680910) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11879456911) (lf 3285391) (lf 8191029990041315360788) (lf 11879456911)) (node (lf 31339638464533) (lf 1135043454465704056) (lf 7231952430489609371686) (lf 31339638464533)) (node (lf 65426915254343) (lf 8855473083357955145782) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507057856721) (lf 1022418281489170468) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14564139161) (lf 9060335662) (lf 8560226080294565445652) (lf 14564139161)) (node (lf 12550758555) (lf 1116987273641623596) (lf 8560289153779092930622) (lf 12550758555)) (node (lf 122059885199514) (lf 1117004865827668044) (lf 122059885199514) (lf 122059885199514)) (node (lf 2023607) (lf 7674485122781442850828) (lf 2023607) (lf 2023607))) (node (node (lf 1351717) (lf 1135007170716205110) (lf 8191246163922941165590) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 136347495546926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876195) (lf 1135043453861691476) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 8560081960708442816524) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 8191345237617185357836) (lf 286731)) (node (lf 56628540203047) (lf 1035930177937129530) (lf 8191075029336124031002) (lf 56628540203047)) (node (lf 15638012103) (lf 1135032458745249838) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 8855473106447699329120) (lf 1892455) (lf 1892455))) (node (node (lf 1812045835) (lf 3457359) (lf 7010555459613533536270) (lf 1812045835)) (node (lf 26941189349415) (lf 1080981567239487574) (lf 8191210140623480274976) (lf 26941189349415)) (node (lf 101553901350691461298487368) (lf 7527109351664846848054) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1071986468854513834) (lf 1022401787874983958) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 14161240211) (lf 3441021) (lf 7969714097152671875092) (lf 14161240211)) (node (lf 34638307581975) (lf 8486313016404165951532) (lf 8191210149419573297200) (lf 34638307581975)) (node (lf 122609976533143) (lf 1080966172667134010) (lf 122609976533143) (lf 122609976533143)) (node (lf 679987) (lf 1022438073504071728) (lf 679987) (lf 679987))) (node (node (lf 1279072873855795212) (lf 837768495663366196) (lf 7010483406417541988374) (lf 1279072873855795212)) (node (lf 12819325111) (lf 837768490630152238) (lf 8191327260602071187536) (lf 12819325111)) (node (lf 6510338127) (lf 9298239989218691383372) (lf 6510338127) (lf 6510338127)) (node (lf 1121531563521933496) (lf 5682272791614206427148) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1597587) (lf 3260721) (lf 5682272792713718054926) (lf 1597587)) (node (lf 7046766631) (lf 1035940071326973957) (lf 7305766421785276301338) (lf 7046766631)) (node (lf 1679437) (lf 9150404814656219037748) (lf 1679437) (lf 1679437)) (node (lf 66527500755045) (lf 1022398488668962828) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 3539287) (lf 8117423154432903200782) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 1117015861950873696) (lf 8117540257918819696672) (lf 11215841098488869093392)) (node (lf 1080987069898653840) (lf 8855355989767643299894) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16980484325) (lf 1044959918186889238) (lf 16980484325) (lf 16980484325))) (node (node (lf 5838921751) (lf 918828887084204037) (lf 7010555462912068419604) (lf 5838921751)) (node (lf 9076626847213796245654) (lf 837764094328520748) (lf 7969849224932702535736) (lf 9076626847213796245654)) (node (lf 103972048106303450790821912) (lf 8412724206189379584058) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121131093) (lf 1022439174357893188) (lf 8121131093) (lf 8121131093))) (node (node (lf 4228079631) (lf 1116991672695062580) (lf 7674593214670058078230) (lf 4228079631)) (node (lf 14161584323) (lf 1026920777309929518) (lf 14161584323) (lf 14161584323)) (node (lf 6510321745) (lf 1117018059967332430) (lf 6510321745) (lf 6510321745)) (node (lf 16510730462) (lf 7969687071156861091852) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 1237127) (lf 3211577) (lf 6789095451536813932558) (lf 1237127)) (node (lf 15637881001) (lf 126452763508814) (lf 6493992592248802672672) (lf 15637881001)) (node (lf 121509793849485) (lf 8412634130898297126964) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835915945) (lf 1022399588314824718) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1140973581) (lf 3359079) (lf 8191327224318187470862) (lf 1140973581)) (node (lf 12550840499) (lf 1117019159478976517) (lf 7674737337554715590692) (lf 12550840499)) (node (lf 51132995510293) (lf 8855401025763917086774) (lf 51132995510293) (lf 51132995510293)) (node (lf 1958119) (lf 1022418281220735008) (lf 1958119) (lf 1958119))) (node (node (lf 3825475609) (lf 1135001673023848492) (lf 8191210134026410508308) (lf 3825475609)) (node (lf 136901614280857) (lf 963864884029276204) (lf 8117450202418946539582) (lf 136901614280857)) (node (lf 14967087315) (lf 963882476215320652) (lf 14967087315) (lf 14967087315)) (node (lf 8121147495) (lf 1044953867785887832) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100813465) (lf 1026920779524898870) (lf 7305766419586253045782) (lf 15100813465)) (node (lf 125907840344261) (lf 112155823800366) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890896033) (lf 1080987063388209236) (lf 123709890896033) (lf 123709890896033)) (node (lf 3449251) (lf 7231862344203410636812) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1253511) (lf 3342661) (lf 7969714093854136991758) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 125353251864660) (lf 7305703374689027883040) (lf 90673421184014633310388236)) (node (lf 44535523106831) (lf 8855401024664405458996) (lf 44535523106831) (lf 44535523106831)) (node (lf 893003) (lf 1044959917650018318) (lf 893003) (lf 893003))) (node (node (lf 14026940557) (lf 3359091) (lf 6789095454835348815892) (lf 14026940557)) (node (lf 11363716796102272647188) (lf 94563234857004) (lf 8560118003799113007142) (lf 11363716796102272647188)) (node (lf 52232641372183) (lf 9298239977124063477814) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367919587536) (lf 1022438072698765348) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3959644179) (lf 117656670355502) (lf 8560280123490093989908) (lf 3959644179)) (node (lf 1532085) (lf 8855401020266358947884) (lf 8191291225207982391364) (lf 1532085)) (node (lf 6510321749) (lf 8486466156383682871372) (lf 6510321749) (lf 6510321749)) (node (lf 2039929) (lf 8559928838321111941132) (lf 2039929) (lf 2039929))) (node (node (lf 88255274378863047984037892) (lf 102259816349701) (lf 8560226081394077073430) (lf 88255274378863047984037892)) (node (lf 1035945575462789254) (lf 125351037141038) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1876069) (lf 9150593984532266614870) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 8117396131735627300876) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 5682263785514463297550) (lf 1138821)) (node (lf 100616656707747) (lf 1116994971095728186) (lf 6789149501329412243482) (lf 100616656707747)) (node (lf 14564335817) (lf 1117024657037197358) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563297027211302) (lf 9298240000213807661152) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476770955) (lf 3342673) (lf 8117360104038119899150) (lf 11476770955)) (node (lf 34637904994319) (lf 1117010364392734806) (lf 8117450185926272122912) (lf 34637904994319)) (node (lf 101553901350691461298454544) (lf 8264979114614571089974) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194637) (lf 1022413882503069718) (lf 7584194637) (lf 7584194637))) (node (node (lf 3556974613) (lf 3383707) (lf 6125057704176870785044) (lf 3556974613)) (node (lf 93696104730988573316399126) (lf 6863008545114027376684) (lf 8191237171017337569328) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 1008908577555513402) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007251) (lf 1022425979412856888) (lf 2007251) (lf 2007251))) (node (node (lf 2214813711) (lf 98964972617780) (lf 7969714098252183502870) (lf 2214813711)) (node (lf 12819308721) (lf 1008905279020367918) (lf 8191345279398627213400) (lf 12819308721)) (node (lf 15101321431) (lf 131948912214094) (lf 15101321431) (lf 15101321431)) (node (lf 1121530463204868280) (lf 7231799293808627335180) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 172037) (lf 3391797) (lf 6789077437138304417806) (lf 172037)) (node (lf 3825606697) (lf 1117004865827602437) (lf 8191210137324945391642) (lf 3825606697)) (node (lf 44535388872717) (lf 837768492375031860) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243881) (lf 1022407284762116108) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7527046280383705464964) (lf 3293529) (lf 7674728318260832927758) (lf 7527046280383705464964)) (node (lf 132503030833321) (lf 1035953265466703877) (lf 8560280130087163756576) (lf 132503030833321)) (node (lf 5839167571) (lf 1080963973643878454) (lf 5839167571) (lf 5839167571)) (node (lf 16980484269) (lf 1022413882771505178) (lf 16980484269) (lf 16980484269))) (node (node (lf 963853893275631750) (lf 94563637493765) (lf 8560081965106489327636) (lf 963853893275631750)) (node (lf 31339772813337) (lf 8486340038001930223660) (lf 7674728341350577111096) (lf 31339772813337)) (node (lf 136904298930391) (lf 9298167921729048674362) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389566517) (lf 1022435875957178438) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375530511) (lf 837769595309211702) (lf 8560036930209727168534) (lf 6375530511)) (node (lf 1613893) (lf 1135007169977434158) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 1135033558256894030) (lf 53332287299617) (lf 53332287299617)) (node (lf 135255903944894) (lf 6125039685380314759180) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 139269) (lf 3359035) (lf 7674539167076483022862) (lf 139269)) (node (lf 3959791659) (lf 136347495546885) (lf 7305649331493499338784) (lf 3959791659)) (node (lf 130306960662733) (lf 1008905279020580916) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835899593) (lf 1022408384407977998) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214731789) (lf 3506535) (lf 8560289127390813863950) (lf 2214731789)) (node (lf 12282388643) (lf 1135033558995271782) (lf 8560289139485441769508) (lf 12282388643)) (node (lf 102762974726248130400632852) (lf 8486511180285328752694) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584161873) (lf 1022431475360464928) (lf 7584161873) (lf 7584161873))) (node (node (lf 10805780631) (lf 100064484048942) (lf 8117450179329202356244) (lf 10805780631)) (node (lf 1531963) (lf 1080958476085739564) (lf 8560181067388035842110) (lf 1531963)) (node (lf 14832722075) (lf 1080976068271784012) (lf 14832722075) (lf 14832722075)) (node (lf 7986798647) (lf 5460875833932270125068) (lf 7986798647) (lf 7986798647))) (node (node (lf 2617548835) (lf 1080963975053443126) (lf 8191210135125922136086) (lf 2617548835)) (node (lf 1026932878448541828) (lf 1035940071326973998) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013431976714764448) (lf 1080989262411497556) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3383707) (lf 6494001588452941152268) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253509) (lf 3260743) (lf 6125057700878335901710) (lf 1253509)) (node (lf 11611234469) (lf 131950321729620) (lf 8560081971703559094304) (lf 11611234469)) (node (lf 100949364644900102929465414) (lf 8486511179185817124916) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 614443) (lf 1022407285298987028) (lf 614443) (lf 614443))) (node (node (lf 7674638256168252850316) (lf 3506547) (lf 7969687075554907602964) (lf 7674638256168252850316)) (node (lf 12416622741) (lf 1026915279751725100) (lf 8191210143922015158310) (lf 12416622741)) (node (lf 103367511432038939215052822) (lf 7896125300132025040954) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1085498367650955440) (lf 1022421580158320678) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 102264984453258) (lf 125351036829701) (lf 6789095455934860443670) (lf 102264984453258)) (node (lf 1482925) (lf 8486511174787770613804) (lf 8560262135479863541828) (lf 1482925)) (node (lf 68725718556749) (lf 8486511192379956658252) (lf 68725718556749) (lf 68725718556749)) (node (lf 8121032793) (lf 6051198665889813790732) (lf 8121032793) (lf 8121032793))) (node (node (lf 125905692565667) (lf 102263507550266) (lf 8191345243114743496726) (lf 125905692565667)) (node (lf 5436416071) (lf 1008923970718318638) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076771388835266596) (lf 9150611998930776129622) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473693) (lf 8117423153333391573004) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 6493920524759159963662) (lf 1138823)) (node (lf 1035920284480454790) (lf 112159112151116) (lf 7674638252865355120666) (lf 1035920284480454790)) (node (lf 5302231115) (lf 7527091336166825705524) (lf 5302231115) (lf 5302231115)) (node (lf 131407143297191) (lf 9150666049822886068324) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624270987) (lf 3473749) (lf 7305739393590442262542) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 1026943869269082208) (lf 7969885240535582031904) (lf 91277957943850287122169870)) (node (lf 132506252353741) (lf 9150422830154240180278) (lf 132506252353741) (lf 132506252353741)) (node (lf 7315693613) (lf 1022425977131155478) (lf 7315693613) (lf 7315693613))) (node (node (lf 810731505810817156) (lf 3309953) (lf 8560027921910960783380) (lf 810731505810817156)) (node (lf 135802102669463) (lf 7896026213243641315372) (lf 8560181059691454447664) (lf 135802102669463)) (node (lf 1777753) (lf 1116994970223018042) (lf 1777753) (lf 1777753)) (node (lf 2023603) (lf 1044959920468590648) (lf 2023603) (lf 2023603))) (node (node (lf 4228128791) (lf 963869285229969460) (lf 6125057705276382412822) (lf 4228128791)) (node (lf 1515681) (lf 1116991671687872558) (lf 1515681) (lf 1515681)) (node (lf 53332690018385) (lf 1080981565829988430) (lf 53332690018385) (lf 53332690018385)) (node (lf 14020088513050675347548) (lf 8559964867118130970636) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1220741) (lf 3522869) (lf 7674521152677973508110) (lf 1220741)) (node (lf 11879653543) (lf 8926167118) (lf 8117504225823265783834) (lf 11879653543)) (node (lf 100344827939109294114947140) (lf 8486340042399976734772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227497) (lf 1022424876948422668) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3154255887) (lf 3490145) (lf 7969885230639977381902) (lf 3154255887)) (node (lf 16174686377) (lf 1080989263820882020) (lf 7231871364596804927524) (lf 16174686377)) (node (lf 14430134419) (lf 1008906378532257846) (lf 14430134419) (lf 14430134419)) (node (lf 7584211047) (lf 1022431474957811738) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253401) (lf 1008900883457245228) (lf 7969822183543728963604) (lf 1253401)) (node (lf 11511308765289616048152) (lf 918828887218683948) (lf 7969885253729721565240) (lf 11511308765289616048152)) (node (lf 136904298930377) (lf 9298185936127558189114) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980582645) (lf 1044943973456347206) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613844508686) (lf 100061195714565) (lf 8560081966206000955414) (lf 10551960982613844508686)) (node (lf 55530505183301) (lf 963872580610506798) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212121) (lf 1008923970718318676) (lf 123710025212121) (lf 123710025212121)) (node (lf 8121098337) (lf 7231844329804901122060) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 204817) (lf 3506491) (lf 8559982882616152113166) (lf 204817)) (node (lf 11611234443) (lf 138547391594574) (lf 6789149504627947126816) (lf 11611234443)) (node (lf 130306960629901) (lf 1116991671688085556) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150666052579048063176) (lf 1022424877082640398) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5436088337) (lf 3391851) (lf 7010438369321756573716) (lf 5436088337)) (node (lf 6863008549520194945170) (lf 1117024658043895920) (lf 8117360117232259432486) (lf 6863008549520194945170)) (node (lf 1761367) (lf 8486529194683838267446) (lf 1761367) (lf 1761367)) (node (lf 111225344864161882050265136) (lf 1044959918857977888) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12416393365) (lf 112155286683653) (lf 8191246162823429537812) (lf 12416393365)) (node (lf 11585104749883086422042) (lf 1008900880974118956) (lf 8560226103384309628990) (lf 11585104749883086422042)) (node (lf 122060556353738) (lf 1008918473160163404) (lf 122060556353738) (lf 122060556353738)) (node (lf 16712130775) (lf 6124958620587021942796) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476983971) (lf 1116992772072472630) (lf 8191237156723686408214) (lf 11476983971)) (node (lf 56630151028807) (lf 5637783598) (lf 56630151028807) (lf 56630151028807)) (node (lf 827491) (lf 1117019159478976596) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 8560036924712169029644) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384593) (lf 3391821) (lf 8191093037137563779086) (lf 1384593)) (node (lf 97318390243469) (lf 138547391594580) (lf 8117396142730743578656) (lf 97318390243469)) (node (lf 100949364644899552838074382) (lf 8855464075059188760628) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941707) (lf 1022424877485293588) (lf 1941707) (lf 1941707))) (node (node (lf 10134659219) (lf 3449251) (lf 6051252713483388846100) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 1135001672419229740) (lf 8560262118987189125158) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 8855355991966666555450) (lf 119311441748119) (lf 119311441748119)) (node (lf 958547) (lf 1022438072832983078) (lf 958547) (lf 958547))) (node (node (lf 1812111373) (lf 131948911902725) (lf 7674539171474529533974) (lf 1812111373)) (node (lf 1564735) (lf 8486529189186280128556) (lf 8191291226307494019142) (lf 1564735)) (node (lf 15101305037) (lf 8486529206778466173004) (lf 15101305037) (lf 15101305037)) (node (lf 113643491687329514818043960) (lf 7010429357724455305228) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6641602578041397330052) (lf 963872583899070522) (lf 6493974574551758274586) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 1135024762163740718) (lf 5973286981) (lf 5973286981)) (node (lf 134705812644005) (lf 9298194958719975735382) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440927) (lf 7674737324360576057356) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 286727) (lf 3195173) (lf 8560226075896518934540) (lf 286727)) (node (lf 1368103) (lf 1026922978548154426) (lf 7674566195271317061658) (lf 1368103)) (node (lf 13490512069) (lf 1135030259721961518) (lf 13490512069) (lf 13490512069)) (node (lf 8707908163813707907236) (lf 8855464099248444571744) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7379454317793767374980) (lf 3359055) (lf 8117315068041846112270) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 1035945570965700694) (lf 7674701306558673305632) (lf 130303739076749)) (node (lf 62128917192783) (lf 9150666023434607001652) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859787) (lf 1022435872601735188) (lf 1859787) (lf 1859787))) (node (node (lf 12013723795) (lf 3375485) (lf 7231844334202947633172) (lf 12013723795)) (node (lf 31339772698647) (lf 810742496564248620) (lf 8560118009296671146032) (lf 31339772698647)) (node (lf 119311441649815) (lf 1008908577555464250) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007715) (lf 936845486160740400) (lf 1007715) (lf 1007715))) (node (node (lf 6241394701) (lf 138546786975749) (lf 6125039690877872898070) (lf 6241394701)) (node (lf 12819325111) (lf 9298194935630231552044) (lf 8191345269503022563398) (lf 12819325111)) (node (lf 1826911) (lf 9150621000632472748108) (lf 1826911) (lf 1826911)) (node (lf 136905641107641) (lf 8117234002149041668108) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1335435) (lf 3522863) (lf 8117234003248553295886) (lf 1335435)) (node (lf 2751782949) (lf 1008918475643289676) (lf 7969822186842263846938) (lf 2751782949)) (node (lf 13758980235) (lf 8412535051706494795828) (lf 13758980235) (lf 13758980235)) (node (lf 9076870067985174806694) (lf 9298276032309361573990) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5167489035) (lf 3424599) (lf 7305766415188206534670) (lf 5167489035)) (node (lf 62125695688745) (lf 1117015860944044037) (lf 8117504229121800667168) (lf 62125695688745)) (node (lf 1080987069898653896) (lf 8265060179407863906358) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16980517101) (lf 1022438071759241238) (lf 16980517101) (lf 16980517101))) (node (node (lf 1237015) (lf 810742499852582956) (lf 7305658332095684329492) (lf 1237015)) (node (lf 7010591510958326464662) (lf 9297978762848117375020) (lf 8560280138883256778800) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 8855401027962940342330) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007157) (lf 1022431477776384068) (lf 2007157) (lf 2007157))) (node (node (lf 1812127759) (lf 1035926879268028468) (lf 6789149499130388987926) (lf 1812127759)) (node (lf 4765294659) (lf 100061195714606) (lf 4765294659) (lf 4765294659)) (node (lf 53332555800657) (lf 1117015860944044110) (lf 53332555800657) (lf 53332555800657)) (node (lf 16577847519) (lf 7010456379322219577356) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 319495) (lf 3506487) (lf 5903651735997144842254) (lf 319495)) (node (lf 15637749925) (lf 125351037091845) (lf 8560280126788628873242) (lf 15637749925)) (node (lf 114912724082885) (lf 918833285667848244) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404873) (lf 1022438071088152588) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9664848006) (lf 3457381) (lf 8191291195521168441358) (lf 9664848006)) (node (lf 3959857203) (lf 1080990361923141637) (lf 8191210142822503530532) (lf 3959857203)) (node (lf 51133264076869) (lf 1135007169977679926) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449731119) (lf 1022407286104293408) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214797333) (lf 1080958477495304236) (lf 7674701299961603538964) (lf 2214797333)) (node (lf 16711622839) (lf 9150503889449974857772) (lf 8560280143281303289912) (lf 16711622839)) (node (lf 1117012018962432152) (lf 9298239979323086733370) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16443547829) (lf 990910671921840216) (lf 16443547829) (lf 16443547829))) (node (node (lf 270353) (lf 1008906381015384118) (lf 8117396137233185439766) (lf 270353)) (node (lf 97926681115941660810297348) (lf 1116994970222805038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025113761) (lf 1135024762163740756) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162371) (lf 8191075021639542636556) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869320014184452) (lf 3227973) (lf 7231844330904412749838) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 123151745449991) (lf 6789194540624220913696) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1080962874132299828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052578913616040) (lf 1022435872199081998) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14026940559) (lf 3408241) (lf 5903651739295679725588) (lf 14026940559)) (node (lf 64324987297813) (lf 810742494416715820) (lf 7674674288259443916838) (lf 64324987297813)) (node (lf 48934106488855) (lf 9150620988537844842550) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856689) (lf 1022424878559035428) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822190145161576596) (lf 5637521413) (lf 8117540251321749930004) (lf 7969822190145161576596)) (node (lf 105015911276699) (lf 8265105209906579554348) (lf 7674737355146901635140) (lf 105015911276699)) (node (lf 1810525) (lf 1135019264605585484) (lf 1810525) (lf 1810525)) (node (lf 16577781975) (lf 7969633027961332547596) (lf 16577781975) (lf 16577781975))) (node (node (lf 55528894275619) (lf 918836583665713157) (lf 8560181045397803286550) (lf 55528894275619)) (node (lf 963880284776317062) (lf 138546787237934) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892579) (lf 8412724221582542372950) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 7010591487311040937996) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286739) (lf 3211559) (lf 8560280119092047478796) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1080966174076698682) (lf 8560009910810986151962) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 1080990361923141678) (lf 14027399365) (lf 14027399365)) (node (lf 57731273252903) (lf 9150621011627589025888) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812062219) (lf 3490127) (lf 7231916388498450808846) (lf 1812062219)) (node (lf 26941189349391) (lf 1080981567373705302) (lf 8560145022098342395936) (lf 26941189349391)) (node (lf 101553310987325458780586000) (lf 837769591484006454) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941613) (lf 1022405086409916438) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 8117288049742616723476) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 8855247897879028072492) (lf 8560145030894435418160) (lf 93696104730989123407855654)) (node (lf 135804653068439) (lf 1116994970222968890) (lf 135804653068439) (lf 135804653068439)) (node (lf 111830139851395718072385586) (lf 1044959919931719728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1279072873453092876) (lf 918833285130780677) (lf 7231844335302459260950) (lf 1279072873453092876)) (node (lf 1564857) (lf 918833285130780718) (lf 8560262142076933308496) (lf 1564857)) (node (lf 6376054863) (lf 9298276018015710412876) (lf 6376054863) (lf 6376054863)) (node (lf 1121531563521802424) (lf 5903633720499123699724) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1597603) (lf 3309873) (lf 5903633721598635327502) (lf 1597603)) (node (lf 3288670245) (lf 1035940073407561804) (lf 7674701303260138422298) (lf 3288670245)) (node (lf 51132458688581) (lf 9297978767246163886132) (lf 51132458688581) (lf 51132458688581)) (node (lf 57731273498665) (lf 1022399588180606988) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112711552835723) (lf 3178841) (lf 8191210130727875624974) (lf 112711552835723)) (node (lf 11216124826914795094032) (lf 1135030259721961477) (lf 8191327234213792120864) (lf 11216124826914795094032)) (node (lf 1080987069898621072) (lf 9298077847537477845046) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 15906676941) (lf 1022405086678351898) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546404981246148614) (lf 918828890909671468) (lf 7305703368091958116372) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 7896044227642150830124) (lf 8117423177522647384120) (lf 9076653869361651826838)) (node (lf 103972048137830297584074776) (lf 8486511182484352008250) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131061) (lf 1044959921273897028) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375563279) (lf 1135006070465789957) (lf 7969741119849947774998) (lf 6375563279)) (node (lf 13624729795) (lf 1035927976698888238) (lf 13624729795) (lf 13624729795)) (node (lf 53332555735073) (lf 1135032458745249870) (lf 53332555735073) (lf 53332555735073)) (node (lf 16510730430) (lf 8117261023746805940236) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1368199) (lf 3227961) (lf 7010456380421731205134) (lf 1368199)) (node (lf 8560118009301034123428) (lf 131948912164869) (lf 6789140497428692369440) (lf 8560118009301034123428)) (node (lf 121510062301381) (lf 8486421107193269551156) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803301) (lf 1022401787338113038) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2214731791) (lf 3408231) (lf 8560262105793049591822) (lf 2214731791)) (node (lf 12148170915) (lf 1117019160351539302) (lf 8117504231320823922724) (lf 12148170915)) (node (lf 64327135043605) (lf 9150548930943806783542) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 1022421579755667488) (lf 1974385) (lf 1974385))) (node (node (lf 5972959257) (lf 98959536537605) (lf 7305793440084505690132) (lf 5972959257)) (node (lf 16711622825) (lf 1008900880974069804) (lf 7674737351848366751806) (lf 16711622825)) (node (lf 14967087307) (lf 1008918473160114252) (lf 14967087307) (lf 14967087307)) (node (lf 8121147479) (lf 1044959922616074328) (lf 8121147479) (lf 8121147479))) (node (node (lf 15100813457) (lf 1035927976698888197) (lf 7674701301061115166742) (lf 15100813457)) (node (lf 918844288368394372) (lf 963882476215304238) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709622460577) (lf 1117015860944044116) (lf 123709622460577) (lf 123709622460577)) (node (lf 3482023) (lf 7674584201973245181964) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1384583) (lf 3162439) (lf 8117288046444081840142) (lf 1384583)) (node (lf 11068532859376786292748) (lf 126450682986501) (lf 7674638256163890004000) (lf 11068532859376786292748)) (node (lf 52232238784527) (lf 9150548929844295155764) (lf 52232238784527) (lf 52232238784527)) (node (lf 892971) (lf 1022399588717477908) (lf 892971) (lf 892971))) (node (node (lf 11879587985) (lf 3391859) (lf 7010456383720266088468) (lf 11879587985)) (node (lf 12148170917) (lf 94563637510188) (lf 7674701309857208188966) (lf 12148170917)) (node (lf 103367511432038939215151174) (lf 9298276005921082507318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587504) (lf 1044959919126413348) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3959644171) (lf 117656804573230) (lf 5903651740395191353366) (lf 3959644171)) (node (lf 1532077) (lf 9150548925446248644652) (lf 8560226106682844512324) (lf 1532077)) (node (lf 68725987057741) (lf 8855401037858544992332) (lf 68725987057741) (lf 68725987057741)) (node (lf 8121147481) (lf 5534689831825006821388) (lf 8121147481) (lf 8121147481))) (node (node (lf 88255274414891845003001860) (lf 102263507501114) (lf 8117540252421261557782) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 131948912214062) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731139018789) (lf 9298167937122211463254) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 7231979437793722482700) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 5903624714399380570126) (lf 1204357)) (node (lf 127005875314855) (lf 1116994971229945914) (lf 7010510430214329516058) (lf 127005875314855)) (node (lf 15638077641) (lf 1135039055815114798) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777095) (lf 9298276029010826690656) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13624254603) (lf 3375445) (lf 8191147080333092323342) (lf 13624254603)) (node (lf 34637770711055) (lf 1135024762163740677) (lf 8191237162221244547104) (lf 34637770711055)) (node (lf 101553901350691461164236816) (lf 8412553067204515938358) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584194605) (lf 1022418280549646358) (lf 7584194605) (lf 7584194605))) (node (node (lf 5704458261) (lf 3211649) (lf 7305649324896429572116) (lf 5704458261)) (node (lf 101717107957911) (lf 7527091331768779194412) (lf 8560172052492199690288) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 1026922976333430842) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007219) (lf 972878681226281016) (lf 2007219) (lf 2007219))) (node (node (lf 4228128795) (lf 98961684070405) (lf 8117288050842128351254) (lf 4228128795)) (node (lf 12819308705) (lf 1026919677798285358) (lf 8560280160873489334360) (lf 12819308705)) (node (lf 1827031) (lf 136347495596110) (lf 1827031) (lf 1827031)) (node (lf 1024123) (lf 7674521151578461880332) (lf 1024123) (lf 1024123)))) (node (node (node (lf 303109) (lf 3424565) (lf 7010438366023221690382) (lf 303109)) (node (lf 7046832169) (lf 1117004866700378188) (lf 8117450182627737239578) (lf 7046832169)) (node (lf 51132727140365) (lf 7896044232040197341236) (lf 51132727140365) (lf 51132727140365)) (node (lf 66527500755017) (lf 1022408384273760268) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 918828891447050372) (lf 3318163) (lf 8191237152325639897102) (lf 918828891447050372)) (node (lf 11879686289) (lf 1035953267547095140) (lf 8560289137286418513952) (lf 11879686289)) (node (lf 5839151123) (lf 1116992771199713334) (lf 5839151123) (lf 5839151123)) (node (lf 15906480301) (lf 1022418280818081818) (lf 15906480301) (lf 15906480301))) (node (node (lf 7896026202252887867526) (lf 94566926155820) (lf 7010591491709087449108) (lf 7896026202252887867526)) (node (lf 66524279136309) (lf 8855274919476792344620) (lf 7969876246530466807864) (lf 66524279136309)) (node (lf 123709622509721) (lf 8486529196882861523002) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852564565) (lf 1022438074980466758) (lf 7852564565) (lf 7852564565))) (node (node (lf 6375858199) (lf 918834388467810358) (lf 7010555464011580047382) (lf 6375858199)) (node (lf 42336097181763) (lf 918836583665713198) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510288929) (lf 1117024657037197390) (lf 6510288929) (lf 6510288929)) (node (lf 8389599345) (lf 6493974566855176880140) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 204805) (lf 3391803) (lf 7969687072256372719630) (lf 204805)) (node (lf 3959808043) (lf 136348368306254) (lf 7674584212968361459744) (lf 3959808043)) (node (lf 121510062301325) (lf 1026919677798498356) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835899561) (lf 1022413881966198798) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3288473613) (lf 3539303) (lf 5682272796012252938260) (lf 3288473613)) (node (lf 12282388627) (lf 1117024657037197317) (lf 6789194543922755797030) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 8855446061760190873654) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584161841) (lf 1022435873407041568) (lf 7584161841) (lf 7584161841))) (node (node (lf 12416393367) (lf 100064618266670) (lf 8560172037099036901396) (lf 12416393367)) (node (lf 11585104751532957909034) (lf 1116987273641574444) (lf 7969930293024530235454) (lf 11585104751532957909034)) (node (lf 14967005387) (lf 1117004865827618892) (lf 14967005387) (lf 14967005387)) (node (lf 7986667575) (lf 5534662810227242549260) (lf 7986667575) (lf 7986667575))) (node (node (lf 11208532131) (lf 1080963973643681799) (lf 8560145016600784257046) (lf 11208532131)) (node (lf 1026932878649892996) (lf 1080976068271767598) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1013431976714698912) (lf 1117018059967332436) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178761) (lf 7010510422517748121612) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384581) (lf 3293511) (lf 7010501416418004992014) (lf 1384581)) (node (lf 95119232770189) (lf 136347495596037) (lf 7010591498306157215776) (lf 95119232770189)) (node (lf 100949364581849158054887438) (lf 8855446060660679245876) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 109412288176133264657432618) (lf 1022408384810631188) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1204243) (lf 3539315) (lf 8117261028144852451348) (lf 1204243)) (node (lf 101716973625493) (lf 1035922479140683820) (lf 8560145025396877279270) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 8265060181606887161914) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085497268139327664) (lf 1022424878693253158) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214813717) (lf 125353251864622) (lf 7010456384819777716246) (lf 2214813717)) (node (lf 2072757) (lf 8855446056262632734764) (lf 8560289157077627813956) (lf 2072757)) (node (lf 6241820749) (lf 8855446073854818779212) (lf 6241820749) (lf 6241820749)) (node (lf 8121032761) (lf 6124985642184786214924) (lf 8121032761) (lf 8121032761))) (node (node (lf 125906229436579) (lf 102263641767994) (lf 8560289131788860375062) (lf 125906229436579)) (node (lf 5973286983) (lf 1026938369496236078) (lf 5973286983) (lf 5973286983)) (node (lf 130307766132933) (lf 9298185951520720978006) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490077) (lf 8191210129628363997196) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 7010429358823966933006) (lf 1204359)) (node (lf 8486322021408760414342) (lf 112159246368844) (lf 8117360110635189665818) (lf 8486322021408760414342)) (node (lf 5302214723) (lf 819754093462863924) (lf 5302214723) (lf 5302214723)) (node (lf 9076870068535266394310) (lf 9298240002412830916708) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476885643) (lf 3490133) (lf 7674674275065304383502) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 1026943869403299936) (lf 8117459193125526880288) (lf 91277957943849737030778894)) (node (lf 123709085556881) (lf 9297996782744185028662) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389501005) (lf 1022431474689376278) (lf 8389501005) (lf 8389501005))) (node (node (lf 83572884127876) (lf 3342721) (lf 6494001592850987663380) (lf 83572884127876)) (node (lf 105015642841239) (lf 8264961094718503436332) (lf 8117504237917893689392) (lf 105015642841239)) (node (lf 53332287348821) (lf 1135009369000935482) (lf 53332287348821) (lf 53332287348821)) (node (lf 1859795) (lf 1022424880303865918) (lf 1859795) (lf 1859795))) (node (node (lf 6375612439) (lf 1008905279020367877) (lf 7010501420816051503126) (lf 6375612439)) (node (lf 1450145) (lf 1135006070465789998) (lf 1450145) (lf 1450145)) (node (lf 6510338137) (lf 1117010363385823310) (lf 6510338137) (lf 6510338137)) (node (lf 16980549869) (lf 5903651734897633214476) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1351813) (lf 3359031) (lf 7969669057857863204878) (lf 1351813)) (node (lf 12416524455) (lf 9060384846) (lf 8560226083593100328986) (lf 12416524455)) (node (lf 100344237589254090412032012) (lf 8855274923874838855732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751456828358694338600) (lf 1022425976460066828) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5301985295) (lf 3514795) (lf 8117459183229922230286) (lf 5301985295)) (node (lf 16174686353) (lf 1080989262411497479) (lf 8560036937906308562980) (lf 16174686353)) (node (lf 1728707) (lf 1026920777310175286) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 972862188551864346) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677910037) (lf 1026915281966759980) (lf 8117396136133673811988) (lf 1677910037)) (node (lf 12416639157) (lf 918828887621337132) (lf 8191246182614638837816) (lf 12416639157)) (node (lf 136904298930329) (lf 8855473085556978401338) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712114405) (lf 1022435876628267088) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613844475918) (lf 100064484294710) (lf 7010591492808599076886) (lf 10551960982613844475918)) (node (lf 55531042054213) (lf 1008908577555300398) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212113) (lf 1026938369496236116) (lf 123710025212113) (lf 123710025212113)) (node (lf 211114555015264) (lf 7305631306099873546252) (lf 211114555015264) (lf 211114555015264)))) (node (node (node (lf 335889) (lf 3522875) (lf 6125039686479826386958) (lf 335889)) (node (lf 12550758563) (lf 138547525812302) (lf 7010510433512864399392) (lf 12550758563)) (node (lf 8707854109071898132676) (lf 1135006070466002996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579048063144) (lf 1022425976594284558) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5436219409) (lf 3457387) (lf 7674521155976508391444) (lf 5436219409)) (node (lf 1482805) (lf 1135039055815114757) (lf 8191147093527231856678) (lf 1482805)) (node (lf 48934106587207) (lf 8855464076158700388406) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507192074449) (lf 1022408385884373028) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563877013) (lf 112159112134702) (lf 8560181044298291658772) (lf 14563877013)) (node (lf 94905178124557991190806554) (lf 1026915279752036396) (lf 8117540274411494113342) (lf 94905178124557991190806554)) (node (lf 122060556353690) (lf 1026932871938080844) (lf 122060556353690) (lf 122060556353690)) (node (lf 16712130743) (lf 6493893502061884063756) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013854883) (lf 1116992771199516679) (lf 8560172038198548529174) (lf 12013854883)) (node (lf 56630687899719) (lf 117653516173358) (lf 56630687899719) (lf 56630687899719)) (node (lf 843875) (lf 1135033558256894036) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 7010555458514021908492) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646737) (lf 3440973) (lf 8560027918612425900046) (lf 1646737)) (node (lf 11879686285) (lf 138547525812308) (lf 8191183119025716002848) (lf 11879686285)) (node (lf 1712209) (lf 9150611980239078457396) (lf 1712209) (lf 1712209)) (node (lf 1941675) (lf 1022425976996937748) (lf 1941675) (lf 1941675))) (node (node (lf 10403094675) (lf 3473785) (lf 6125039689778361270292) (lf 10403094675)) (node (lf 1499191) (lf 6715425585324827770924) (lf 8560289140584953397286) (lf 1499191)) (node (lf 122610110881991) (lf 9150503897146556252218) (lf 122610110881991) (lf 122610110881991)) (node (lf 958515) (lf 1044926379995193382) (lf 958515) (lf 958515))) (node (node (lf 6241345557) (lf 131950321729582) (lf 7969687076654419230742) (lf 6241345557)) (node (lf 34638576148527) (lf 8855464070661142249516) (lf 8560226107782356140102) (lf 34638576148527)) (node (lf 16980386013) (lf 8855464088253328293964) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456473) (lf 7231790286609372577804) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8412490009117514285188) (lf 1008908577555300357) (lf 6789122479731647971354) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 1026943867054456878) (lf 7047028805) (lf 7047028805)) (node (lf 128108474179749) (lf 9150666042126304673878) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473695) (lf 8117459182130410602508) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 548871) (lf 3227941) (lf 8117540246923703418892) (lf 548871)) (node (lf 56628003282983) (lf 1026922978682372154) (lf 7969714100451206758426) (lf 56628003282983)) (node (lf 14027399367) (lf 1035953265466703918) (lf 14027399367) (lf 14027399367)) (node (lf 9003056068993060733092) (lf 9150612004428334268512) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1138699) (lf 3408207) (lf 8191102044336818536462) (lf 1138699)) (node (lf 15906218125) (lf 1035945571099918422) (lf 7969849211738563002400) (lf 15906218125)) (node (lf 53331750412305) (lf 9298239976024551850036) (lf 53331750412305) (lf 53331750412305)) (node (lf 1859755) (lf 1022438071625023508) (lf 1859755) (lf 1859755))) (node (node (lf 14161207443) (lf 3391869) (lf 7305631310497920057364) (lf 14161207443)) (node (lf 34638307680295) (lf 7896017206044386557996) (lf 7674701315354766327856) (lf 34638307680295)) (node (lf 135804250415255) (lf 1026922976333381690) (lf 135804250415255) (lf 135804250415255)) (node (lf 811091) (lf 1022431476434206768) (lf 811091) (lf 811091))) (node (node (lf 6241296397) (lf 138547391594542) (lf 6493974572352735019030) (lf 6241296397)) (node (lf 1564859) (lf 9150666019036560490540) (lf 8560289158177139441734) (lf 1564859)) (node (lf 53332690001999) (lf 9298194953222417596492) (lf 53332690001999) (lf 53332690001999)) (node (lf 136904835801273) (lf 8191020978444014092300) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597579) (lf 3211569) (lf 8191020979543525720078) (lf 1597579)) (node (lf 3288670247) (lf 1026932874152804428) (lf 8117396139432208695322) (lf 3288670247)) (node (lf 1663171) (lf 8486322028001467220020) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 9298276037806919712880) (lf 1908841) (lf 1908841))) (node (node (lf 5167521805) (lf 3473751) (lf 7674701296663068655630) (lf 5167521805)) (node (lf 62125695688721) (lf 1117015861816655968) (lf 8191291205416773091360) (lf 62125695688721)) (node (lf 1008921229187940496) (lf 8412634131997808754742) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16175177933) (lf 999881587292880918) (lf 16175177933) (lf 16175177933))) (node (node (lf 5838675991) (lf 819749699107340332) (lf 8560036929110215540756) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 7527109346167288709164) (lf 8560289146082511536176) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 9150548933142830039098) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389599349) (lf 1022435875822960708) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228079639) (lf 1080962875541815348) (lf 7010510428015306260502) (lf 4228079639)) (node (lf 13356277955) (lf 963870381587218478) (lf 13356277955) (lf 13356277955)) (node (lf 6510321753) (lf 1135030259721961550) (lf 6510321753) (lf 6510321753)) (node (lf 16577716415) (lf 7305604284502109274124) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 581639) (lf 3522871) (lf 6125012664882062114830) (lf 581639)) (node (lf 12416589993) (lf 125353251864654) (lf 8560289133987883630618) (lf 12416589993)) (node (lf 121510062301387) (lf 7896125296833490157620) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506789404841) (lf 1044959917515800588) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9597698182) (lf 3506533) (lf 8560226076996030562318) (lf 9597698182)) (node (lf 3959873587) (lf 1080990363332509798) (lf 7674728330355460833316) (lf 3959873587)) (node (lf 51133264076821) (lf 8265105215404137693238) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175194343) (lf 1022408385615937568) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410069) (lf 1080958476085460999) (lf 7969849205141493235732) (lf 3825410069)) (node (lf 12416622761) (lf 9298077842039919706156) (lf 8560289150480558047288) (lf 12416622761)) (node (lf 9150593986187843141784) (lf 9298276008120105762874) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1135043461982748852) (lf 1022438076188426328) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 794657) (lf 1008906381149601846) (lf 8191183113528157863958) (lf 794657)) (node (lf 97926681115943860034904068) (lf 1135009369000722478) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709890961617) (lf 1026943867054456916) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293443) (lf 8560009903114404757516) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1106053) (lf 3260741) (lf 7305631307199385174030) (lf 1106053)) (node (lf 11068262641749675245580) (lf 123154362794068) (lf 7010555469509138186272) (lf 11068262641749675245580)) (node (lf 8707854109071898083468) (lf 1116991671688134708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909421) (lf 1022438071222370318) (lf 909421) (lf 909421))) (node (node (lf 10805715085) (lf 3457393) (lf 6125012668180596998164) (lf 10805715085)) (node (lf 11363716797751741530148) (lf 837764092583591980) (lf 7969822193439333613606) (lf 11363716797751741530148)) (node (lf 52232641470535) (lf 9298194941127789690934) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507057660081) (lf 1022425978070679588) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 8926167086) (lf 8560262109091584475156) (lf 1269787)) (node (lf 105015911211163) (lf 8412679162496524402732) (lf 8191246189211708604484) (lf 105015911211163)) (node (lf 53332555767885) (lf 8265105227498765598796) (lf 53332555767885) (lf 53332555767885)) (node (lf 16577781943) (lf 8117206980551277395980) (lf 16577781943) (lf 16577781943))) (node (node (lf 55528894341157) (lf 918836587491065914) (lf 8117504223624242528278) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 117653516222510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859779) (lf 8486511197877514797142) (lf 1859779) (lf 1859779)) (node (lf 3293453) (lf 7674674273965792755724) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548899) (lf 3309863) (lf 8560289126291302236172) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1080966174210916410) (lf 7010501423015074758682) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 1117019159478976558) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798918) (lf 9298194964217533874272) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9597722763) (lf 3244369) (lf 7305703364793423233038) (lf 9597722763)) (node (lf 34637904994343) (lf 1117010363385823237) (lf 7305793446681575456800) (lf 34637904994343)) (node (lf 101553901283135817486237712) (lf 837769591886659638) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194661) (lf 1022407285433204758) (lf 7584194661) (lf 7584194661))) (node (node (lf 1220629) (lf 3506557) (lf 8191075026037589147668) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 9150395803058917769260) (lf 7305793455477668479024) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 1135009369000886330) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023669) (lf 1022421581366280248) (lf 2023669) (lf 2023669))) (node (node (lf 1279072873855746060) (lf 918833288956182580) (lf 7305631311597431685142) (lf 1279072873855746060)) (node (lf 1564849) (lf 98961281417262) (lf 8560280156475442823248) (lf 1564849)) (node (lf 15101321431) (lf 123151745450062) (lf 15101321431) (lf 15101321431)) (node (lf 9187586568371679461560) (lf 6124994649384040972300) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 7158066364012550996100) (lf 3326257) (lf 6124994650483552600078) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1080976069681348684) (lf 7969849208440028119066) (lf 3825541157)) (node (lf 42336231399437) (lf 7527109350565335220276) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642343) (lf 1022401787203895308) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 774698310208405636) (lf 3227993) (lf 8560145012202737745934) (lf 774698310208405636)) (node (lf 11216124826914660876304) (lf 1135030260326170720) (lf 8560262115688654241824) (lf 11216124826914660876304)) (node (lf 8855446076609772716176) (lf 100061195911222) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 15906676909) (lf 1022407285701640218) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782161559) (lf 918828887084204039) (lf 7674638249566820237332) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 8264979109117012951084) (lf 8191210153817619808312) (lf 9076653868811560468630)) (node (lf 103972048137830297449857048) (lf 8855446063959214129210) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389566565) (lf 1044942873944719428) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375858203) (lf 1135006071070359604) (lf 8117315072439892623382) (lf 6375858203)) (node (lf 14161600707) (lf 1080963973643681838) (lf 14161600707) (lf 14161600707)) (node (lf 6510321697) (lf 1080990361923141710) (lf 6510321697) (lf 6510321697)) (node (lf 16510599358) (lf 8191048000041778364428) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1630343) (lf 3277113) (lf 7231817309306648477710) (lf 1630343)) (node (lf 1400875) (lf 131950321729614) (lf 7010501426313609642016) (lf 1400875)) (node (lf 130306155323589) (lf 8855355988668131672116) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388489) (lf 1022405085873045518) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288473615) (lf 3424615) (lf 8191345238716696985614) (lf 3288473615)) (node (lf 12148170899) (lf 1135033558256893957) (lf 8560226089090658467876) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 9298122883533751631926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194665) (lf 1022424878290599968) (lf 7584194665) (lf 7584194665))) (node (node (lf 5973155865) (lf 98964972404782) (lf 7674728321559367811092) (lf 5973155865)) (node (lf 16711622809) (lf 1026915279751987244) (lf 7969885257028256448574) (lf 16711622809)) (node (lf 14967087259) (lf 1026932871938031692) (lf 14967087259) (lf 14967087259)) (node (lf 8121147447) (lf 1022439175968505948) (lf 8121147447) (lf 8121147447))) (node (node (lf 123156108083344) (lf 1035927978779656246) (lf 7969849206241004863510) (lf 123156108083344)) (node (lf 8412634141899923931268) (lf 1008918473160097838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764496) (lf 1135030259721961556) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3514795) (lf 8117306059743079727116) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 3211591) (lf 8191075022739054264334) (lf 1646727)) (node (lf 11068532857727317475340) (lf 126452763508820) (lf 8117360113933724549152) (lf 11068532857727317475340)) (node (lf 43435743043599) (lf 9298122882434240004148) (lf 43435743043599) (lf 43435743043599)) (node (lf 909387) (lf 1022401787740766228) (lf 909387) (lf 909387))) (node (node (lf 14027071633) (lf 3424627) (lf 7305604288900155785236) (lf 14027071633)) (node (lf 12148170901) (lf 963864884029014060) (lf 7969849215037097885734) (lf 12148170901)) (node (lf 103367511432038939215151126) (lf 918836583800078394) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8892402629997261095088) (lf 1022413883576811558) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550627475) (lf 123154228576302) (lf 6125012669280108625942) (lf 12550627475)) (node (lf 2072763) (lf 9298122878036193493036) (lf 8117540277710028996676) (lf 2072763)) (node (lf 6510321741) (lf 9150548943038434689100) (lf 6510321741) (lf 6510321741)) (node (lf 8121147449) (lf 5682263784414951669772) (lf 8121147449) (lf 8121147449))) (node (node (lf 88255274414894044227608580) (lf 102263641718842) (lf 8191327228716233981974) (lf 88255274414894044227608580)) (node (lf 1646665) (lf 136347495596078) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 8486529212276024311894) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 7674701295563557027852) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 6051198666989325418510) (lf 1335429)) (node (lf 127005875298467) (lf 1135009369605242938) (lf 8117315074638915878938) (lf 127005875298467)) (node (lf 15638143177) (lf 1135043453861691438) (lf 15638143177) (lf 15638143177)) (node (lf 135805324288199) (lf 9150621013826612281444) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403045515) (lf 3391829) (lf 8560081961807954444302) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 1135024762768031830) (lf 8560172043696106668064) (lf 91277957943850287122169894)) (node (lf 123709085556937) (lf 8486340043499488362550) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389501029) (lf 855766399216762902) (lf 8389501029) (lf 8389501029))) (node (node (lf 5704687637) (lf 3244417) (lf 7674584206371291693076) (lf 5704687637)) (node (lf 105015777091735) (lf 819749695416352812) (lf 7674737344151785357360) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 1035930175722389562) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023651) (lf 1022435875017654328) (lf 2023651) (lf 2023651))) (node (node (lf 6375612443) (lf 98964972666932) (lf 8191075027137100775446) (lf 6375612443)) (node (lf 12819243169) (lf 1035926877187244078) (lf 8560289168072744091736) (lf 12819243169)) (node (lf 1843297) (lf 138546787287118) (lf 1843297) (lf 1843297)) (node (lf 1007675) (lf 8117243009348296425484) (lf 1007675) (lf 1007675)))) (node (node (node (lf 565253) (lf 3473717) (lf 7231799294908138962958) (lf 565253)) (node (lf 7046897705) (lf 1135019265209892940) (lf 8117459189826991996954) (lf 7046897705)) (node (lf 51132458639373) (lf 8264979113515059462196) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642341) (lf 1022413881831981068) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918828891648401540) (lf 3440993) (lf 8560172033800502018062) (lf 918828891648401540)) (node (lf 16174686381) (lf 1035953267681312868) (lf 6789149506826970382372) (lf 16174686381)) (node (lf 1761491) (lf 1135007169977630774) (lf 1761491) (lf 1761491)) (node (lf 9298240007367613317292) (lf 1022424877887946778) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963870386017198214) (lf 94563637493767) (lf 7231952420594004721684) (lf 963870386017198214)) (node (lf 11511025036863824265240) (lf 9150422824656682041388) (lf 8117450199120411656248) (lf 11511025036863824265240)) (node (lf 136903762043081) (lf 8855464078357723643962) (lf 136903762043081) (lf 136903762043081)) (node (lf 7852564533) (lf 1022439174492110918) (lf 7852564533) (lf 7852564533))) (node (node (lf 6375858191) (lf 100060793061381) (lf 7674638250666331865110) (lf 6375858191)) (node (lf 55530236715075) (lf 102259816349742) (lf 55530236715075) (lf 55530236715075)) (node (lf 6510223393) (lf 1135039055815114830) (lf 6510223393) (lf 6510223393)) (node (lf 8389599329) (lf 6789122472035066576908) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 335877) (lf 3440955) (lf 8117261024846317568014) (lf 335877)) (node (lf 11611234467) (lf 136348502523982) (lf 8117306070738196004896) (lf 11611234467)) (node (lf 130306155323533) (lf 1035926877187457076) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803273) (lf 1022418280012775438) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435957261) (lf 3309929) (lf 5903633724897170210836) (lf 5435957261)) (node (lf 12550824099) (lf 1117024657909678192) (lf 7305703377987562766374) (lf 12550824099)) (node (lf 102762974726246480931749908) (lf 9150593966940080570422) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129454063665) (lf 1022438072430329888) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877015) (lf 102263507337262) (lf 7674737328758622568468) (lf 14563877015)) (node (lf 11585104751532957909018) (lf 1135001672419491884) (lf 8117504245614475083838) (lf 11585104751532957909018)) (node (lf 14967005339) (lf 1135019264605536332) (lf 14967005339) (lf 14967005339)) (node (lf 2040055) (lf 5682236762817187397644) (lf 2040055) (lf 2040055))) (node (node (lf 11476967587) (lf 1080963975187660854) (lf 7305793441184017317910) (lf 11476967587)) (node (lf 1630279) (lf 1117004865827602478) (lf 1630279) (lf 1630279)) (node (lf 1013431976446263456) (lf 1135032458745249876) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211529) (lf 7674593209172499939340) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646725) (lf 3342663) (lf 7305649321597894688782) (lf 1646725)) (node (lf 11611234445) (lf 136348368306260) (lf 7305739403486046912544) (lf 11611234445)) (node (lf 100949364644900102929465358) (lf 9150593965840568942644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958125) (lf 747678910258659348) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 3252619) (lf 8191048004439824875540) (lf 1543675923)) (node (lf 12148056213) (lf 1080958476085477420) (lf 7674728331454972461094) (lf 12148056213)) (node (lf 122610110882003) (lf 8412634134196832010298) (lf 122610110882003) (lf 122610110882003)) (node (lf 974965) (lf 1022425978204897318) (lf 974965) (lf 974965))) (node (node (lf 2214813709) (lf 126450682675205) (lf 7231817313704694988822) (lf 2214813709)) (node (lf 2072749) (lf 9150593961442522431532) (lf 7969930297422576746566) (lf 2072749)) (node (lf 8389369941) (lf 9150593979034708475980) (lf 8389369941) (lf 8389369941)) (node (lf 8120901689) (lf 6493920523659648335884) (lf 8120901689) (lf 8120901689))) (node (node (lf 125905692598437) (lf 963872580610506757) (lf 6051252716781923729434) (lf 125905692598437)) (node (lf 7047028807) (lf 1080981565829988398) (lf 7047028807) (lf 7047028807)) (node (lf 130307766132901) (lf 8855473100950141190230) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522845) (lf 7674728317161321299980) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 7305577264003856629774) (lf 1335431)) (node (lf 1035927981128999046) (lf 112155823800325) (lf 8191147086930162090010) (lf 1035927981128999046)) (node (lf 5302214667) (lf 819754093865517108) (lf 5302214667) (lf 5302214667)) (node (lf 9076870068535266394278) (lf 9298276031209849946212) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624369291) (lf 3539285) (lf 8191183109130111352846) (lf 13624369291)) (node (lf 1450033) (lf 1035951066443415557) (lf 8191246169420499304480) (lf 1450033)) (node (lf 132505178579089) (lf 918834384776822838) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389500973) (lf 972859989528608790) (lf 8389500973) (lf 8389500973))) (node (node (lf 810731505810817156) (lf 9060384773) (lf 6789149498030877360148) (lf 810731505810817156)) (node (lf 100617327796375) (lf 8412535047308448284716) (lf 8191291214212866113584) (lf 100617327796375)) (node (lf 66526426882133) (lf 8265105217603160948794) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859763) (lf 972881979761164350) (lf 1859763) (lf 1859763))) (node (node (lf 4228128783) (lf 1008905281503756340) (lf 7674584207470803320854) (lf 4228128783)) (node (lf 12416589985) (lf 837769590141796398) (lf 12416589985) (lf 12416589985)) (node (lf 6510338129) (lf 1135024762163740750) (lf 6510338129) (lf 6510338129)) (node (lf 16980549853) (lf 6125012663782550487052) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1613957) (lf 3408183) (lf 8117243010447808053262) (lf 1613957)) (node (lf 15637749927) (lf 117656804573262) (lf 8117540254620284813338) (lf 15637749927)) (node (lf 100344827939109294114947084) (lf 9150422829054728552500) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404901) (lf 936825694951440396) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81605370723237347941498886) (lf 3375461) (lf 8191246159524894654478) (lf 81605370723237347941498886)) (node (lf 1080961228892078224) (lf 1117018060839911524) (lf 6789194542823244169252) (lf 1080961228892078224)) (node (lf 1728659) (lf 1035927976699134006) (lf 1728659) (lf 1728659)) (node (lf 7584210991) (lf 1022435873004388378) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797335) (lf 1026915279751708679) (lf 8560117993903508357140) (lf 2214797335)) (node (lf 136901614297269) (lf 7896125292435443646508) (lf 8117504242315940200504) (lf 136901614297269)) (node (lf 1117015867454570696) (lf 9150620990736868098106) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712114357) (lf 1022438075651555408) (lf 16712114357) (lf 16712114357))) (node (node (lf 10551960982613441822734) (lf 100064618512438) (lf 7305739397988488773654) (lf 10551960982613441822734)) (node (lf 55531042086981) (lf 1026922976333217838) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212065) (lf 1035945568885194836) (lf 123710025212065) (lf 123710025212065)) (node (lf 211114554949728) (lf 7674566187574735667212) (lf 211114554949728) (lf 211114554949728)))) (node (node (node (lf 598033) (lf 3350935) (lf 6493974567954688507918) (lf 598033)) (node (lf 12550758539) (lf 117653516222469) (lf 8117315077937450762272) (lf 12550758539)) (node (lf 8117504253868195217548) (lf 1008905279020630068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855486620552901755048) (lf 936826794463068174) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956877) (lf 3506539) (lf 7969669061156398088212) (lf 9731956877)) (node (lf 31339638579221) (lf 1135039056419192944) (lf 8560081975002093977638) (lf 31339638579221)) (node (lf 52232775721031) (lf 9150611981338590085174) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192074417) (lf 747687706351681572) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416458905) (lf 5234868229) (lf 8117504222524730900500) (lf 12416458905)) (node (lf 12819325083) (lf 1035922479140995116) (lf 8191327250706466537534) (lf 12819325083)) (node (lf 122060556288154) (lf 1035940071327039564) (lf 122060556288154) (lf 122060556288154)) (node (lf 2023655) (lf 7010402336126691033100) (lf 2023655) (lf 2023655))) (node (node (lf 12013887651) (lf 1135007169977434117) (lf 7969885235038023893014) (lf 12013887651)) (node (lf 56630687948871) (lf 123151745400878) (lf 56630687948871) (lf 56630687948871)) (node (lf 811075) (lf 1117024657037197396) (lf 811075) (lf 811075)) (node (lf 3326217) (lf 7674638245168773726220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384601) (lf 3457357) (lf 7010510423617259749390) (lf 1384601)) (node (lf 15906250925) (lf 1008923973335646294) (lf 8560118000500578123808) (lf 15906250925)) (node (lf 53331750412365) (lf 8855473082258443518004) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958115) (lf 936830092997951508) (lf 1958115) (lf 1958115))) (node (node (lf 12013707411) (lf 3539321) (lf 6493974571253223391252) (lf 12013707411)) (node (lf 31339772796967) (lf 6862999537914772619308) (lf 7674674293757002055728) (lf 31339772796967)) (node (lf 135804653084887) (lf 9298077849736501100602) (lf 135804653084887) (lf 135804653084887)) (node (lf 974947) (lf 1044959919260631078) (lf 974947) (lf 974947))) (node (node (lf 6241345549) (lf 131950455947310) (lf 8117261029244364079126) (lf 6241345549)) (node (lf 4228341815) (lf 9150611975841031946284) (lf 8117540278809540624454) (lf 4228341815)) (node (lf 16980353229) (lf 9150611993433217990732) (lf 16980353229) (lf 16980353229)) (node (lf 136905775456441) (lf 7305577262904345001996) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8412526037914533249156) (lf 1008908580038639674) (lf 7010483408616565243930) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 1035951066443415598) (lf 5973352521) (lf 5973352521)) (node (lf 134705543946405) (lf 9298239994716249522262) (lf 134705543946405) (lf 134705543946405)) (node (lf 3490079) (lf 8191246158425383026700) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155659) (lf 3309861) (lf 8560262104693537964044) (lf 155659)) (node (lf 56628003266595) (lf 1035930177802911802) (lf 8117288053041151606810) (lf 56628003266595)) (node (lf 14564270279) (lf 1117018059967332398) (lf 14564270279) (lf 14564270279)) (node (lf 9003074083391570215076) (lf 9298185957018279116896) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1006739467) (lf 3440975) (lf 8560036925811680657422) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 1080981565829988357) (lf 8117423164328507850784) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 9298276004821570879540) (lf 62128917192781) (lf 62128917192781)) (node (lf 1663147) (lf 1044959918052671508) (lf 1663147) (lf 1663147))) (node (node (lf 12013756563) (lf 3416479) (lf 7674566191972782178324) (lf 12013756563)) (node (lf 30239992635415) (lf 8264952087519248678956) (lf 8117423173124600873008) (lf 30239992635415)) (node (lf 122609976631447) (lf 1035930175722340410) (lf 122609976631447) (lf 122609976631447)) (node (lf 811059) (lf 1022435874480783408) (lf 811059) (lf 811059))) (node (node (lf 1279072873855795220) (lf 819754097153851444) (lf 6789122477532624715798) (lf 1279072873855795220)) (node (lf 1564855) (lf 819754091852234798) (lf 8117540284307098763344) (lf 1564855)) (node (lf 6510338135) (lf 9150666036628746534988) (lf 6510338135) (lf 6510338135)) (node (lf 1121531563521933528) (lf 8559955859918876213260) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1335443) (lf 3244337) (lf 8559955861018387841038) (lf 1335443)) (node (lf 3825541159) (lf 1026932871938015239) (lf 7231979445490303877146) (lf 3825541159)) (node (lf 1663115) (lf 8855256909476329340980) (lf 1663115) (lf 1663115)) (node (lf 62129454243941) (lf 1022395190134030348) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5167751181) (lf 3490135) (lf 7969849201842958352398) (lf 5167751181)) (node (lf 62125695672361) (lf 1117015860944044039) (lf 8560226086891635212320) (lf 62125695672361)) (node (lf 1080978823225868432) (lf 8486421108292781178934) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175177901) (lf 1022439171270885398) (lf 16175177901) (lf 16175177901))) (node (node (lf 5838659603) (lf 837764097616855084) (lf 6789194534027151147028) (lf 5838659603)) (node (lf 9076653869361651925142) (lf 837764093925867564) (lf 7674701319752812838968) (lf 9076653869361651925142)) (node (lf 103971162662587912732344344) (lf 9298122885732774887482) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121131109) (lf 1022438074846249028) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375563287) (lf 1116991672560844852) (lf 7305658333195195957270) (lf 6375563287)) (node (lf 13624713411) (lf 1008906378532012078) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800609) (lf 1080989262411497550) (lf 53332555800609) (lf 53332555800609)) (node (lf 16040845503) (lf 7674539165976971395084) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1171591) (lf 3178809) (lf 6493947546356924235790) (lf 1171591)) (node (lf 15637815465) (lf 126450682937349) (lf 6125057710773940551712) (lf 15637815465)) (node (lf 114912724082829) (lf 8265060178308352278580) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915977) (lf 1022398488803180558) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187857) (lf 3539301) (lf 8117540248023215046670) (lf 1187857)) (node (lf 12282405043) (lf 1080990363466727526) (lf 8560172045895129923620) (lf 12282405043)) (node (lf 48933972254741) (lf 8412679167994082541622) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974511) (lf 1022413883174158368) (lf 1974511) (lf 1974511))) (node (node (lf 5972893717) (lf 1116987274514333740) (lf 8117423157731438084116) (lf 5972893717)) (node (lf 16711622837) (lf 94563637772332) (lf 7969876249829001691198) (lf 16711622837)) (node (lf 1117015867454455960) (lf 112155823816780) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2023543) (lf 1022439175700070488) (lf 2023543) (lf 2023543))) (node (node (lf 6509830169) (lf 1026920777309929477) (lf 8560117995003019984918) (lf 6509830169)) (node (lf 125907840311491) (lf 112155421147182) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890961569) (lf 1035951066443415636) (lf 123709890961569) (lf 123709890961569)) (node (lf 3416479) (lf 6125057699778824273932) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187975) (lf 3293509) (lf 7674566188674247294990) (lf 1187975)) (node (lf 11068532859376786292772) (lf 125351037140997) (lf 7231916398394055458848) (lf 11068532859376786292772)) (node (lf 52232238784583) (lf 8265105214304626065460) (lf 52232238784583) (lf 52232238784583)) (node (lf 893027) (lf 1022439170734014478) (lf 893027) (lf 893027))) (node (node (lf 11879456909) (lf 3482023) (lf 6493947549655459119124) (lf 11879456909)) (node (lf 11363716797751741530132) (lf 918828887084220460) (lf 8117396146029278461990) (lf 11363716797751741530132)) (node (lf 47834326425623) (lf 9150666024534118629430) (lf 47834326425623) (lf 47834326425623)) (node (lf 132506789224625) (lf 1022435873675477028) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 483355) (lf 117653515911173) (lf 8191345242015231868948) (lf 483355)) (node (lf 855786745484361882) (lf 8486466138791496826924) (lf 8117504248913009967172) (lf 855786745484361882)) (node (lf 68725987057749) (lf 8412679180088710447180) (lf 68725987057749) (lf 68725987057749)) (node (lf 16577650871) (lf 8190993956846249820172) (lf 16577650871) (lf 16577650871))) (node (node (lf 88253503491431971867082756) (lf 918836587625283642) (lf 8191291199919214952470) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 123151745450030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859747) (lf 8855446079352376918102) (lf 1859747) (lf 1859747)) (node (lf 3326221) (lf 7969822179145682452492) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 5534689832924518449166) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1116994970222804997) (lf 8117306067439661121562) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 1135033558256893998) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798886) (lf 9150666047623862812768) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403029131) (lf 3260753) (lf 7674638246268285353998) (lf 10403029131)) (node (lf 26941189316623) (lf 1117010364258517078) (lf 7674728328156437577760) (lf 26941189316623)) (node (lf 101553901350691461298487312) (lf 7896044233139708969014) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8389533805) (lf 1022408384944848918) (lf 8389533805) (lf 8389533805))) (node (node (lf 3556941843) (lf 3539325) (lf 8560009907512451268628) (lf 3556941843)) (node (lf 93696104703966975552176150) (lf 9297969755648862617644) (lf 7674728336952530599984) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 963872580610719802) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007267) (lf 1022424879901212728) (lf 2007267) (lf 2007267))) (node (node (lf 2214813719) (lf 98961281417221) (lf 7674566193072293806102) (lf 2214813719)) (node (lf 1564833) (lf 963869282075574318) (lf 8560289163674697580624) (lf 1564833)) (node (lf 1843423) (lf 126450682986574) (lf 1843423) (lf 1843423)) (node (lf 1121531562716496056) (lf 7010438364923710062604) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 106501) (lf 3375413) (lf 6493929531958414721038) (lf 106501)) (node (lf 7046766629) (lf 1080976068271767559) (lf 8117423161029972967450) (lf 7046766629)) (node (lf 51132727140421) (lf 837768491972378676) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454243913) (lf 1022405085738827788) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 918813498284261508) (lf 3277145) (lf 7305793436785970806798) (lf 918813498284261508)) (node (lf 11879686313) (lf 1135030260460388448) (lf 8191345248612301635616) (lf 11879686313)) (node (lf 1728595) (lf 1008906378532208694) (lf 1728595) (lf 1728595)) (node (lf 16980484301) (lf 1022408385213284378) (lf 16980484301) (lf 16980484301))) (node (node (lf 819738705199775878) (lf 94566926106668) (lf 8117360107336654782484) (lf 819738705199775878)) (node (lf 1515577) (lf 8412553061706957799468) (lf 8560145035292481929272) (lf 1515577)) (node (lf 123709622509769) (lf 9150593969139103825978) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566549) (lf 1022431477910601798) (lf 8389566549) (lf 8389566549))) (node (node (lf 4228046863) (lf 837769595174993974) (lf 8191102048734865047574) (lf 4228046863)) (node (lf 8338874188302428700867) (lf 1116992771199516718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510288977) (lf 1117019159478976590) (lf 6510288977) (lf 6510288977)) (node (lf 15973728446) (lf 8559982881516640485388) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 598023) (lf 3309881) (lf 7305604285601620901902) (lf 598023)) (node (lf 3154485291) (lf 131950455947342) (lf 7231862355198526914592) (lf 3154485291)) (node (lf 114912724033677) (lf 9150503893848021368884) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388457) (lf 1022407284896333838) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5435957263) (lf 3457383) (lf 8560280120191559106574) (lf 5435957263)) (node (lf 12550856883) (lf 1135033558861054054) (lf 8560262117887677497380) (lf 12550856883)) (node (lf 102762089264516544363790356) (lf 8412724203990356328502) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584194609) (lf 1022425977802244128) (lf 7584194609) (lf 7584194609))) (node (node (lf 10268893333) (lf 100059182383109) (lf 7969876226739257507860) (lf 10268893333)) (node (lf 9150418326558640242840) (lf 1035922479140945964) (lf 8191246185913173721150) (lf 9150418326558640242840)) (node (lf 14832787611) (lf 1035940071326990412) (lf 14832787611) (lf 14832787611)) (node (lf 7986798679) (lf 1044959922884509788) (lf 7986798679) (lf 7986798679))) (node (node (lf 1335331) (lf 1080963973643681797) (lf 8117423158830949711894) (lf 1335331)) (node (lf 1026930679425286276) (lf 1026932871938015278) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8302034753247350751392) (lf 1035953265466703956) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3547567) (lf 8560027917512914272268) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187973) (lf 3227975) (lf 8560009904213916385294) (lf 1187973)) (node (lf 11068532859376786243596) (lf 131948912214021) (lf 8191147090228696973344) (lf 11068532859376786243596)) (node (lf 52232104501263) (lf 8412724202890844700724) (lf 52232104501263) (lf 52232104501263)) (node (lf 811051) (lf 1022405086275698708) (lf 811051) (lf 811051))) (node (node (lf 14027202705) (lf 3473779) (lf 7674539170375017906196) (lf 14027202705)) (node (lf 12416622757) (lf 1008900880973807660) (lf 8117423167627042734118) (lf 12416622757)) (node (lf 103367511405016791359471638) (lf 918836584202731578) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367919390896) (lf 1022418281623388198) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12550627467) (lf 123154362794030) (lf 6493947550754970746902) (lf 12550627467)) (node (lf 12550840493) (lf 8412724198492798189612) (lf 8191327254005001420868) (lf 12550840493)) (node (lf 8389402717) (lf 9298122895628379537484) (lf 8389402717) (lf 8389402717)) (node (lf 8121131065) (lf 5903624713299868942348) (lf 8121131065) (lf 8121131065))) (node (node (lf 125905424130211) (lf 102260219002885) (lf 8560262110191096102934) (lf 125905424130211)) (node (lf 4899528773) (lf 138546787287086) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280612) (lf 8855464093750886432854) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326231) (lf 7969849200743446724620) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597573) (lf 3522861) (lf 6124985643284297842702) (lf 1597573)) (node (lf 819747502366670982) (lf 1135009369739460666) (lf 7010555466210603302938) (lf 819747502366670982)) (node (lf 1663051) (lf 6863008549512073887796) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 9298194966416557129828) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476787339) (lf 3424597) (lf 7010591488410552565774) (lf 11476787339)) (node (lf 91277957880799342247591950) (lf 1135024762902249558) (lf 7674737335355692335136) (lf 91277957880799342247591950)) (node (lf 132505178579145) (lf 8855274924974350483510) (lf 132505178579145) (lf 132505178579145)) (node (lf 7315693645) (lf 1022424877619511318) (lf 7315693645) (lf 7315693645))) (node (node (lf 99516071190675) (lf 3277185) (lf 7969732111551181389844) (lf 99516071190675)) (node (lf 101717107859607) (lf 819749695819005996) (lf 8191246178216592326704) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1080966172667183162) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023635) (lf 1022438074040942648) (lf 2023635) (lf 2023635))) (node (node (lf 2214780943) (lf 963869282075574277) (lf 8560009908611962896406) (lf 2214780943)) (node (lf 1515697) (lf 1080962874132037678) (lf 1515697) (lf 1515697)) (node (lf 6510338141) (lf 1008923970718318670) (lf 6510338141) (lf 6510338141)) (node (lf 2072701) (lf 8191029985643268849676) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1155205) (lf 3506485) (lf 7305586271203111387150) (lf 1155205)) (node (lf 11342766245) (lf 5637783557) (lf 8191246166121964421146) (lf 11342766245)) (node (lf 59928551661581) (lf 8412553066105004310580) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454227529) (lf 1022418279878557708) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1171471) (lf 3473761) (lf 7674737325460087685134) (lf 1171471)) (node (lf 132503030833297) (lf 1080989262411497477) (lf 7010510435711887654948) (lf 132503030833297)) (node (lf 14430134467) (lf 963870381587464246) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 1022425977399590938) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 963864887183458348) (lf 7674674278363839266836) (lf 963870385950048390)) (node (lf 11511308765289750265880) (lf 9297996777246626889772) (lf 8560172056890246201400) (lf 11511308765289750265880)) (node (lf 136903762043033) (lf 9150611983537613340730) (lf 136903762043033) (lf 136903762043033)) (node (lf 7852433461) (lf 1044959921408114758) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551960982613844508694) (lf 100064484245558) (lf 8191147084731138834454) (lf 10551960982613844508694)) (node (lf 55530505150531) (lf 102260219002926) (lf 55530505150531) (lf 55530505150531)) (node (lf 106389051217826615441096736) (lf 1135043453861691470) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8389533793) (lf 7010483400919983849484) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 598021) (lf 3473723) (lf 8191048001141289992206) (lf 598021)) (node (lf 12550774955) (lf 138546787237893) (lf 6494001599448057430048) (lf 12550774955)) (node (lf 121509793800333) (lf 1080962874132250676) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803241) (lf 882783598934523918) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288604689) (lf 3359083) (lf 6789077440436839301140) (lf 3288604689)) (node (lf 12550824083) (lf 1117024657037197319) (lf 7674638259462424887334) (lf 12550824083)) (node (lf 102762974726248130400518164) (lf 9298167919530025418806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7583965233) (lf 1022439171941974048) (lf 7583965233) (lf 7583965233))) (node (node (lf 10805780629) (lf 102263641554990) (lf 8117459186528457113620) (lf 10805780629)) (node (lf 11585104751532957843482) (lf 963864884029325356) (lf 8191291221909447508030) (lf 11585104751532957843482)) (node (lf 14966939803) (lf 963882476215369804) (lf 14966939803) (lf 14966939803)) (node (lf 16712130791) (lf 5903597691702104670220) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013838499) (lf 1116992771199516677) (lf 7674728322658879438870) (lf 12013838499)) (node (lf 47834058006599) (lf 1135019264605519918) (lf 47834058006599) (lf 47834058006599)) (node (lf 1013430876934635680) (lf 1080990361923141716) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227913) (lf 8117315066942334484492) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253521) (lf 3375437) (lf 7674584203072756809742) (lf 1253521)) (node (lf 11879686309) (lf 138546787287045) (lf 7969822190140798730272) (lf 11879686309)) (node (lf 100949364644900102929432590) (lf 9298167918430513791028) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941731) (lf 1022413882368851988) (lf 1941731) (lf 1941731))) (node (node (lf 1812127763) (lf 3375481) (lf 8559982885914686996500) (lf 1812127763)) (node (lf 134702322458773) (lf 1116987273641312300) (lf 8560226090190170095654) (lf 134702322458773)) (node (lf 119311441748167) (lf 8486421110491804434490) (lf 119311441748167) (lf 119311441748167)) (node (lf 958563) (lf 1022435873809694758) (lf 958563) (lf 958563))) (node (node (lf 6241394715) (lf 126452763508782) (lf 7305604289999667413014) (lf 6241394715)) (node (lf 138550948823212) (lf 9298167914032467279916) (lf 8117504250012521594950) (lf 138550948823212)) (node (lf 8389369933) (lf 9298167931624653324364) (lf 8389369933) (lf 8389369933)) (node (lf 66527500640313) (lf 6789068428839538032652) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 125906229502117) (lf 963872583764852794) (lf 6125039693076896153626) (lf 125906229502117)) (node (lf 5436416069) (lf 1117010363385823278) (lf 5436416069) (lf 5436416069)) (node (lf 134705812644037) (lf 9150621006130030886998) (lf 134705812644037) (lf 134705812644037)) (node (lf 3408159) (lf 8117450174931155845132) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 7674512145478718750734) (lf 1597575)) (node (lf 1035927981061849222) (lf 112159112200268) (lf 8560081968405024210970) (lf 1035927981061849222)) (node (lf 13758980291) (lf 7896026217641687826484) (lf 13758980291) (lf 13758980291)) (node (lf 8781695141208057757862) (lf 9150666050922397696102) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 8560117990604973473806) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 1035951068658057312) (lf 8560181050895361425440) (lf 26941189365777)) (node (lf 132506252353737) (lf 918834385179476022) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315497005) (lf 1022435872735952918) (lf 7315497005) (lf 7315497005))) (node (node (lf 98966046916740) (lf 126452897726469) (lf 7010510426915794632724) (lf 98966046916740)) (node (lf 105015642742935) (lf 8486322023603420708908) (lf 8560226095687728234544) (lf 105015642742935)) (node (lf 53332287348809) (lf 8412679170193105797178) (lf 53332287348809) (lf 53332287348809)) (node (lf 1728691) (lf 1044939574134726718) (lf 1728691) (lf 1728691))) (node (node (lf 6375612431) (lf 1026919677798285317) (lf 8191093041535610290198) (lf 6375612431)) (node (lf 104465954111648) (lf 918834384642424878) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332689952801) (lf 1035951066443415630) (lf 53332689952801) (lf 53332689952801)) (node (lf 16980484317) (lf 6493947545257412608012) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 122887) (lf 3424567) (lf 8191029986742780477454) (lf 122887)) (node (lf 11879653541) (lf 123154228576334) (lf 8560262112390119358490) (lf 11879653541)) (node (lf 100344827939107644646129676) (lf 9297996781644673400884) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835916005) (lf 1022431474018287628) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 79174434898054) (lf 3391845) (lf 8560181040999756775438) (lf 79174434898054)) (node (lf 1466419) (lf 1135032458745249797) (lf 8560081973902582349860) (lf 1466419)) (node (lf 48933972369429) (lf 1080963973643927606) (lf 48933972369429) (lf 48933972369429)) (node (lf 7449927759) (lf 1022438072027676698) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825410071) (lf 1035922479140667397) (lf 7231979442191768993812) (lf 3825410071)) (node (lf 12416639145) (lf 8265060173910305767468) (lf 8560226100085774745656) (lf 12416639145)) (node (lf 1008925627905540248) (lf 9298194943326812946490) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980549861) (lf 1022439175163199568) (lf 16980549861) (lf 16980549861))) (node (node (lf 1318945) (lf 963870381587218437) (lf 7674674279463350894614) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1035930175722176558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025179345) (lf 1080981565829988436) (lf 123710025179345) (lf 123710025179345)) (node (lf 211114286514272) (lf 7969714092754625363980) (lf 211114286514272) (lf 211114286514272)))) (node (node (node (lf 598041) (lf 3547567) (lf 6789122473134578204686) (lf 598041)) (node (lf 837764100167843978) (lf 123151745449989) (lf 8191102054232423186464) (lf 837764100167843978)) (node (lf 8707800064226900869260) (lf 1026919677798547508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150634525732254580904) (lf 1022431474152505358) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10805715087) (lf 3539307) (lf 8117243013746342936596) (lf 10805715087)) (node (lf 29140480991253) (lf 1135043453861691397) (lf 7010591501604692099110) (lf 29140480991253)) (node (lf 52232775720983) (lf 9298185933928534933558) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507191877809) (lf 1022413883442593828) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563942553) (lf 8926117934) (lf 8191291198819703324692) (lf 14563942553)) (node (lf 12550824091) (lf 1080958476085788716) (lf 8560262132181328658494) (lf 12550824091)) (node (lf 120960373571738) (lf 1080976068271833164) (lf 120960373571738) (lf 120960373571738)) (node (lf 2023639) (lf 7305550241306580729868) (lf 2023639) (lf 2023639))) (node (node (lf 8338730055520019054755) (lf 1135007170581987382) (lf 8117459187627968741398) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 131948912164910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811043) (lf 1135039055815114836) (lf 811043) (lf 811043)) (node (lf 3178765) (lf 8117360102938608271372) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646745) (lf 3490125) (lf 7305658328797149446158) (lf 1646745)) (node (lf 11611185293) (lf 1026938369496236037) (lf 7231979448788838760480) (lf 11611185293)) (node (lf 62127843434573) (lf 9150620987438333214772) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958091) (lf 1022431474555158548) (lf 1958091) (lf 1958091))) (node (node (lf 14161191059) (lf 3187075) (lf 6789122476433113088020) (lf 14161191059)) (node (lf 34638441930791) (lf 7527082324569524437036) (lf 7969822198936891752496) (lf 34638441930791)) (node (lf 122610110881943) (lf 102260219166778) (lf 122610110881943) (lf 122610110881943)) (node (lf 974931) (lf 1022418282294476848) (lf 974931) (lf 974931))) (node (node (lf 2214764557) (lf 136347495284741) (lf 8191048005539336503318) (lf 2214764557)) (node (lf 4228341807) (lf 9298185928430976794668) (lf 8191327255104513048646) (lf 4228341807)) (node (lf 139103322218701) (lf 9298185946023162839116) (lf 139103322218701) (lf 139103322218701)) (node (lf 136905641238745) (lf 7674512144379207122956) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8412526040113556504708) (lf 1008908580172857402) (lf 7231844337501482516506) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 1080987063388209198) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229124) (lf 9298276023513268551766) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522847) (lf 8560181039900245147660) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p39305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x201647a8804a95f038c04154ad874a0f9aa55c161010552a61c686eea94f0aec15c8082a94b12d41d683e2a9470cb4192810102a604c2a50c22b03cd527638b8558a91715742ad867f2915228ea42855f0d1212f425d825904aa00b23fdc7fb08ee16bc2da84f10ff306ec45188f90ff11fee443888911f2239c45187fb09e216cc0dd54838eba1b243d5544d8ea6520aa1cc8f911451f36a268c3d0f9a19ec33a89a9134e164c2c78c6b18ea50e464387b719061a943538385189e2c343d5949d0e321d841b38c2928ca15340b781290166527e0538f94a8735134a1c54938d7611fc339947108e1222e45d888aa89b5134643867529261ea438b86790f3e1562a4dc161048a03bc04154938b06513464386b1161a09443548c7b0bb21abc62786a319061e5434594930b1e31d462c847d083219cc46e88bb1116527a42dc85f10b5524e35e8b98a89b524c58686a7190651343db949aa93f11d405d8b98a93b15aca4dc58f18e95136a498b0d0d5a31ec2ec86a7190619d43d787a928ba0de43a3875d0ec231ac63f8c290d720b145cc812904120c44a2694999082525647388cea9271e54a4989111206525464187b718ea163c12886750f5e1ea41bc83870eba30a45cc8c7f291e08243608857103e50eaa4ac68b2929525e2c78558a92b1a943508c4f18f61cb42bb8798a86319cca188856a92721441288675291e30a4a48c761070e1eaaa47c795058a0df41a9548d8952240aa45c7170f615226a2586889107244444154358bb650d2a43c0e101815216341871b0abd520e0948310a9030f7430653b58ada1a7c05393b4a8ff05dc0c090eaa8fb0b3c1c18366a8f7103c041547784120a6aa3ad41100c54e6e343825b04ba4e6a425c8f5109551c646c89071109213e459884ea8d7185c32f47d18fa2203aa31c6a50dd151863b087aca88f1b1ca3148db91b619caa02c6c70f511f36a3a835d28ea05bca30836d190e0dac3e6944728d61084a028558a8d72c344d38c4f016651c2a02c7170f591f364d389a928d651d41b68c8706d62c3434e879302de05b40b294610ac615e46328c4f01661cbc05387991fe624343e687f3031206640ce8f971ece51dc03b94050f5951de4d480bea8eb51d412e84270ac21c7ca3b547987ba42f2a3ac9a71352513ca3a9477870a0d9aa3ac68704b64e62a27c71f05aa0b5ca278560a8e7156c38f8366920b1cbc63247c78f8e2412a38c0a7201151ae1b6946aa8df01eca36c07f039951ae6438c75070a1edc64194698d8e1ebaa33c0bb215522e63e688b8a827018ca098338a8cb040409b45418a3613b229ec53d00fe1502a0dd41b1031518e1c287aea8c35184635858b18b151862c1875f0a2b0e143d6450f8a2a1c5c287545f8bb61842a2ec75f0f51516e11e82370c0151662f185e70431235e3e888d70ce5515e3cc94558ce6240c48888d6a8a7109ca275451813a05b4a27c42500595136313860ea89717942f3802c90fb239c43e54498d2611fc20c80a708794fae35993eaa88f15d463254458bc21cfc35486009047076c167821e8f97176c42988570f8e1f2c40d88cb11b60a6c308846d0ce51f3e3e78822a8872074a20c8f9119950fe1ba8b0ca87b094c14a543b849e0a8414a543986da30f29d0d3a10ce550de05d8296a86b0f743085433919e239c452543191ce236aa17c253058a0d6aa16c155025d50ae3b083870f5950a61c394278b1e1eb2a12c4b109d5508e25a8558a84315f43d0541f8dae1b44992541d896a145aa0dc9111205207e473881ea8330314061802100ee04c2a0bc04b042d505619b806328272134a08c8e10fb1503e1698721020a0c9aa06c3a507c9502e01d823703a607f2a04c04b0472085a056c03704f602b2a03c4b50ab503f607f80fd0e41501609787670261500e1638326a80300e439e8120a7ff1c6438f850c89eb13d427e8720a52f4a5c94c83f125414a5e1f983fd252d4f8e30b840927c54ff62f186190d114fee0e981fa875701341d583e2a7f317842f283cca7ef4a041fa928aa7eb4fd41f883ef251d4fd694b83f725194fce35586a50cb94fc69f8929f07de4a529f8c3f507f64a329f7d39707d24fb6201840508b54fae12b8688a7c7012c9f1411981f604629f4c5570d114f9e07d815902314f962108688a7c7086c01583e6a7c301342048082a54f1b4c36b92a6a7bf178c3ae8720a7bb09fc9ec53db86ba05c29ecc03701594f5e41293d59202200a9e9c2370096074c10d53d1809608e410e486b91fe21aa9e7c35b037a4f3642989070fed4f2e3e889030f3106e61bf80bb03711f260f287c8a7930d2c1a68082a78f4f1c3cc89030fa2214447483530cde1c2a9e3c6670cd64f163858353278723b447c8854a78303e408f47c98ae60ef439980a70bb217c446087c9277f204c43d93a70ce210fa9dec0770a7d4eee43f86730f9a23729dcc4b10a3613aa9dbc42507c912a648888508947128c03d84a8a76b11f420c843ca7334e642b053a78d3e4e9a9d1c5d90e6a1a649d153b38bc217fa9d8c7670e414ebe210855ea75b09441ab53ab881a1e1a9d4c90710a54e9e053826ca74b0b0c1a953a383ca17c29d0c90711b14e7e1628358a73b029c0c4539b8abe4e6625d84bd00594e5e1d583ea95ef161420c83dd08e1196e129825115ed196632c80810cb5) (ReplayFast.packedGroup 6 0x544e8b3817f20115446883901308d24412a87cfb7220206149435141a036450c2349140aa1b457c812846922b1542e855935708d24d3aa80d28120c211a494154ff8092012c1965151a0863d5c0bc90128c23418c8c581a323fd095e2b983bd04ad10ae9039193034641aa12bd151246605e47fb421784ae00f4a708065002a01cc92386110e7a0d1c2608853057e1c6410b83710f124664312842b06f2539a890c92512420dec493442b8f26250434e842b04a20d4c42888571222239c48188cf224225cc39687990aea2592890d12113922acc8d3c5db222144863c985d90e5a1e6446c91110aea29b2888c6c10ea2469a46cc575137510ae34e8793006e00f45018955135e281c2ec872d049e082436087510c1e23244658911120e22f448188d9085617b24a0c941124a248449385db0d821d44104825329fd184630894e688571e643398563082e10ac23189e48c23095c9238793007a5384032801500e60de489082fb042e4664308894d134226244d1869504a60b141a982090ea21b043e589908c23095c92391210c2209841bb461180ca01cc00a82fb042e46641bc92470f2600f4a70861112e6280c49d8ab321f60ad42ed82090ea21b0442b94ed11ce1894467860e8c230b043988379248e1e4c01b803b007a1a54308892112aa0ad4143824d0d0e0d4c428891112061e642b185772221469e104860e8c231a54398806500e6005417d821723320de4923879300de00443aa9405017e18442c891a721f6214448889030f32158ca6d9500a34f019403a801707ce0bec0098071025e281c4fb89eb20e308248d346118d2a1cc41bc87930c22094c87d88511222240c3cc9071128208243a886c10f9624ba838c563006e00ec01e82b5050e1a1c231856f0aee288a308c2fb002601c4032812f0d2a1cc41bc87930076281c4fe82090ea21b0483886110ade1e62a84c1452829541e21a8a1e8fa31f444285121a48e4482a81c71109f21e2aa80c5750aee287a95bc5630abd44868908387130d44861bc8793007a53843988387135e27244a890fb0d2a214448889030f3215dc2b19121256d491e1c294e6a423510c14a5121a9b626ca41fc5d9117a20bc2f782e50c4a0cbc3c4461185821764485890911ce23e4467883f0c22183c18583d50c4a17ac1709120a333178c9085071a33241c41c78197248d539e3aa94eea9bf215447c883f061920564738814a9b700dc01e849908c94e960bc8eaaa57347e487e81791f654ade2b789c2a1f7094c9d24fb1a3ee3ec40bc90faa34f04a41ee91a6a42319043ab94e8a23b484488e817324b14446231895a9fd719047e3c6c50dd53b761c494ee91d7239c44448c3807200dc01e8813a27e49fc0bf8fea898300e401d94de84af3f1ca738641159e189401e94e11582176401c8065002a00ec039898504321b0412b881313be1d441048edd2572444430788cb120e23ac260873d068e0be4164838f142a0dec95b44c18c822b3c4ef8751007a538456085d9135a1cd4160870b098229e2409c813135a214e39e94da90270d0c3ad898500e60194a738641002a086412b8625007a538456085d90e6a0e3c1928713057e0b3c3c58a150f2a094c42989490d3217bc45e88c11186244447c88e710a2204c41a835904da05e4174485380e201bc01b803b2a01095ea738641159e1b04312803d29c22b042ec80390076540c4ef87510412183c465890710a6095c4d6873d068e0be416482bf142a54163ca82532a09095e01b803b03ca0b044a482b5050e093412b8a150f2a54161bd8352aa0700f4a708ac100e201bc01b803b0eb60d0c1c783250e260b1c3c589ad03ca2524a80c2b5050e1a0437785cb039953ee17294f99186239c41a4fc7a9ce19045678039006e019400a803b00e6261410c94fb2a06539c3208acf007200dc01d8fc7007a538456094e70c4a0d0ca7c87350bb20a7415a89490d32093ca8085eeaa0726b439e94db1f8f277c10491111f8e05fc923550184ce53f646088f9102553eea738641159e26143608625007a538456085d9007200eca7d89ad0e7a0d1ca6d82f913be0dc41b482bf0ea208244a48a150c1e093c3ca837b29f953eea738641159e1b04312803d29c22b042ec8037007607944a482b5050e093412b8a150f2a0b0ca7d89df0ea208241bd94ff8c1e53f6a608352a9f70d0ca7cc387073d53de34086eea9eb207c42b53c3a7861c2aa6dc03900760b1ca6d481992222062a79c2231df953c61a18383064953be36387aaa24300e401e91212296182c8a954ed806e00ec3758681050d539ea73870d0d8e1baca75c38d0f554b8601d803d256a4ba42f592e0a9d31b1430e54e78eaa1b1c3c486eb07221eaaa72c3430eb61e22a70c5e129c1538e46688f9110d538639d864b0bfd537e1a382f8a9bb239c46154db86860be2a6cc8f50fae018aa6bc491111b223403147eb91fe1faaa6ac53b0105534e48388eb0e1553462718a3ca99f0c0c4a954cd9096209aa65c4a10105532616182c51855531e47c883ea98b1cd4a61c8f911da1c2a418c907106122b647a88aca983525442b54bf8e9e13aca19860c8fc324043f054bd82be03ac04154bb82c21e22a5cc89309a12a6e54c8a9b010552de03181e927aa1f52a5ad3a9107952ce296941180c65044457488d8fae23d444654b18fd2)) (q (ReplayFast.packedGroup 6 0x2144391873b19b632fc34a85750f3107d60fa87d690a31b0442848cf8d3632a20fac079175a33843608cc903ea197439d88518bb61d543d4878b0b06146465883dd100752fc3ecc4b1197d1f5e31989d1010633845d682050ed204d414781f50ca6336c34a872d0f873384664874f175a1b042ed89d3139e0fa4658828901860f74a4090b7206e232406d81251222505445e83f70bd902e667489d119ce02e403c8bad19c233243da8cd307d232c406180bb0edb162c1ee858f217902fe12580be8c672eb46648ce107d232c406180bb0c630f7484644e78f86003a152c0db13b50a265d68cc919c20fa465880c301760f7484c40bf817e339c3b987710a86332467092e5043e00ac1f3933904db0f7465840bf8c4a07d405f424b8c4a07d63c787550f52163c29f40bf8406189467382a5175a33843148cdb13a202e412581f516420a7c674828d05120a3c03c86330e4a081c3058229026a1dcc3b880bf04da150c1c7932884db332467489d3139e0e7c1c2826d192d0a8e31883da817f40c48de80bf004a0f9a05cc66109ce02e43c9821d026a020c15187d7054a4c0ca9f91b916461db46708cc9175a151436081cb24e20e7c0cc8385192e094c46747d79c3e339c60891a11bf518c610487d8854b1dcc3b8854325fd0a8e0638135043a0a8c11982a515ae2b4c70f8ce7182237ec10481292352468c1ff86312306072c2a28e0f0b5e46aa318c1490b6a018c3eb88f5122a1efa152c2a3026a08743188bad19c218a431986c11992274c4e787250466031c3c987730ee21ed466981cb073e0de41c28c9704a60a9430582071df609b63c9812500c61f543eb890111ea200c41382ad04c21a745c0818f06ae21441bb891105b6203c48181eb04da060c3cc4b8187d249d2152c253234649640cb818f054918c61518135043a1d343c987730ee218c45c083db1df7150c8e04b8184120a241468df5025246ec1c28d3b058a537ca474631a3464b941ed8545070204a496f8df503960e1436092591a46065c0c78253054b0d5ca7a829a854704d410e86610546387c6738c111bf604a4a9942a3826a19841528bad19c21b043a48cc90f261ed466981cb073e0de41c28c9704a618c446782a28c6349f43ba8630919f176c0c7835710ae239c46794811961276e1f894d68c63150c95642a5826a087433082a523624ba497c83010a8a0f6c31887d9825237d2318d2f31df61b0488888cd11f22074094863105360e141298d228c63065c0e5926087b704a45fa42a58f6a1c943c982a504120a3c144828d1bea382409481cb238e474c8cb904106660e1406e8c7d1a763e641b8948f1702214434e818327950a965fa81290547471c3ba854323dd02e610e87b32a6e01dc09c9535175e338c4eb89db19960a8c152862f0c621b4496b92fd0c16505498a80b907ce423c01280be854b276c4eb813926064c7c96e87b7044e0cdc66a884d0392238493887d901b2018ca5683fd02aa4c82151d2f7054a0a8c14786d30dae4cfc8629415017e0f6c01283e726f554d603b953528ca054409b8021017e54e4a9d86d124d6423c0c89218aa77487c9388191212954e695386d30dae43140c8923aaa6f1ecc10e81350106031ca9a8ce313ae276ca9b94ad0c5e18c436892fd2a7246d2a56d53526064c7c96e91b9044e04fca0a83f107ee4c64a569312aa6f04d4a9a86d32a6d54e609f9414aa6f04d43db86d719aa47a40e592a70336163c9c75535aa6a54fc36892d725fa0c0c8da5535a5ee1b4c36b933f060647a2476c0bf012e026434444e7843a198447684e71c42304c6748e252a7608240aa92f90ee61dc497252f9a5d21dd497c44e789ce30546758e2304124bdc96e86d125ad4bde36992f689cf01dc273953502be0554aa08ce50c5a46e4938818f032e487c84a8095017d54d659187730da24bf2591d3030eea4c82273c0772a6a2ec467282a10c5a2c8c97b828f051a139ca32813700420dac05f8c9b02ce4162273c2a1164633942738cccaa6b01dca9a8c0f1bf20a840948b832a7251940a8814f026e00841b8836b017e320469f833302ce44741479048aa6b18b4a9b81552a7923b610e8661026a020ca9d88ed2a6a5504672862d23721ee466b81cb24e2065c0c79095243e02540625541aa7e18b46fc81290da246d2a9fd2dd26060c0c8dc553b9c42304c6748e251bfa082409491b10ee6468a476c13511da30546ff8ceb1c46082409486d3236123b609a953b1762339466682a10c5a2c8c97b828d09cf0dac64d83710f2a18b43a785db0d7a30ac39594c921f6215c42a88e711f2233c476860d0e161b5c27391e8aa7b1b5c9c58775267d54eea9b8c0f1bf20a840948b832a7354e41998371190154e636b91beaa6f18b497b820917f204a436b91e8a5ef1b5c97b5535982a37fc6758e23234304a410491a0aa6708248d843ad87ce17941d68720aa633e2c86a817922d554be390810b013f1a14341809f289554b60719528aa571c3c38a8786aa53026406055278e76192c3c355258d32079413355238bce1a140fe8286aa4317642ed8e16aa3f106423e84748bff1cec9d585feaa3b1d6428887110f151e4694885eb24a91e3e3c7870d0f21546ea6a85d6aa333fc48a3817f250d535629c94d4aa2f05cc0bf8faaaa2b05540a9878aaa27544c0c081831f09) (q (ReplayFast.packedGroup 6 0x48481253cba192181c8d593c7896a15843908517020e49f29cbc0b919c22eb43608ce72716334c9cb85e10e76164c9e0c75f0f521eb433f8379070a32c464b8253017612d42b0872102ca0afc083835b025e215c42c851711d61ff41ea81b90b6a11da9cbc0b919ce4e2c6698cbf0ace1cbc3af8bad19b61a549cb87890e7a309c9d693b78b261eb29d6c379070a325c9cfc799291a23d29cbc0b919ce4e2c9bdd37b0cb94e2e3af85910a6212e4a8e83e5005204ba9bdc59319a601e45d68cb1018602ec86185b5039a41b29a2c511267f040409752ad8faa20ac15644b98a1e143425c812e9e731634a114417848e0a2639d865c824f0ef42f640eb8d2a1e6205cc0b92676105c674812719ce0a2405c933b082e33a409387d719ce332479c858f19a61514290938b0b6a4ab407581cc9e734cec20b8ce9024e3ce299dc7d91991105e05c841719ce1ed499d82898ee633245d68ce113aa0fa4658828907ba02ec0709098a677334c2c78f38a63f094c1ad4f3981721f5c67393450eea150c9ca47d7848e198220bccc90fb202e45d68cb119c233243a786c107ba02ec3eb86250f1e07d428c8417197e11e42588887287213aa3ebcce119920f743aa874f0bb62444468888b08f2105c0fa82470fae1972136c0e1018502e666489d50172049c13685830b0e334c2bd85430b9909b64ea80b9024e339c6708bad0d824c7c34586a90d5e1ac432c8cdb19522c84314824f199233842ed83e919620f7448884191e7209b298fc9d50172049c6738ce1263e18943148cdb0e7e4ecc30093d30a864c843b8877325ca182c99c5321874a0f9a98fc9d50172049c6708bad0d820fa465880bb19c233241ee8ce70bb62444468888b08f21064654857d0f4232fc2a1873f0a3a19649c0412799921ce43aa878b0f12049c3ecc58b1961049e3128ce1024e2eb2136d3a11195049e28c8cc90d821f64136891a824b0494093912189ce1f1241fc735107d250689089408ff716243fd47cb8d861f2a152c0450549276e02289daa5fb1064a4952f98f2a4f3a87dc793278d23b602388ec95ef1784a91491b8bb652fa48cd4ff294517fe2f085fe92231d3ca404907809a4fba480c6bf15ed23fe38b950291f30604a8b48f58f2a43ea479c2cf29e123c63ca93ac91df00cca5048e78d7a50ea472c049283123861bd942e9193023c9ed43578f2a0d5a2f6c5d90bd918362ed860c83d300cc0f441eb806607aa0f3c03303cd0f0601a83c0877f00d41df43c3806a0f0a054c02f015104ae020812a817b00fc05e420d80860832107c043041d082e021820a878b00d41e241ed806607b245fc795273d0f8602283e087bf01141ef460f8bb6183a408c907102121e64838878912b241c44a48bb920e22fa3eec9110fb9227e48888c8911f244444f483b922220ea432c8e110c920a6470882890e32384447486f91c221c2431c8f510c5217e47a886e908b217c422483990be20e240bc85f102d1ffe42f87fe8feb217c3fa48a79176229a44dc8bb113521fe45d887e8ffb22ec3fe47f391761fca46dc8e711b5230647388e4906723e4419489791f2225a434c8f91181217642e88689123217444848d590ba246a43ac85d10e922ce45988d4905722cc415480d91662032403c8b3100d23a6459891890c3240443044e791fe139a404c8ff10111c2e479870a91bf23c438548dd91de1c2a3eec8e90e1519ce46f86728fb7237433940638fba018a3eac7db00c51f4e3ea80628f8b1f4c031400f8f8a003a1a9c79506a50d6e3ca835a86ab1e541aa43598f2a0d623ccc7930f3117be2ec85ee8be317642f847c98d3e1f2297bc04d276d4b7e0239528a4fb0124a1644c18e7a130293ac047290d49862f194e8a3df1a94a6d51c7809a5292411c04b1045470611b9416815b039c05651bd8bc2516a8d5c04d2819468e0249464a22308dc9fd4f9980724f9a77dc23d27c5046601c81189703023c9ee42198096086210dc04b0435087e025821e87cf01341f343eb809a0faa1f2c04d07c90f8e02683e287d301341f44b23809a4e5a10ec04b043907ee01d81fa816700dc05940af806e02ba0efc5e703bd0ebe2f283ae823f00e408f411b8072046a062c0470189188e2f18622919b00e49e04131809204c2099c049026504de0248136826b012409a40c3808e030a060c047018102c601b80b0816b00dc05a411d80720472097c049025d048601c81208c03178430046058bc21812310c5e30c41187e2f1861e8c3b178c30e461b8bc6186a0fcc03b03f1080601d820083fb00ec0fe41ff807607fa1e6c03d07990f2e01e83ca87a300f41e843cf807a0f3a1e9c03d07a5180e2f086028c0f17843034889808e54b2428c6a129c1200e02594588f8700f49fc4633a8e219ca05fc385192d02e667480b9017e1da433f8ce119921d3c5d686c10bb604d43aa8cb10176162c1ee81f50c4a520446688f9110e11e433487d719b61974396807904421f0c31947d78bb61cec3c58519100507d63aa8cc90f1e1e2428c8711197e14fc25884eb114a239c4448479083232a42bc9496817f339c5d68ce10d82176c6648cb10b160f7405f87730eea200a05fccc919c232c41ee858b175a02ec1f4933b21320a243d380df073d02e667480bf01723384664874f175a1b042ed879303ea183c46489111206) (ReplayFast.packedGroup 6 0x1d543d68bad018602ec85e8405081217541c9878e89734cec67382dd017214bc65887d900fe01ec3af8bad018612e405d89d3881243243b890d085bb0b746738cb119a6274c3ec80b9010201ec6708bad0186087405d8cbf210a14948648407082a42f430590d0a2b3144499f856085bb334c99d8cc919c232c41ee89d30fb202e403d875505ba2eb40618ce9017642f439c9158a6771f6405c807f0eb214d425a8511025e04042b0867f28b94ce61df885d00c54a66354873f0f41456620384090f0d432e3e388a08bff19442ff43c98d560f249d947d98b1e164c3ec8cd319ce1ed467485830172020403f8ce11962432c1b9834ea19733241ee86bf19a6339c3da8ce90a4232fc29e84b1123618943b986292672336c20186a927c51f662c987550fb1240639c93cf082a1e2a3eccce119921d3c66985830bb632c435f83dd05ba33a439c824b195211f448088872872510448886250f0e32fc28c942485bb0b746708cb107ba1afc3a78bad068e02ec6138cbf0e62146c258856709d6229445088eb0f8e4a6423c42dd99c232c41ee86bf017201ec65f851b0962246c31293cf19d22eb406180bb0f260f7435f874f0bb6146c258872f0ace246c275862511421e3c3c4889529a6101c39e84d121320b7461340b98172432c99d8cc90fb2338405c90cb22b24fec99d8cc919ce32c41f483dd270a1dc49ba937ea87702ec85e533b8ebe506283cc41920f145668ac943b26755196080945b82a604ba8accce12876332486580b919620fa41ee8347069a309c65f8121022a4562a2cc02907c950ee86580b90eb250661c587aca7f7092433051dda3ba06bc9a6537582c2150a94cc6690f31432e2c790ca905720ac3ea50cb817250640b0815d00ee01f46698ce1196212ac1a68ce70cc2432c66483e907ba148494c9374a197334c67387b519d232c467093fb0e7e32fc66d8bad0186149431480bb219550be1618354a85b0e2c3d5542385b250860118170a833160c2c99418907f079441f541999c232c466483dd0e9e0fa435f8cd301722eb405d853f07324a6423b888728724ee465f52998b6a16bc94c540d812a03129fdccd319ce2eb43da8ce927964e5a9f7c0fd02390aae3ea882b05554f6e31481278d2e049a85bc72f0f3102e69fd90b701724f6c65880770b16332425a85330ebe5174288867f02a215642ea8579094d4f6e05c807d216e4fec9f7866119ce01dc9ed53fb8b1e42da9fcc69d0f314fbe29d807d0f1e197439d93c78eaa1e2a911d2230ee648fa85bc0b9278e2eb46648cd300ee338465883e90956030c1ee80bb216e16d42d7906502be42e29f3c12b0fd61f129f1c73f27654f6e5d68cb1018602ec84e877321a14f063ac93c0a78f334c05c807700fa338465884ab0ebe2eb406180bb2782339c33087b519d24f2c9cb873f197e336c2928629219643140af85b520dd4f0603e8537273b1e3c144878aa7171abc3d05275812a49d29bdc09501814b3e33c87a0a22f1d543d44e678a321e3a1adc2c306b52c860e2939c877717b4266889b118902fe23e8900817302e405f83bb1961273e12989ce8777274c66985830b160eec66449d38b1232c24e7c799291a0d5a05fc0b9119e33845d680bf196202ec2c789cf19920fa4a3c49cf817202fc2c783bba8ba1d7c33f83ba919f038c06143bb896a15642b085c5268902fe05c80bf095601e46698ce70f6a33a41dd87410e7e0dd465f8547184e04841008cdb1642071e292811503ca445a05fc1c7017e33a439c80b90777128c125c6af284102fe0e380be83eb15e42ac41c781722eb4670938b196233243a7875508f61b0405d83dd08ee221ca20860d0c4a1e3c0fa85bf0cfe1ea205fccd3017211ec6708bad0d82176c2558cb10946031c07680ef01c602ec1cf80bf19920fa41ee90bd08ee1e9c12588872882244205fc0bb0ed2273c4e98cbf0ace164c8369093219a427473393c1038e08c4225873b282a42cc1dd8cda817333845d686c10bb602e43af88cf0b061ea43d6867f1962162466984b50ab215e49c585630af632fc6548ce719d21ca434d8419017e41e63c9825328ad27561189414919f02e43af8bad19c2233c67493c719b64dec9ca93cf19ce18a44ea8591196202ec13690d093ab338466d8ce70c524e544ea89d119a641e459093cb272e1d0465f8547184e14940f292cf047e08029e5c75f27954f3e39c8788a72b091c32e537b975a02e44678ce9278e336c670937b0b224e2c67386590c5232c499280bb21a2030c06280dd00f2008c1ba900d03f62c8413192d0a6f72eb405c88cf19d24f1c66d8ce126f6339c32c8629272a32fa9e5c6750b261ea29cbd3970f414e566698ce70a4a151c2c99394a6f72eb405c88cf19d24f1c3af873926f61e229e3c6a90e7e1e849cb857b19a54e5e2b1837306da309c64b837f11ea07140b388590fe6061c08a8cbe919f233c9cb507985660abc04148cf81722eb467087690f6a334c2c88cb10176233c32c8cdb0c52434406180c501be008404a92b3025e49140c791f2919f02e43af87b519a616443d687a90cfa19fc33a8725175a41e49e387110e86309c2ac85630af2233c9d653c7a76646ac9e384b8a0f32eb405c875f0f6a334c2c887a9196202ec33e867f0cea1da433080790486030c84e90790eea4f2c3a18c2705c2)))) (q (q (ReplayFast.packedGroup 6 0xe948d583cf2baa1b1430e95e703b201a4038807d0e261804a0b82d3058e00b412c81f8abcf07641939416abcb06c483053d78a66058403b83ed07f60fdc9459283095607b6373839e81630fb41e983cb0bd200940f6826104c602c47db41ed80ba01840f693d70559578e04380bcabbb1714255807701c603bc83092892bba578628195df83624622aeec5452bb71e141cf55d987ee4a0c1fc92850b8a0fbc94083ed09f657649de84aaabb30fbc94083ed07ee4a0c1fc928509f60fa42e283fb2516575e320853cabab0fb476584ab094a1a9434486db0d8a0f949fb55d387da3b2c1f883fd07fe4a04942928b23560e941f1861309f64a242359061018a026404b86892ba317cc1e755cf823a4402ae6c5f7079d572e04680dd0181572638e8715065151ee01e947aab8f17ec1e955c5896a1442ae1d3c311e9570616290faab7f0334065926a891f0364067905c8913122402e848eab7b0ff47a055bb9e623bdc3058f4aab730c5409a532184f207ea1e4d3b307924c82adbc6950d3a2d92adac37f04a606e49e68356a7630b3c9d855b382b60482ad8c15f0a7e01ec0e655af814e0632ad6c4b109a156ae07280b4ab53054409a55a781be030aad2c60703c24e9aad1c0dd016956860d19060ab3f20cc17355658582556608a82e685470db42c782a2a19712c4160953c98d311f46b542a38b2615342b1959b017231a40e282a298d338446d08de7070a0dac3a9948316e638241b4869d07ba1afc639955512165254a2f820917fd0a8e2a685930546566c05c85631bfa04a43a98369190a0f6c6ef4823910621da1edc51b0962150439b81152ac90a8e3da83850a9a566c05c8593290655142a585630b020a8c38a87550f464fac5c28dfb1bba4fe409490cb0a810a8eacd80b9290655143c987ab0d020d9c15f82c92ab20a8c1c08beb17ea0f6c60584b10a82176c9ba42a3ab361eac340836705ae04dca41882305aa0b2405c82a318d204a48d29189299a0e641b581f92376466c1708b97041231f2634cdbf022a31a2acec4b12aa14fe639793f88547520c05c82d705aa047c09b821f21b20a8c88f559b859e0e24ac5958caaeb1a5caba5599ab2e36fc2928dfaab2f148428d8ddcaaf31d6cabc5595820204c2ac9c2c1061956461278298ab1f342423e8cf8ab1b1d841c487aaab171a041b35589859e1c82abcc73d2af1561e03b811aab0b079439a85eeab070b04a61558186861ce43c5557f8e92530aabec1c5037155ee1688218aaf30cf43c555778cd61e625a0c69b168155d61de85f0aae7313423e8c56aae31f1c3cc556f8d92188aab6c35f0e41519ea069466aad70824a26470b908a1c2a339c0bb08320a6c3e78672aacf04a4ab355578a62555a658c73b196155a639893f8aacf08248d7556589a2558e44a88a0aac30de43d6555f8eaa1eb2aaec08d0059556e3ab8622aab31cc43978c62aaaf1d64aa455558e621e62aa9c7552a915546094954f8a3a13b2a81c2c52a05553628e84ccaa971d4c3a68dfaaa931cf41a3878aaa8f04a41ee84f2aa8b1d443a98df4aa87053c09741f783ee18025a0c69d168155063a8953f8412469ca4cd499061554f62ed8751298554ee128948e853302ec3618298aa73063c0c991ccaa6f1c943978ddcaa6b1f744815533858a5132a96c08100fa151aa70d4e11a5954a605d86c32a3d548e9ba84ecaa2f04a43a9854189621502a81c2c1187553fe1628354a9e3055409a54e987020df45e054e18f6a3502a6fc0e508bd536e41c870aa9af08ec10e54cd80f201f40e6548982de05b41b29488a97f533415654ad82ce0d528f6d1ed032e4322140c2810d1152960a8812ea94707dca50c6ad0c0d525e35583ce911b0b24390448d911a1232a49c097018912e604893d8817302e425c948083eb10840fa4cb18eae32c2486c90d03131fcc0c4548787520f2aa40c75d0d921ea29d6d4dd0bd932c631f8cb099c3093c14c4cb18c36188433a91bd196132fe2ba87989963505c0e98600897332c42c180b92906164c2c78cc919a612e43918ce119ce1d2c29093ad19d21d0439f8c27197e336c25885d906f21b243ae8385175a325c36180bb04a61e5416194c311be2074453829b09d6080ca38c3d50c454eb62c78cd30172520c25c947119c31c8c39e87390e7632fc6138ce919b6159c34a93ad175912e62c78cd30172520c658858319c2339ca408ce9049612e46545397874a0f8a25cc419070a2eb464b86c3017612e49cb82530f2a547c66d868b110a17649d054818b1e334ca38c7b519cd33862c78cd30b26332405c8cb119c2336ca40947119d152061258ca908fa106465f94798d2e146c39984b10aca0ef4266843910fa22629c5c75d0c8e4e2aa38c0b90b26338466d872d0d2a02e4a41858f19a60e1464b8bad06f232fc2b393e382ce273a670c75d0c7e33849c5d33b0f0d4dd645388de8aff15fc9c5533b8d921d7420384150c354566364875d0c46186c11e866299c31b243ae863f0f12186c30e823b13a70f8c01594168fb308f4a0b44b98f6a33a4354873f272d0b760ed941681730b743ec80b900fe32c425c858b199212d4297945d0ebe19fc8ac44b999c232c43ec80b9097233241ee933b19ce32c403d8bad018602ec85e840713a54cee6708cb1097233241ee82dd017214e465887d900f6) (q (ReplayFast.packedGroup 6 0xc7411e925b03a21f7c16d81e7100e0ed41d0927f07ee4a0c02e8057009e022405483b30772003c07995ee8fbf02c40904489823603ec8fe43b5874249fc0068263000e02f4880831d047a496c0e880b100ae013c03087e30fbe201447781e905b60ed408e80f301f6139c04491fc874300341318007017a440418e823d24b60744058805d00c20fb408d8121005203ec16d83cb23fa079c2148089100a122218ec03901620fb4041801b023502f6006800704c6028405883ed021a543c1d0925b03a21f9c93f88c3063a4184043828f017a4f840419281003e0fc4afb40bd84164a14058805d00c20fb412495cf24e64a0c17095d303ce52c405e431d84164a1405883ed008e51ecae7928307e24a041d283cf0ca60c72ae7c5c50896151c32b84ac8fcf0284086950f001a001c14e820b250a02c41f683ef07ee576494092830b8a57743f393e10fdb09241cf47e7802e0f94320854689131f8c05443a181620fb4025823d0106005c46183ef2502185c1f241cfabca462202fc20b250a0fdc26492830b8a4a1a006d3f725160fec93f83a507fe4a0c0f0820b250a02c41f683cf07961aac300873b0a86140c27d9189251206c44679060800f0784105928501620fb4003928b27ee0ffc1fd928324fe0e941e783cb0d56126c300873b0a8d001e0069101000e49fc1fb928301c6418404383ef250201e4131820b250a02c402e83ed00be0ee405487e30fbe20140e7800b01ea23bc8c482e10a0649cc3c2854280bf001c93f83f72506038c830808704c6017402b804f00c2017c0f483a11002201407984e70fc60ecc054405f800e49fc1f7928100f2017a1d0c3f72506098c02e806103d220143f180a9076657ba006c00724fe0fdc94180e3001a41820e7c3ef2502015c02783b509ce017e0e781d124b6185c10c400d8162046c07c80fb2312068c8fe400989b214fa003c07904c602c403083ed001a001c0048087011241848fe80e325060fc494083a5079e17a40f4880127aa1fac424805f063303ec08d405f84164a14050805f00c24404a8783192bd60c761f683a50796082c94280b10af2151a18cc20b250a02c402f83ed05b60b849398785069e150c17d84d90a0604ac8c440b786320c4c390400d801a098c10592850162017c02e806107da0f3c1e98029074a10a494080a907e21f8c941884b0936151c3b4878524e60ce416d82e12b9d003603c826300ba01842f485f7016e10a405487e30fce201444881e9039e002c00681d124b60c742ca849b2506574c36b8488863b082c94280b107da3b2c3f6853f231213e4af840b787da0f2c1d29281016e0fc483080e3250502de1f685e907960ea41d0802b005217dc03c80a1053a082c94280b11d9602dc07895d7231257bc0e8925b2be257e42a185050e420c74a0b55f98a621dec099831d0e4157c629f85470a0a18fc390831d043557be13180a104164a14058805f00ae013c03083ed03d220049ea84e71092046c880950f021e17142a395eb8ed21e1419c9272abaf17a413180612bae07a440080b100ae013c1f683cb00520e8408d84e701ea4402aebc29d014202dc078807904164a140e7800b001a074492d87ed101716fcaf547ed84164a14058805f00c20fb429f854709b21da43c2863f0fda49cc10d884705f60cda105c3fd2506082c07190611016575aaf5c1b12511202e1fe9283041603a47db80e320c203bc932807907f249fc1f99281074a100494583ed1d9610a4221844d07ca182430986170d12496c40595f103a24934af4c5fb079d202e1308263249a17ec0ea81fa841757bc8c483f924fe0fcc94083a5009a0ff49418401251602c41f68ecb28f608f41218249048e496c926927324ca074418195d50852113c221844d1f6e098c105906107ca184caf4868884170174030828f010e202c10555d788024a2c1fc927f07e64a041d283ed079a17ec92685e907fa4a0c03083e52bd6182430b80e901de496c7db926503a20a3caeb55f7a50657d622583caabdf0fcc94083f924fe0fb4af791aaabe70fb4aea55d784c60834aeb81e8abe30174030828f010e0834405c0a90fc2202aaf7c3f32502100494586150c260fb41fc927f074a1ec4284c50907c557b604780aeabd70f9431e84a6816302c494283f924fe0fcc94083a508024a2c03083ed1d960f2c1e785e90bf617dc1f183e5249a18243b1861724b60744af59101029e056407e918924e60c0c107880b27aa07ac16d811eabd702c494283f924fe0ff4941844b250e113c0c28fb6abd3025c06055d7901220029ebc53d0c9612b23f6c05f00ae013c3f584e70256074417d821b24b507b6225950e81631fb41f695e7250602c493f83fb07de4a2c94083e90c2607b403b93d7095616fc3d753d78932575a0f6c16100ee07b425340b18fda579c941815b22020584939807707da4e5c9fb93d7094e1b2c37395c724ca493417080b0a7af1fb4af3928302b64f5aaf3c3ed07e20fdc940939724fd1fb603b83ed0a661fb4252928307e20fdc940927f2bab0e941e553d78896113ca8747eda7ae49fc26c81552312056c88080f502c249cc02f806107da575494183f107fe4a0494583a523560f3c30b85e90bf6496c926830303a20b8409581eb100e1fb2aead3d724fe14cc0b0815500ee01f41f68443089a12ac0f693f70a02) (ReplayFast.packedGroup 6 0x1232b21c5e10bce590ab3acf170eee3d12b39d6731c0218d470456738c5218b47015671895220bab37c021015d59b62f58eccacd7035c9565669808a010474c4dbb8bc2178c6de86291b75599e38a871b0bc617941f28512accb59943b887731e29599678c87751e95168eb2e8ed50b463b4ab2ed65d0b6216ac7a2565d9e7a169c79d565bacb65972b31c5e10bce090c0fe43bb8d2e0ef41dd5661856e1bbab2fc5e10bca0f3a57bc06f00f203a40778af6acbb3b442d78ed2acb716cc2da8f3aacb3112cb2bc40b079959561818e8a8b47168c768563b807258eab29ceeb1d0e0b8478c485d82b204821e2c06310ba0f12b28c40b01d2113c256564f8bc2178c036806b0cb959367a78ed902ee0604b1e8ec11d0e01a408c564bac96390c0bf8e84ac9706040c18e28ac933b842f58f0eac7b3d3c0bb963c891303a424456479e821b5c785564581d21292b21c24103f93d1e39a85eb05c93cd679a8f4709c63a9ab20c239043158fe23482a4ac7b3b047a7818103063a1c722963b81f6023ca2556398bc2178cb1bc07f00fa1972b1ac70f0f4158ce07784aa83ef1d0c0fb546b881251aaa08d4110a4d58c60aa8503026551ae11e946aac5f0e941e7486590ca22bab16c23b043558ae0e981f8ac53039c9ec56278c461f6430d56258c0e090c9d95623890e120c5e3562182b604629fbc72727ed587e3aa95faa9bf03b4a6f561d8d4a12740728460ac371fbc08d814f2c3341b48ca81af2511585e06f937aac2b1b9436f8688ac2710842bc855ca89f1c7ca2756118d0e096c12e9398ac1f1bc41ce878eac1b4f2404186570f1d582e097850eac131b1432086e8ac0f1b1cafd56058eb60c9a379d4a70de31bcc33a86f0ac071a9424c86e8ac03176c48855ff82a204c2afec71f0a9215549cd8366abf70e143d555f98ebe1eb20f4c22f03d157de2c987b0abe71ce412555f182524652af7c153026957ae2c7955eabcf0e14aaf544f8ac2109ca2755e5896a1432af0c58d280d577e10c8324abbb16340fa55db8c7a1b1437455d98d8e5172aebc8d7101d57562c89480ab031d6cac045ed8bda10e443f88c4a7570f4c20793aaaba7163c3d455d184860802ae7c40f07a51bd637d86f50df21c8ca639439061a13b4ae3c32f0a321e2aaadc3dd1235541e3b094b7858e1c82a58c25106a551ee2c6850ca7ef18d42f653e18eb60cf4a0141f78d5a07da765d1a70412234c422831085bb192416e862293c326f40aa813124fa13e418d88ee937b040c08288ef8efe1dec39048c381fa1fba0f3c2e103cd202e08281030e41202633a867f08bd200632e955b0cc51196232867908b9112622c84490d111fbe0ab811a8db71b8436d868883db103c35281ec8fdb1a8432f47e78e86181a3efc8750fdd18de022804123c10bde36487b083d3010c01981d105ee083440488010f8a18dc0f4462f8cc217f603e854489ef01dc2a2448988a612b2221c0e909550ed620483e8876719d433f84608657057c2a243238c4e37da17bc0330c5e189ca5b420b810201e425540b18c4e0f0202fc44708aa1a22027c32b0e320c8a003c3ed000e499402780ef25060fc41fb928124fe0e941e5800724ca013c077928301c241841f8928104164a1405882f70b72017a17bc3ed04164a140039265009e03bc94183f724fe0ffc94583f125020e9405895d101ce11841d584fb0ba502c60039265009e03bc94183f12502082c94280b107da0bdc18ec4fb0a7d0bde0039265009e03bc94180e120c20fc4940820b250a017e94495e12bcd013e003926507da013c93f83fb07ee4a2c94186e70956017c058804f24fe0fbc94083fb2516001c932824727c2005c1fb928304164a141f685bf07c613dc0fa405f8162013c93f83ef25020fec945800724ca091c9f08039220200dc7db83f725061b9c105928507da12b42e2805f2a0e4a1a027c00724ca02c401e804f25060fc41ff92812516091c9f0404f807a001c93280b107da013c17b82470106012c92d83ed04164a1400f95cd0092462494380b10796113418e853f0a8e1d643d08785065649cc18189bd009601241978303065627142b389e0863b011c83080491016462217bc04f04164a141f693f7074a57cc22183e309f613dc2ac404f84164a141f685c508961292006c01f0105001e1f680071f6e0034027928107de49fc1f89283089e03a414e80b10796007c3f6947a809f001c7db820b250a0c7427d85032512462417b804e8743525446e404f800e3edc00680b1006e013a18ec0071f6e003414e820b250a02c41f695db0a850bde06e95e483db17cc1e6404fa7c2092414e839e801b0fb494593f707fe0fec941927f089e5752003c3ed01420034003928b27ee0ffc1fd928324fe0e940f683ca800f0034003924d01420fb4027927f2b8e57a41d2928107e207b4941404f800e4934121803b053a082c94280b107de0fdc940928327c2038c83095db07de4a04105928501620fb4027854281e7041c39040bd81c60302027c20b250a13ec28195df25110036003924d04164a1405883ed1d96003493f83fb07de4a2c940804f0236090c01380fd05ee01862fc81fc809f1dec2808542801b001c926820b250a02c41f68ecb05ea047401483cf0bf617f49fb80fd0a024e5a003c0b1017a4404244826300c2003400380bd2202))) (q (ReplayFast.packedGroup 6 0x5c7e8de8218adfb038c252561da73254d60b6802c86230b1418894b506a5525eb7e83bea38f1d7ca77515981c223b221cc419087142e639c857ea0435554160953496ef1c4438b878a94f7143c3ac88ff0a1913de20283e488bb01ec27b42c994f60b2422e8dcc8c631d6cb8f445dae3a10842b1845d0abe2f9c2b184212e4e2ddc2c18d8d281a05945308a65037e56d4688816f02da512c31886a50d8e40561b086888c63363405d946f1b920e146c68db907360daca418b591b8e0fa4150863088bb158cb8e8b771b1a1084b9395b101fe299425d855508ba01dc85c901517ce030c05d902102f6414a85cc5632e3a108453284bb08ba01dca378b77238e15546c680ff17ce02ec061904f02f6407280ac5630842299425d845d00ee2ddc2aa8d8d2e4e5ca46dc80ff09c62f9c06180bb201e05ec8144b7788425c9cb9495b11b722994a37855d0ab212ec22e8be700ee4dec6c691c70b1602ec81f8aafa192138c85e42c994f62ddc2b182c90ab21c5c556c38f0f590b262b18a7b16ee15d42b98d7705925ccc7098aaf155a51bca6697271bd6147485c946d292e45649cb83e32e5e116c0129014a2b31b243ae85e30c46456430d86ab08b6118434483c70bee039404893d903b2228c079802ca92f38446d28deb1c2638341f4866107ba18b49c050b99b4a5c9cb948deb2c3a1a9436394970e2e1c543d2875d0abe1a2470683e92171525e6d28deb29de0e1c0618c03292e335ab99c56314f62ddc2ba80ff0ae635dc55782c92e4e554c3aa8deb2e52300c63b8da501760454b998e112c3a53bc0618387201e04a466b57338eaa51bca6686cb28da5ccc0ae83932d720ecc3d557338d961d543c7878b0e221cec2af865d281a520c80f83950dae406222ac455011e5214b61571bae36116a22ed46f299a0734b5c80ed08b95ca60a8972902625cc625e8558a92f04a405d903a88bb1174a4b8460ae5f117423086ab2c5d405635996ee96ef15d42b984211aed0b260af81cd00f6151c07280ed01be56c4a6685630aea15cc6bb84b501fe118422e85590cee1aac35984fb1c0e0f3c5bb8da500565c940fd82c918ee04540f29115222611a480a4a7b8ad229eab96c2cf07065c7ab95c5e50bc201fc1e7572982a2141caca855e94f715bc53d5727896a164c2ac54038676500a07fc15702360c6407f855e94f7158c0df856d1ac6108453d8379070e0e146618d1b17de1e540b382c511c2215442c94c70ffa5c9c2ac9481096a376cab58dc2ae4f160c0dc8d94ae4b009401484bb02e2157a8eec2a121114306389832694f7158c2b68d63084229ec2ac855f0b26370cad88d950b4a4304a77961d0d8e1a9438a875d0ec21a246ed8907234642e604d83dd0182477485c50c19b2a377ca36848321815c8e0729721811e4f62860cd95281a2fbc05d90c094f715b46b1842114f629e42b18717096a370cad894ef1b2a377c24197210aaa57f468d816728da48ac1bf8beea8db03b4a3684aaae4336542c3855d2abe3784a068bef0a4202ec864571f86860c9ab8ec5770aea35629bfd0c9271211a49bf571b8d664f6423257198e2e1c443c3571787ba18a448d431582a60c540975715a8ea22bc2955713810201f429f40f3821203ca139c2730d115c4602f80aeae1f00d41fb9474ae1b006c009815b0822020ab85c40701055c2636584a2ae0f0b8419c570580420302b81c5c702be151a3f5c4152e0104ae3f5812a8fbf04ac3ef83e0ae03057cb5c56ff80424f62b7ec8650a4d5bee30b821aadf310141f156f7881e0f3ab7ac40907cd5bce3688492ade3115c05756ef81ca4f62b76c3a508060f2ab75c40d0a7d5ba61248082adcf192c35086eaadcb202c09856e386360c8439056e1880e0f8ab6fc08d01ba02bab6ec0f902615b6e20885cb0a8921be07d886e85931cf416484f4adb3004c00d8082adaf004400c8082ad975b2c08d56d581fa046ab69c07700f6151ab68c80b2d655b3ea6988cb28bd5b3608e96cba80203f2b64c45707954ce602283a326715b1e124865ead8b0bc47cc56c38122024c34456c189fe5af2b5fc41102aa13fc29f55e9881e57a2b15c2372c5559863539660ad7b0554aca56bb81ba4f62b5cc03701ca020ab5bc3ef07460f7c1df886110d95ad613180a8ad1301dc03f84ab0d4a1292137c2272d110996132866b04dd5ace0aa84ff02615ac602196af8faa213c19a56ad901a083a283c507020a04c2b55c10124f94ef61f483eb00f60094060486f82b6046a111c07b277907ae11181d103d5090612482410c010006437947500020f7ab54c6a508c55a9e10c802301815a9601a83f928e957d620595f4ad47138c75456a18bde22ee45d88caad3f0254a25569d9d7a16c475c569b8196397ab45c62d1b9d5a2617f83349b07189c6c14f2bad123cac1fb8f40a9e75a2ca798eeaad33052c0a18e82ad2f02340605695a8ea1ddc4268338ad27056c2a3569181b6033472f568f881a0f3a191c5e10bc637ec1918df0ad1b053c07c811aad1708bc1148edaad130ffc1fd8f22ad0f034406c8e3eac87115c1e842f385e6590ab42d6851e16089477e5685846608a477656839d0616c473f56819d9a05cc75a4e6b9cf6138c735567f82ae0482b3ec1872cf71fcc42c4dd99ba6189c6ec56799ac235743148d5aacef03ec08f448d88ce) (q (ReplayFast.packedGroup 6 0x10342a358418812143a25bc5110a1e12dc1f2583f8e7e181ac1ec75f276d60ee2c19480b073125c1e75837ace25dcaadac1672b6960d62c9945cb0676064a69582598ce314463884b10a3a1d2c2c59824b06302ec2c590c8b05f42a48e78197250d60b620583d2b0571b2430d53bba77610e2300c03d0076181a0f9c1f30c0114363af850c91db037c476582987ba5b3ac13c42701655f7625897dcb04b0f74275554f8962553ac11c42108c155fe2ed957eb0435b0c05957d788c25f5c2315453a8a6607e3418720b01b0b14397980ca8a70b2ca29581d8e5e1e4cc0dc4b12fc16066337870706a56036258980ca6c31b549b058178a621d64ae258158bd60f02bc7c73b2f1d604e388855eb02305e47e051e38c4e478ac07c7570c35236e20c88daa0f31a6c3619078b01b1d4c87d580b82e61342c04c04b009a188aae0c74d2b81601e0408218b00b0824473460f8d7218b43a4860eb0071d7caf258018d5a180abffc82f0bb61d3c3ee57e18bb65f82bfec0772cdd5fee07e811e801f203400757f9913620dabfbc47f08715fd60798170afe75254b0057f18e92183246fc4cd1136237abf7c4b50e415fb62c695e4878f00ac1e3978eafd70b4c016554d896255329fbc3bd27ed5fa62548892afcf008408d57e580fe01f433157e382e64892bf0c74f29855f7e364875d0c395f7628e84d0a66b10341e553338b16471289ad333226a4cd2bedd2b320de06c48cb57d58b1e584a300c7e72faa1802becc025005205c2aa7c74b2a9d5f5e24a83ceafab103c1e54d7f8d221a346bf53e58d4a4f92ac1c74d2b055f4e053869f04d55f4620c843eaf9f44a490b81791fb55f3693791f9034e46128c5c69f11b5418e83181b123155f2e8c881b120d10c560808314af93119c1525333a66a13142649332aec741ac8c981b1255d49eebb1927aa26b44d42619138a4f749ec8c381b120bd5d8ebb191c5033e40c2be3d0d5221a06c480957c59f863d5c0d88f8aaf87067c81757c19c4a5efe70d86291c415ef631a8e22af77489493c81751fd15ee6b6180aeaf5f039c05a57ad8cea19fc22d5519af5a5ebc0c09518af6f18fc3ab861c83e707cc01657b5af1e5e541e557b38052047abd8c6010c0a100c1d286ab07955466bd7817b23f1543ea8c950f0302060c7bc57afa1ce05dc87e57ada4da44bc0b9921aaf5744ec91281791fd15ea60ad811caf4f03a4b9057a582aa04c204ec09d011e118299ad3412276131c99a57a3adda4ecc2049624a8e751cc343855caf43147497f579fad764dec07183b2af3b1c7c1af855eaf374ffc93e8516af331984300579787965896b12866127655e56bc78081081e07e430057938d2609aaa27d611289e0d9abc8c7530bb60f74b6788df0612229c279578f8c0e58940fc578da92a517abc5c08f01655e2615a97878d4e1bbabc2c81f1081522621086a529115e0e6b080a716c1514e38f82cd28a61582bbac4bb084a1562908c20924225dd2bc0c24f2a495dfe3aa87aaa9330824a4c977d8c52469abbdc40907c5577625a95dcaef319d4bbbc70d0f55575e150824f2bae09aab50c68d0c4e5a84bba54cb893e532abbac627234d51c6475881f0d7a02ec14c829b0dae080ca388476aee70b0ca5654b1858652c2bb8c73510ae2154a6e88330bde1dcc172568b8c6a5a2a339c6c30ce504960208124ad9f176cb6753d7882a4f5a006c03d0019525e1fc9496a6730fbc99c4001808a000216ec71905b90f6e2b483daaaa31d4caa84b218ada2c821d6c04d07594bf634892fc87870fcc1e1462f882a18ba765c7511d950f2635583c8ab3b1d4cace53c180fe4f02bb2c6c92ec914b6200852c88ab114c22a56b581a65ad2bb7c56f2e395c962129724ad4f0384b5341e7845a079a151c583054554a62c49528aedb10342a141fd848607f2b99c4092e6501861218060adb7057cb6d56dd829e5b72b5fc5bf2d7d5bee11e96faad931034b644af78cee2bda9fbc68d27ed580635f9600abb71a84aed4509880a1422ae6c40f2b99578e06495e2aed715d49fc5321847e4c82adfc0cf2b7d123e06d848eab73054cadc4b418d1e2d02479c75b11e523863ca88e09dbb1d8476e56bb811a5aeabb4c157063158be201962eaecf1034b2f42f78eba0bdaa51c74329454e5e2019396a5ef101497b51c183a647028d5c4032355444601d9110aecb1d74b135763832e066c84e575d8eaa5012335d75d1b8a19ac5ac869d0d3e37346ac975f8e7e092a335c66b12230dac688466b9222215c1ba8dcd0d1e3724363866b2ebe0d4c1bc87ab0ec2523c65c491186ea37343478dc92eba371434582b50d8e1bac31e8dc71b1a18943338665292a24446dc97618b265762bafc2c306e23172baec6990d2a2d641ba8dccaeb7192c39d94e4aeb30dcc6e657578eca188abaac29b0ce211e2a55c4150a8d219612294aa8a53104c37382470cc50f0e0a083a309c60f0c4328528aea7534c41e830aaea30ff406d87c4ae9f03a405a574d8822150aba5c40507d15d2639d8600ae8f038c9bd41fd8bf607f2006c499094200341e55745829a5362296c14d0eee14b2002c005077d5d0e0739720ae8303b40e6573f81d2114caf6573d82be0732b9dc6cb094d5ce600f83ceae1b056cb86811a874f0e9c1e557378eb2145ab9ac09d01361a22b99c61307c9) (ReplayFast.packedGroup 6 0x1de4305830ea6eb4dd417b8305288e1e4c1b4874d0f6660f4c5d5375860a0dac1b485932906609448485750f261d3439487992ed6199c5838b6305824dd2c12c729106650e4ab29824b17731cc160857529715d4e2ed820907025d4ac57c6750766118c20584aab1430e042ed98a0b12b62bc601587980ee0af2acfd89530d95596199956492df08244b748fb91f655529a3c15d039923eeacf8908860b61e41208305307a3314258934719a6520c668862d0e92176c47d87950e5262eca6988cb2c0232bac5dc2c306e63082c3cc30511f60dccc1e8375058a1ca4c3c8333022a0b9c41784a906fa5dcac3cc2c50e9a0df4c3c54b99c12379c63981150bb652e2c5cc7110ab162de19998b6b0b7380c6b993db1c114d1ea41830506e61b2c47d8795048262e49a38ca318423344c2d85730586176c3a48cc526eb0454a5c53478e520c1447d948306e61e543a682c526ea0ccc9a392990ac662ec5fe91c70bb60454a5c8bf0b1770b141bd88f5316f62dc42a534791f61d3418298b9238e0df49a358b98496620e38694eea6eb1e543b49469238e160c29e937518cd61e63b4853d0f2a1ca46338b07096214741289878a68f23ec182837529060dccc4187690a7a319c6388c6f268e147431495cf26bd62de4199558b1070ccc16298831c022dbc5fd94b1316b082442a94c70615620e19982c531062dc4a4c8aeea68f1da429e8c67188e31bc28e83bd268d62ce20284a4b163097cc53c02702e123ee18282410e5232443a694831a56629c696862d307a347428e8bbb234e0dcca4a988f11f60ccc3bc58a7860a0904648872929de471c1b9870d1a3a623cc2b84b10a3a0ccc1608563022a61d21e4c24119220dcc61a82c106661d343948209061620f44189558860b0f2418298b10482629ac58c3c906fa0c12c57c7b317fd629e1bf8ba6860b0f241828d30b13f627c69843058f2660f468e8305313d5e464058136860b12c41208c910e9a1ca4a3494830b0634ac68186bf07ba5e44aa883052f1b5e344524f1d896a1584c539406879309043b483c9307a14f478e8cd7198a15d428e935b0f66334ca34854d02ce48b278ed83d29063c743ca87290e9a0b14c588deb1c1a12c4a69883d119662bac58c2c5307a520c3948575301a5d446f2883d119662b45f858af980662b63a68209234e1dcc1855751a7521f1cabb835289cf139cba858ab8c5a62a647094c1234d629e2108580a69b15d4c0643c98ed234c42ba94831a5660f429e8d1d096214743d9935b1a5a1604a7794690e1a160c68186bf07ba5c5c48d934d1a5218941e4587b8d4261eac52c4130949628e12998a1841219cac4fc7b31a593c763b4853d0bb63c7428e8de4a3171e541288419231562761999558a7b71ca49ed589bad56145ac4cd4430535625e11e821cb12b08243075375858a1474258874d0e520df4aa88f1d26e9624e316860cb123226c268588f86da30d2c3bc6990fb561ce5fd8c6f06fe5dcaa7cc157039909069db824130e653e41b687611a3a12c428e83870f5a520c3d58d030b06624469554f9870e623cc3b82410c6a1a34c39872931260b0c08a94f906ea4edc1208b630ec21eb4a4184b10a3a1eac5a5858331222dc2c49d3b70482319c258851d0ec21eb4a4187ab18a2160c63898918d6e5c5ac23c1d3308d53f634682a12b0a53f4a924241b0e60dd412053b78ece0e1c9db5795aee6319a169c2c305d10906c3982d304820db46944241b11e61cc354873f30ee1b2c3b482410d521cfc2f093b10496624a169d88f05a62dbc637825105861e543948769070e520cc1e8bfb1c0214f46f1837f0e9212c428e987885a761cc354873f06a261dc36587693122624c120d2990bc20e1c3b094830f5a152439082d305a25e54b8f807d048204c402758938bc21d9c25a872105a25ed421297d930996246baf9872b11f0dccc39588d822a0b0ca7cc1e52b0a53e4174588b965a1f246795889858609440f283592ce20ba2c43d67b031561dec39836d30ca34b41c39876a76312d49d85885ae6a05c2a5cc729096214743ee94b8b1071a6416194b103ca5dc2c40c4a9117961fe163833b064961f6afb867f2e4d61cec398761070e61943d587ad2906384435b85831c1a18b46d2983d1bd612c428e955ab0e70e1cc39587b8c7a1baac39c7b330f61da43b0983d29de1eb4c39853d1bce368469682a30a3a02ecacd8575281a431ac3dc7b330ed61e678e93c4b0ef1da43b0983d29de520cc39853d1bce3684704837f0a3a0f7405d934d277a429ac3ac4d12ff20b9ac39d4ef17fd61c635093b2afd71c7cbf584250ac161be6b28d9716c651246f35437854250dac36c72918e2379408a97dcb0d718d4700586988425c9abccc37f0176429abcac1f92f2a5e62b53c2392d4d619e11c82bcb0cb1d841c394eeb0bf617c62357eb85a25faac31d83d306a0d74c30c67f3099617e639847f18a16176059978b0126157ac2dd76119a56166ba797af0ddd615e35187a0b0ab52344785853861a2114454580b858a5674258980b11416146258984faa7a2152a2ac5db0d7e51520f9c60103e50bae1758720b09b12d42c98560b0975c9c33f9834b093097c34455f78ebe57dac19d2652366065c844580b8f2a4ea4c19526182ee602a3b2c76524c1611e11b8218b08b021c06480a8b087))))) (q (q (q (ReplayFast.packedGroup 6 0x50346da8c13316e162405d946f2e064322c5ec1c502ce162447093cd0371602e25898b90252161c45487ff036d57062c481b886ab0d54ab0c5752ac155fe24c86eeaac31ca42c781f5095e1c5cab095c0813b1084bea85790d8e1264352809d08c21bbcbc4962886ab0d5425798c286ab163c39498bb2bba0b143ca9481317a5f540fa81650e2e1eb41bc8355301621542c5957f1b6163261be98c4b17b1ca4162879517f237e4c2798bcb18f0decc06580b86fa1ca43a6980a9d433d0ca788ea0aa771a74a9d58c58bb64f12c61c58f03e961ee03f987aaf634704bd858c18d8e5e22c5fc79506fa4f1460458bd91c20594bea58bb8e8215fac5cc5872aa162de6098db5038a02ec2c4906cb157627cc5597931735627ebc98c80990b60f41bc876905f636246098e2111765e4c70d8ebb190962763548600b0d315f4c344ebb8e863aeac4dc7cb11c110e61de8438b13318f4301567b82ce52b4590d67b1641625603b84a4b11f0f4c1d753bb88324eea21cc47d087161ee03b84a6a95b0b141be94acb0e70824c4c977cb0df1064319586d8d921874c15820307aa0a6cc30c477111620829ffc75f0e42145c9ff8155101604baa82c2c52a09616e2c895d8b0a7094c1a958378baa1d7c2878405096d600e12a9416874b0e941e657e98a42370a46dc69b11b55e8633f846285cb1c9c162833303ca52c41728854a75b121c62048fda75223f246ec8dd0ee24eb2bb8c1e50d325dc2bcac55b0aba1c449675793b06e56de39482c53139567e33c867f0dd506260c48858ab2701e403b834e8fa31f44135559189321bc2ac1d495234d237e2ec83bd11bd55961ea8470a9730a84ac843058ec61442120c72904820c141bc82e729720db41ba837319222c6c61094b1022a0b0c42a885910661fcc17481e5199e1cfc94c85630496328c0538167031552e6173824119ae0c141bc8729070a2e9c64882530aea4f8c0b3869d0d1e0d5c58d8cd310aa0dc43638897184260d408a883b198951de12782a12fa54f8e2ba93e2a7ef0cccac948a7b0c260d2381c6a103e71d0c0f943c984a6029c15083530fa25e4a187c7170f510b9e187836d0e060c3c354873f0e9a0c141bc82410ed20dcc94c824b06ea0e341c585631d760b9c1e488a70f2a0b14129835310ae215443e9495112e50e49fb959f29714fdea4085832b3a61ba453c7690a7a30d45968d2d1a3a0ccc15097a087930c3c38186a906e60c143b482410e7e092c75d82e72532158c1c683790d8e229c1e4987b0bb66064bf4986c9d771d7c2c984b5306a5764a40867f2f4661343a4d89b30050c3e18283850e9a0c141bc82410e521da4187989f0f2a4fdc29e8ebb0e920c141bc85750f6660346f353f7858a164c78e948102ca6254470885710aa5254a6398ad1c121ecc70647498e9237aa789c7292ac90c3e182870306f21b1cc1a8ebb27ee1e54129830f269a3c4a187c2c50d8e0c141bc830f291d4fde36398350e5234c468e857509621474a3b959d114222549fb883b022a30d2a3bc6c7306a4dd69ba8d1ca7ef15d444a87c7099a5dac1d894a316594dd62c58d029d7756dc601474982ce12c428e81290e924f12421c2532fb91c0e9ba836d26ea1ca41b9870305ce210c6948c6f058a62dcc394843860a0de439485d91d761e5416293c51086164cc1a94810cfe6134b9381650afa238442b94dd292a616cbbe93f71ae13aee3a6830506f2623c19982c1293234ac3649481306a160c68e959d0252614a173c30506f21ca45dd8b91058a0b9a381c2410e9a1ca43b486c7306a14f445385d90e0a1c0c6948bfb1bc6059c28e81290e931d2475d48a7860a0de4394947707921e5416293c51087319cc5b979487931d341828379311e34741e48333058204a4695830d2902210c2c188a72b3951de18283790e522eec5c88bf10f2a5dcc258958310a94dd61829375070a51dc18287290e9a0de43639835317215d4adb98bb1a5260346f158bb8aea1a549f186950bb215d43c98c351a3a12c481055b78aea2eecc068bf0a6eb0c149ba838528ef0c141bc98952b6e34c4c5c8e1102ce094c2c986bd11c23694a4088570176383440f9476ab6f0c141bc87290aea1ecc6968e03058a094c34a97dca6eb0da418283790e521b1cc1a98b90aea0dc49ba8167301a2fc4adb89cea6eb34a45dd8d1d165a4dd4484976aa6eb50e4a20959d2efa4dd2c5cc30506f2381c6988c031bd617643ca93c484d3093c150826885cf0ccc08a983705cd622ec458d28b07762e43d053db91d611ec23b4f13860a0de43b4853d1bd6147478993c584a60b143a6872909624f1245dd77d11764f6a789c5d91e26381ac12c103026d3d2635386ea861f2154a638857292a207c5f88d97053262b414e830e9e27176c70686c530f618f41c88f490ee63c4abeed48d06a554eea9d948da91a1e629e1c6c530f54dd6c1d8d2a91fb05944704749858a05948d188e11d3a4f0a172c83305c90c3ec3d8de4860b0904182830f0e920db466b4749861e0c1412087b319a6471c66284b10a3a471c66294470b06520c66887490d8e32bc35f83dd2e2e13ac48d8ccf114a189435088eb0dd22e9c23d80bb08ed20ee39497dc861f0c141b4836d26ea31dc199872905820454173883911fa20bc447883b0e9a520c706983d1bd612c428e812909de) (ReplayFast.packedGroup 6 0x34cabadc43d1a7e1ac469587b71a76575e3aa85932809569643481268d6310f469f8d150aea1ac461c95571a422efc68380bb0b16163c86688cf219a569c2e9552790d224243cc54798eaa3a0636395d28d63345408a82db087a34fc2ba87551a0e632cae9858f1a4219fc2c5855d2cee459a21ed8a306e630e421e8d15038a15a435887a10e1a1ce469e87b91a7653bcc32838f0716325419992788d6310f494c8d331a2a1abc3589816887b15f467b843d1a6634541b98375302a30e273ec47d083251e221eccf70af634ac2b18d150d521cfc73e8d3d0a4a1ee469d843d0d8e12c4c1a8d209cfb1cfc2f08cf70af634ac68a95a51a761a44243837306ea549c3aa8c3916625fec5df8115014e341c2518e7d1d021064aeb55a599ee158c68a864b2b4a51140f0837306ea5d6c61c8b31192a1cdc08a937d058220cc174549b8d8e1d54a4d58a3b07634aac4fc5891a0d626e20383e6adcf02540b855278d7a2efaa4dc6a10c965b9ca9385ff0dd2526c3c45891804204c2b74c4132dd156961d883bd10a234ca21ec37318721cdc08a84d1113a1fd41ba8b31014e10f42da818c887b029c34f87c90e6e045469984d1113221f440a8441087a0ec433895a4b0a3088c46f583786861d6c3c5581796621f2467b58158f922cc2c05c2c10e6e534abfcd85b0a6234f469d87b30af634faba8c531306d5d0e210984cad6308e4b01c1d9282d576e4758478ab6f09dcb155585826a04bc3ac880aaaff1a8cabac7390f4154863c184f90e4153fe13d9742a9f7055c08c548d85ae0d9a9e2c0b3016a5e2cbd795ab004201dc08e9518a77f3ed40c290fea6fb029c34f93bea66f624441b51db804201dc08e4fd98c5208247ec50c98d4a55fa810c3fb30290f1e35583c69e871cccaba4d818b1a605a093c733024d35fe34c95849aab1cc48104b0b80665ac2582c0790cc51ef634c958503ca53ea31ec6a50dd50b9e39482e70aea633439490c905ce1ecc3da82410c7a15d42c79481058a1ef4a3483792ea2603441e88cb1ad262b45e547bd9ad6631c5e9463d85ce1ca4c1e98350aea0de433f984d02ca18f434d948d29fd18f6c1e837905ce1ed4120985b0b1e52043d990c91b02633c5e942e7a1922c2c6bf87bd05ce4f0c31e95db057662ccc1542e786a22c2c58290c90f7a1604b9282e70ad214943b486c7306a14f41f5937d12260dec5828b0b0d8e60d486487bd05ce15a42c087690a7a14941a8972507d64df44898f430f2a4f1499b491397f2303c1ee8be28f7b35fc2f48b0b0d962c143a687950b2a163c3de948128d2244c1bc93d51aaa15cc8ed82532a4256dc9e285db313e059c094837111c22e0c42b8815062207ac9d35521a3b62c2ca34837929021b1cc1a8b05266f633c6fc51db961652043639835160a1ca48ed4d55961651a41bc948121921b1cc1a8b051b0a176c6aa4ebb91d654a26bfcb0b0d8e60d458290c90ed20d4499b858f05ce160429e85250ad25c947a183d126da35fca4183791aaa0ef475d4d7fa1922c1458593370b1e16043b486c7306a14f417385250ad23d0c1be8167038a3554c058d7f1be54cde58586c7306a2c14a4094692a420de46aa85731afe3aeec5f8df296172c14864876916163aec2c782e70b0214f425187b90a4a15a49c38d8908fa36d275dcb0b160a1ca416294811d76476c1bd98cf313e38841b883c91705476e162879517f2303cc2894ac9d7752045858b0521921e546c28bd7319235ba642c47f27752c2e5858b0521921da417d983d306a0de433a867f0d923aecc26816531563212585cb0521921d3416287951616476c17387b90ad2362470d98d11bf92c2e2c98b0aa3b72c143ca858f29025484585837d1aaa15cc6bf8c09278a37ca6bfcb050e9a0b143ca88dd096237e445d8bf89aab2c14864879517ae4f146b74b0ba1922c14a4087690cb21d341a882fb307a60d425a83790cea19fc2b08c8502ca5f64a068d7f07a22c2c8ed83bd0c6a355485a93730726067c94a51dbaa421e546048e17314636aa6aac3bd0c6a42d49b9933703621dd48ed96ab26e12c2e3ca8d8517ae3554129820931352c16c1d8b0b0d8e60d41b982e7160a580cb3d97f8960b60ec1738b0b0d8e60d41b99603318a0dd458257f9a19263146224b0bb0760b9c3dc837506e62c2cb3d97f8b1a312c446e4b0bac062c2abfcd0c92c063132adbc1152b6e5fe441d5513aa264abc88681851f85633e3a69505316a215c3b99582b16b0b14c5a9504b077163c2bd949d0f4260ec386867f2ba552762c786750cf25274ae958cd8d361e64bc98902b19760d433f8f38b0d354a4c348884b16f19fc2ac48dd8e52237246fc411094923762ec88df077a1a5c46e57778d4a1b1c24c857f0dde0e34bbb5869a7525412c15c75d30554326b0190c8af2712a4a56560386fa5e4aab0c49908c211941d9841f2dee580a864d0c90f6a558412050c986aa1da4c5b82e70f721494c3490c918da63161be8167038a602ac34d8b705ce14943b498690afa14f42b4837d038a4d6c1c792a8b16f0d543ca98b72bba31b41be858f29023204c628b9ab16f163cb81c4210d5e15f4c1d43558ed20b141aa82e70f7214943da837321920df40e2816730162fe4470885710aa2164a4a94c70ffa62b46fc94810b0606e46ce50c98842164cc2697272bb2)) (q (ReplayFast.packedGroup 6 0x160ca7783790d8e60d427688f70d2a176439e872310f24f8c5fb4c9989da41e423986c711ee176439e87230e1a6194a0298351966160c6cd8d9310f2368a276c4730e1a581c83c84730d8e23dc70e86950e7a1c8c3868d191a5e159cc329405306a32642c18d250a3612c4094875309da55c4450507988e63a96363870d2ba538661de86970aca386270ec4730e821cf43638de111ee1764391870d30ca581cae99405306a33ac6a28e130b0621e46ff4e1988fa4eea702c16706ad3766bc684f29a7b146c6ff4d3782ca4eba43cc4b10a3634ca239cd370e7a11cc1b48d4088e734dc43c84730e7a1c441b498c30f6e34ba69bcd3710f211cc39e87111bb234f43db98c31b9534f647b837f1a7a21e26ecc37f11ee21e434a873d0e464f8c6ee4dd591ca42b269ec6950e464f8a69bcd3708e61cf43888d3c9b17189cb004d3db186300269bc8790e7a34dc3db8ddc9a6f21e447b86950e7a1c8c3db88839a42304243cc4730e7a1d0471288831b6e1aec43c4d338f2a0b1409487532a4521e639e8741182a21e41b48d4490f31cf43a0870d1b6e02ec38898c31c2616241bf825310f233aca01987f0246080c14d88210ffa059c0de48838e7a1d043888385070e351460a8ceb1b6e21e6c6198bd1c25143609492f888e71cf43a08883182a1d0439e888311ee1d0c3888db71c4a1af46f08d8b077a1a3423f8419017621e4a94847508e6384c2c1858b07aa37fc2869481319614bc2e286591c460f4c313936a90f3221443c85732fed220e441873d1ac223dc2ec87231b262fb469983691a3134ce2bb907897ab03bc25348839a7a1edc69e88f70d2a1cf45ea8d750ae20ef46d197f70d7611fc20c887b10ee21a444181270c4a189c6998e0a97ab15d45ea4d33a90260ac2c1956497ab1c3469e88f70d2a1cf4391858f0f5a0de46998dd517aa4f8c69b4dd58d2a0ef4bfb887d12161e62699c70d0f5a0de447b86950e7a1c8c5f093e31a6534f647b86950e7a1c8c3868d870ae20ef469e890b10fa36cc20c8439087e383c2c787ad014e0de46088b8527c60dbc6a04d3d8ae223dc34a87230f3134de1b48cfa9a671eb41c28d0a9a430dfc9f14c078ae2549c0934a7b857a0e7a47bc73d14f61d0c6e988f70e461c346908e190d1e1edc702858f180e1eb41b4837927c634da690c73d14f61d0c6e988f731060de46904d2ba7521f1cabb83569a430dc41b48b7d1a6e341ebb5816730a929ee53d874311ee1c346834d158d7a02eca5c848330c1341e3d987b51ba23a046e24cf78842158264ac6c92ba530e6018803509ad29ee3868c390482574c53d8c390b1e090253dc7430d8e1c3447b83690f5a0e1c3d98a7a98731ed447b4a7b9a6a0b9c66d48f78e861cf43a0870d1baa387453d824111ee53bc3dc8e1a977f1044b194b31a912160247bc385070e23da53dc7410e8629ec1b48d3894f71d043a18dd50e7a38741738cdf140f1c34a1448f799be0b9c69c488f9ba237743148dd68ef35a2c6ec46b19bbe378431a8dd4887b18b43138e1c85fb10f469f86b10ef234ec3db87b31a5634f43aa82fd0ff232541a18387111e557c38985910b7a16e41928327073e1e3c11e8219272a009c03f81308ff30bf421e8d3f0ef234ec3d98d3d177e1edc6958d0701760bec3fc88f71a42162c0948a070b1e282681f88cf04da479c36b91b6940f04d40aa807f00fa19743c748f78ff20bec21e8d3f0ef234ec3db8d2b0f6634f435897f90b2254749e08a7b0f1e04bc20494588ff310f469f87791a761ecc69e87550f6e34ac3fc8d210b22506217ec43d1a7e1de469d87b31a7a1d543db8d2b0d62178439d888f192a0bf41a687f92b0a34842c8975107261eb217ec6b1087a34fc3bc8d3b0f6e34ac3d98d3d0e76223c64a87550f161e24298865305fa3482447c75506860e1c3c585b92abd0bf621e8d3f0ef234ec3db8d2b0f6634f43aa8d070b16345425884d90d621cbc3c982fb0ea604a410e87f90f1614642dc853b09da04d445091c51d4a46bc17e94d28ff310f469f87791a761ecc69e8bbf070204a43a982fb0f6e34ac683858b1a2a12c426c8793065e0d341a3813518720b04186883d3016163c7524779887a34fc5038a090ff234cc3bc8d2b0f6a3a8469e477996621fe469986a10d62158c68a843d1a7e1cbc5038a0930b634842588ea11a7a1d2c28e9865192a5674450888f112a1f1c47b8e81099a1c341d893b30c4a1de41998c3929465d6a598d89f1a56605cc2d8d208ff310f469f8d150ff234f43da8d2b30b661943638d21192a12c467b978916624dbcc0b9550a6df10f469f8d1511421f1cbb54cf78ff234f468a843d1a7e1ed4695985b1a4214742f486b10b8a16ec24c849f1a0e33dc1e9858b077a4dba3fcd75d0b06539c1bc86c70eaa3454ae985931a0e34ac69084b10a36619464a8bbf02521d4c05d81c50ff213b2750c73b29351ac621e8d3f1a2a1ac469e87b50f6634ac69d985b30ca348464a84b10e96147409498151d4213b4c0bc58b1a0d605621e8d3f0aea3452750c8a10f8e10f469f86b11a7a1ecc69d9865192a1ed4695985b1a4204a468a851d0e9612c43c98ea1301630e41b8975ba7f22cc2358cd15087a34fc39786b11a56159cc4f87b71a76619464a975b1a4212c428d81290ea613b445088950f8e13341d8885101d6) (q (ReplayFast.packedGroup 6 0x7ce25d84bd0cf207ca334c7513169110638286f70dfa1c1c87d443b888219a421d4b758bc6178432f4741a906086214ac6bd234e082436982948e0330043808859053e34bc3a098529547128c7bf4701853e34bc1628cd50ec20b0c63a87011546383c4688c010d7a0e1ca41987f307a368c7058203286a37a2553c5d90f2a0944c3b4aa390b20a7c6978c0130ca541466a491986f6541410494f505291f5614f87411a5d0cc6124834e8617090c0fd429f9b962424a63890b292a207c1b48c75123234ec1b58b75154e2a8c600824f070a566ca418cd51c160b0410486c1234e1d4447382950616517c11983f50f7e0a7c19888e90fa9372e1b68e1306d6372c5ba4edd85aa096c1b34d75ad8602b2554cfe302ea49ca48cc35d12312436486956892332a94554816d02de512c69d89190d8e57dc6f48edd19aa468c094836d288e384c2a691cf0aee0d849f28d749dbb3b7448cce0f06da384c9ed936f1b460d8448c53db86d231d41b68e131802383c69d836b16ea61f46d185632972506cab4536f99aa0dac5ba8e0f18020a8469d8de9234604a48d99275206602ec6d152618d7e50d269dcda306da384c1bc836b16ea498469d94ef0d8e511cc3287190e2a1d7c66a83671bd2468c2a6812927ca35d4bc58577293d34ee1bc836d1c26498470789191a76335248cc36b16ea0b3ca3e89191b975dac6e549199216207c48c820318021aec127943692331d84c1e8918a4c31a0460083812b1a3352752c23d009d0ba639b811505d134fe2bb869b2aa934ee1c08c00940f023c01647ff841242123a0c37f18011ac6048803b00720be20f9c427084207ca239c75d0d9260acbd8861c81231c343ff80910d6211cc3a083691a1a0b9c65a838730ca1eb46da858f0f7209023ffc6b10ffe11ca47bc3872805024623986b101221ffe3da87ff048113ae83481af2321024623986b11a76147425888f70e821c3404884eb0ffe09042c287b9140e350c1c28ea489d7024435884730e1a13ac740824089d71c34a7783870e1a581c23995230d861c343a086b11a76501447b851d0962160c50394ef06f21d2c69f8c9b017604a4c5c87fb114a0f54475952926dd024623986b11a76147425884d90e9623dc3a0870f0e1a1e5417387ff048216143dc8a071d4a498436394272a46339405d86c304a6549c655936f27ca0f549cb84eb01224f6c45254279a761c343a086b108e623dc28e82410f7212c42c28a07070e3a92930c38719d13a96a4194ef1c41281e35f97168fff281c38686b108e61ffc3d9926105ce3a9474083691a113a961b48d3b0d62162c23981292a9e2294a4a82e711ee1c347528bc12ba65df436482fca4c31c3423987ff0f663a0405c4c95902209aa3ffc70d0d6234ec25884730a3a23dc3a095230ffe32d42c586c32e2e325467247ff86d21ac469d84b108e614743a0872305ce34341c081290176162caa788a1115222543ff81bd24c206ea9b7c6c70e1e1c34a4d862326de07649f24e198bb2386270ec6c301761624baa4d3ba84e1ac423987411a7638741b494629c3b34eca1386b108e61c343da87b304820da470e82e71d02332270ece811a4534eeab294270d6211cc47b95770f6a1ecc120985b0b2252041b480b905ce34ec45d8e1caaef0da423986b1284e1d0447b95652ec255dc38887b904821644a4095ad05ce34fc45d98c319f956b635e868d0bb2326c65a879504a6630cc658cab0ac60ef464255778d6211cc3a083692aa15596a1386b108e61d0438695652a461ed43d9824130b62eb41b482e7178155965fc87b317ea2e9417396071771518ea318cccaaa333a41738d42aa471ac4239874117620b9c1b48bc4a8c70b9c6935427870e1c3423986b128c6509c1205463870e620c1c3983d08e61ed423987410f7237f239ec6c728c51ac623986b10f6a1cf26eac56f2fb91cf639e8d8d17ce1cf4a918dc90d8e0da4688870d04a653bcc3287a9306a0de465c80bb0b0637546dc5523aa461ac239ec70d1d021cf26eac2c50252059c97c473d8d6211cc39e87b317d51d0e0b38577139d1cf6386873d06f2509a39ec6b106d211cc39e87b31a2d1cf62c7870d0f5219fc47b86b10d2a1c8c38885590ac2158c0b289ce8d630da43a1873d0e821c3468d955117de5594661837f238a0e1cc3294030cb251846ca86b10b2202ec6ea55658e820da468d8bef06f611cc129955111ee1c346ca86c3017661cc64a8ddaaaa31d046e683691a3611cc6ca87b91bbe619466198bd17dd549e2ec869730de547a1b2c3652c21548e3d98472aa3b1a54603549b8d8a589aa44c40907c9024621086a52f121bbc22f80912c5151ee0b3835786fe094c1ab44ed849e059c276449b8af21084a0c846309365c82a2cc3792fb950f60ea825ea853059c1ac5419884215e422d53e3903e50f29b7c70d0d9211cc9b793e32ba609029f1d36f0d921c34ae98d58a6df4dbc3da8472a6df11cc3a08d6306d233f41738cab238b0e1ca4150798a4a090270eccf92bba348a6c9c7110e1a51ea0c6c1c50319326628d95ac89db0dfc1ab447389da41e423988f71c3a1a5439e87230e1a53bc1bc8c991b964f8c6004c9988e6619464c84ed0e7a364c5f698bd1981364e70e873d08e61c34a77837930ca13b447b86950e46364c9f18bae9b273874239870d280a) (ReplayFast.packedGroup 6 0x37a6b698ddd882212aa6d9c2411b99361e12794fc99cf104c5ba4ad595aa16d42d99386970b2e1425987b7087a388a5c2c7b50f725efa56ad2a90b5e4a8a50bc67b0d021baa509c4112996151a506c411295d0856015821507c928161208a6093f302fca71960093cf1d54ae94749964e162cc258b2a8c43195432b80828c3f188467389ff140a187c3a4870d0e222b5230fcb850c42339c4ff806700da14c485c873913f227b44f3861e93e7580417e461f8af6187a4f3c4a70b8a615a310cce713fe281450b86210a62284c3d98d87141918864fc8ddd008e01345028ce713fe279c4f68a170af227cc6d9862105fa0f749c190bb08d64dda6eecddd13ce339c4ff8499141a27b450b87b3142614c42c589f89bbb279c67389ff0932283450b8a05009601243d98a131822557c1c3853105fa255c4d8956713f136ce2ba89f293cf285c6d98a0d13ce339c4ff8a0500ce013403687b31426304429882fd13f227b425383dd08fe162c9bc4db3940a361e4f6804b0092501460895d90ec20bf44fc89b112ae08242c58129235d339e2ca8a0500ce01340368c1119ce0bf450689ed0956120c6a089f90b0a0f749bc4d418ebe12d456a4ce780d201b4bae854699ab01b4034853e940b2814034806d16a3164c29f48b7916e16da502c5bf0b722d444f6858d13f201a4036854313e6187c2ba8a168c3f27cc026804b003e01ac036873904964a643d089e70796281433a86a3077a2834400847f0c3e4d8c641c3dd05f93046364875d30112e16034806d0a852d464f685bf0b722d442e0804d008e2e1485d858d13f20f7417e862113e52e160cb929b08d24a8a5a8c04d008e01248ef91e508d240f2310c9f900d20134025801f00da146425885430eae188431186250c7e19d450296f728321ccc1dd89e695b31904c074ad782c214fa56ac049009a145a569ca4f149a00b2144c2890f1d24361af97ee91e31c64bcd4821a34e0bf23a4c57b259e3ce2168c76705a21c82239c73b0c7e11ca103c8210e92160c684858b1a461d7c25a83872902517433f984d2fb2081c1f2807f080e4d12410c3850e931d24c1e858305ee20842c4858b15122a2c6fa8de7289e51843d687af2abe50345fa80b90e1a1c5c33a84b304120e0405d98c320fa35ac6df821d117646f46f748219042161c6cc48219b42160c5278a4d1b32513ca3087ad17be02e48d1871706d60e0409498c32f162d447c780a71aa11d263a4983d1a451d262c58d088a4702bc05a86a72d8513ce07c954289cf0134b8544b38e0e071427381251a820e146d98ad515b2513c0b684b31822503405d961b024a35046ee84b31c1e4092273c4e71b0e10840928d41054613cc29183850b2636cc608940d017642a483583812e52339c167876107320c9a291c7070ad23772279cad515b204946a084e71b0e4ebc1c295fc89cf04946a0870709e6139a286c5070abd139e2738b850a46029c286452389ce10a40928d410e0e1654bc598270aba0db42c0450d8966143438381c5071e3f0a286c4e7170a04946a0870715b22b54286944f02ca15b405381c50a4638944868c828a470494705450d8e0e04946a084f3854607142738b85014e1c1c2b684290b2a36cc251847d200256ac95144e7824a37a2259c7070b1236ca0c4c0a7031223c2242c2312cd51206a26978505351076c26867f2bed106e162850c840f1d7c25a8748840b4f340db41259822094c1bf812510ae207c1028593306a520435b8db31c3e02ec9db829b0412339a102c12510aa50e4a63885711d6207c1bf82530e0e2b5c5698dfb040a36cc36180bb05320a6c10182071c3e1b24a41862307aa106caa5838719cd106e3838dfb0b0e2154a1c84e6840f089405d86c30e9e0f7410384b2840b1d843ae8ce71c3e082466a41259b661c1c09298bd19cd049609291c51c3d04961bf82530e0e2b4c360882119ce36cc2c480bb1c26081410393b71bf613cc3a783dd114a23ac23b84790902121420e841b024a1fea279cdb30e0e16246fd874f07ba139e3838ddd2b2e5092259c58908ee11e42408485083a106c09284f309e212cc29184e69c2736cc05d86c105362074a208701276e37ea410c6c106fe094c383820911c205946d980bb0536207441094c711163354a948dfb2e86361a6d1c6c3041250d248cc1532b291c1e38381bc91071b0448c47079b4615ec71285791b0e1a6ca9b8ddd0e0e220c6a047079b460a8c1c287069c1f0454641c3691905382e1b68d409bd30dac6a04da39b4636cc33f858f2ba6612ca4087170ec237ec70f8b230ab6339c1ee91a31b97162c09491e09b47163cbba8f390aba37eca408db31c3e0fac1ee8c111b66503469dc58b287534be2c887ac99ab0df4a994c75ab260e7a600c19121551f56ad4839e8e0f0bdc70f87af0f5a5184608867f0e2e1d7c6738db31bf6082438088cb27521f1ca828d4106da0da41b58e2519062e14ab483578ac6156214fc40507cd06f660081bd19aa1f5414f8d2f02ce094c1ab8857103e52546d182991b460e1cc329483307a383c7058de90da658020dec29f1a5e059c0de8c008e0b04a418847018e9e498237ec4a92a091bdec0f85608977024425a85930ebe514cc2641bd853e34bc12987d50e021ff44708857103e368c05d86c30536082470594810b06164c0de81291bd1)))) (q (q (ReplayFast.packedGroup 6 0x383c1e68707007a58f43158dbb1be73afc0b98e849b7705dc0c08e6c8c573accb4c871b2a86597438a85e10bc6281cb9085132cd20dd4b958dbb2c3615d46f98df9152618ac3149714ae573acc73581811e4d3ace7a281811d0536ee38a870f1b761e1c6e0412bae560c64b95812105e2383c04f83cd0cfa19dc759812b0dd93ace383809f079a383c75981772c353ace38a8e0f0e1e1e3404f83cd1d823ae475984b30daa3ac4095c0ad004204aab95d72b013d383e707809e9c6b035c0688e34aea301140218ef49e4f3c9c79957459b921ecc6e6571782965c2e0a48f14ad370364b4d4e71806200cc73856a39b8e18a46e24f379d82063c7544f0d9e965a8c79b4e939dde3a4c7864eb39d7a3b043bb8eb2ad3f10a41e8568b8da61dcc25956818da2591ab0dc6770cfa1ba4a958f3d1e9e586c7a256738b5e06f2780cf01037959b6288963382a20732b16d6650379586e36895678ee212ca79ac5e10bc63cd29cac3f32e893cd637393949e570c5ca914f298b220732793cf4509c63a8a787c4b109a93b362f0962e853f1c6c38a85131e660a7c7a24eb5813e3a662f085e52c853a5e1cd8f04879b17842f2840b0799137e38a867d0f51137679a8e9709ba137c74c4e979e6213a474f4e7982a25652503c0490202281a383c09f0e0e3966205965e9c7339bc76a81851c5d1c1e04f87070cfa1c54b2f95d328dd1c1e04f97670e0d383e2f085e52ded1c1e04f965f081e3b647698ed10e2a19f433b870f2cb61c1a191c0fb02550a7e7a78ea30ee2138c191412bacbe01fc08d409f853e027c75a812b10de39e204fce391cb20a7c04f8e0f0b8206447664e0f9c1e38e678786770d0638e422d8047025639e4ab38eb51e4e05f4b0d4e39808e04ac73c95671d6a0a7c04f85cb0b7e3cac766429f9e1e3c9c0958e791e520a7c01080fb1d6a05dc0be8ecd1c7259fc0769632853f04ac73c968d1d2e1fbc14f8ecc9e533c3c79485d7013d3ca67878683025603fc73c4f0f825639e4b46962d1d6a027c7878ecd0b7a3ca40d38e96ac5b3c3c766812b2ed239e2383c7870dd21dc43688706aabb1c5438d8049009a144a07cc0472ab9027e0958e791e1e3b340ab80f92c5a153475a81cd01ca037c04f8e5903463a5ab1ac0e5039958ce1b893d8ac5b04ac73c8f0f1d9a1a0c07f4f0f825639e4b468f0e9e4b114c2c04f238822151278dc24117cd3c3e74b829f825639e40c781971d6a0a7c72c4f018bc2178cb394ef3afce4f62771c4532e9d389633b96349c1f3ca40d58e58853f011cab3426f8bc6179414f40f9825639e41378ecd01f25da475a40f98e2a1c6c38e870f02ca1bda04fc1570072012407c809f108f037c0e6426f9e5209bc0ca8eb48f63149c83c852a84df04ac73c80390336067c74b8e590092383a095c12b0f6258b41cf812b1d9a060479396812cda38e4464854d02023892095c12b2c5a3c043d88f0f0e2a19f433b870f1e4604acb368e3901ca1a0c38d86771e4e58cc22d85c30ab104aeb368e3901ca3b8cb168f010f623c3c0a287150e3a0e3c78d94cd039a200c0a8815f1de60c9474b8f25051a0bfc13780f517462e9c423851b025559b60bf8ecd2cb30e3c38a867d0f555956a6688029e4717242e38f231e4a1e2c37786d70eea12cab16d62d1c7205fc1cd8eccac5b0e6ca7f96809dc71ec478785e10bce0b6c1708ee304fe07fa503c5e70bca00dc503561badbe38e2712cf2903363a5a3d8c7b12c363b323d8ce2501da0e4c78d93470e2a19f42e187b0ac37586c712817f030238e4b9f8f26ac373ad4b0d81791c71586e1cc8ecd1d6a572c0c88e589e5706547944e258062586c77980432c5a0e5c780822507323b340a18f2b051e3964ae5965507323892b2ac3971e02586c7798031008658b411283991d9a050c795828f281a3962795cf230dae3cac155563382f6061475a95ed1c7158b679180db019e03547808e592b9238e2795c3ed1e55586e11d88029e5717842f18f2307fa3cac79287852d8d57de04680c70181572604680ac8f630de43d854358196035c72953458cfa19dca1a93450dd556f611e8ce6aaef55dc0c781911c913a4e1848e92ab5b5b5c0564e1f8e2a17842f1870f1c3e1e22acbc5e30bce08e410d554baa963b22abbce8b03463932ab3c0390bce179404a80fb0059559612897dcaa9f3a3c754860b1d31552eb2a8ec4aa4f549c7675543aa8610041ff8f3aaa8756f47a555338bc21794b2c55279d8a182c76c55238bc6179cb16551d89c65c52790cf210bd63b92773cee7098e39c2a7ec2f110b953d69ed8ed8a95f1ccca8e4d7f9afe6204a58549fadae4f629d2d3a5293705fc0ba8e6ca8bf09246735453848e2dd2761c5e10bce477a744ce2f1d8e098c7614e4b9d12392c0cb8eaaa74b4e94737544f882a2dd2a25c239100550ee03d807916e93ba67848ee904c6390a76fc22d04623b7aa1ac5e30bce50d2a1bc23d043150d615c8218a84f1c54387878a879b113c1e6541b9db617ac77954038bc6179cb2095c8a7b759b4761538780fa04829c1c10111914dbe3c58658a68b08f440152cf8bc2178c930c07b00f219728f2c5e10bce09dc8efc23f03f543ee77485eb1e4d42e623083d09c4b3b3471c81751d69387e3c584152729384eb3284b29c1f0404b4f4e0b84720e7a6fdc4150cb9) (q (ReplayFast.packedGroup 6 0x3e476380cd0182393207cc021015901760e88eab00160164abb405b83a2002c02d8e4d019a53fc763405b83a2016cba38ed080b7002c0e880cf2bee393202cc0370bce179407c400b862e137400580d303a23b1c06394f901a6032472980c71cee05e49bd8eb080171c1c24585b104de0c5c06481d1018e02341d885e10bc60f34107800b05f6565c1ce8e8b1c9a3b4c76c95271d9e138c6f693db26f60bcc9d2400ba896083c38383cd091616c413781d100b2017402d808d072a0e747698ec52a4e3b3c1d184e307c21f7c439800b2d590e5610781d1073a3a2a107c707091613740e8820f2806565c38a83cd0e1e1e342d8826f23ca59942f085e319ba338c66584931e19083ea0195970e2a0f34387878d0b6209bcaa58867041e3b0cb3281bd0a4e0c0c18083951de1149e1ba85e10bc63aa415a8b84841f1c54387878d0bc2178c4488e9f1d52553c293820e91231c54387878d10ca2032433d4032b2e0e547494865811a0ec42f083031dea3bf4a0d84e30eee37c22d8c7150e3616c4289480d9e2a0c0c77b463b811a1c3c38a878d0bc2178c4328ee7101a56ec31d8f4a90cb1c7438782f90bc2178c65d8cbd183a124cb29480d811a131c83c8e6b19951c1e18b80d301aa3c140e8839b1da1122e18b80d50916074476880d31d2d18ee2f58cd889171374063973d0915149e04683b10bd6506cb2483031d19122e208831701a603240e880c7011a0ec42f085e31c9a3b1c023848b079a512c76295270a4e219401d94f51565149e76c8e8b0e2a178c3878ec928061e24181877319c5137618b80d301aa074404683b10d0619dc2f184dd0c76149c2e5826f0b8a16fc7458ec71d9e3b5476b83cd289613a421a952708c635a2293c0d503a2149a31dc5270e2a1c6c2df862b8916145a293c7150cfa3b442e087a889bb1c5438d84dd0b22144226ec31701a60744046862b0c76203443385271d16170c2e484dd0e0e3a8a433c08d0bc63b4c78385c30b920f34a2584dd1e8a56ec21a8d68901b02341d886830cee15e423145278b2a034c0e8805900ba02342f085e3100e3b1c76783cd28960e8c271952707c235a46f6886b077a22ac29348078d061c6c401c5c30b92156231dc62b062e032406a81d1011a0ec4341867708be3b4474d8f2f1cbe3cec27188030b7a18ec79f48039e76023479e8707886a130c6ab463b818e069c9bd8eb88c57178c2f283ea8b631014b33431783a2596471741d181a207440658e27119e5a1a0e8c62b0bce0c5c2f19641019657dc0e88e630916396c0468317079a39a42f385e12642393c2f587150bc61c3c728860b0b621e1c70a45b1879a1dc4734420f8eee38520e8c0cb2bee122c72d808d062e0f3473485e70bc24c8472785eb006e031c2f1841103a239242d88e510c162ad443294031caa0c0c66c41d18822023406595f70916396c1d18317079a39a42f385e12642393c2f58037018e1c54024815510ca020c72a82391ca2182c0e88867204210a425396bf280907460e8805d00b6203440388b3041e07ac199863a8b63012cacb88652805124e04683b11e42182ca0d448b8bc6179427b43cd88263cd2191c3a307bd0c5ea1a95cb1c6904ae0c081771cee58ec75840d98e2a19f433b870f0da61dcc37587890965027e1fa9474811b027cbb3809f0bc21794b7b809f025617842f29643011a0c8c114831701b21c1c1e6808d0442200a1e6c3cd2d0a3a3c0c78eaf032e49d472843cd9e5639cc0bf8e32862f023406c870705e60564a7983192a460c5c79b82f329e6548c18b822f1d1a063c756408d81b2027c09587070bc2179404683cd2c860564720831902ea3af21e6c08d013e04ac2f085e51d060f4422b8e591c81023604f812b2a661c1c0df965b013e17842f2969f013e04aca998707011a04ac04f95332a8603641918e31091616c4383814b065e38ac75a83cd1c1e018c4488175092639ecb628eb6892754cc24981592de63b32249ce7f1cda124c23486d51c8e49d473b4e0f8b621c1c0a5832f079a018c4488e0e9c5704ac04f95332a8603641918e310b621c1c0a585e10bca00c403188911cb2590c707c09f2a665bcc71f448b8b621c1c0a5832f013e54cc2f085e52cbe0f4403f84572d0e0f340318891091638fc0ba817f1d990f360188033005e0f3471445b1aea23cacb34408d818e5a6cb43808d2de10c8e2d883231c8916c604f8e990255036604f812b0bc217947438e0f01b2590c72240d9813e04ac7438e0f0e2a1c3c3c687072e2e54ccaa185e10bca0f44b17842908ae38ec7208e3f1c6e01143bb85b101b238acb468e29006242e2715ce3b008a390438a871b0a2638ac2718a8d2e293a1e7438233046a08bc77f91e51dc13a1e78c8231045a3c2c8f28eea9c1f383c191c707013e05fc0ba8e8706463b02707ce0f0e0e5c5c04f812b2a66550c72c870701a200bc04f85e102ea58bca9985e10bca597c1e8807f08523b3485c80452cd25a3473d50b980c62244b794ecd9cfe0c6475c4e5982fe1c1a707c707013e04aca998e0f02fe5a0a718cecd013d383e383809f025654ccb2f807f063205d4b4e412b813e39640954dbba84e2dd21e6ce3105e638da095c09f0bc2179433b812b0d0642e2095c707013e0f34095862b81b2035cb4d95c91e0904ae04f812b2cbe01ec03685e12c5e) (ReplayFast.packedGroup 6 0x1eac32e867d29ca1e1c16c84f50a7d071ec1d807100ea0dd42a3836d0f2e00e401d82df0c6e27f44f88a111312071c49342df872a0b7c4d089a7132a0b9c5c28987131a61949db84be85bf0b7c2b1836d002600440b3817105860dd4172983b00e201d42a3839500720d6442c87f30f3604540c390f120f21f7e2d981bc8f3729a453a977112650b96129825112410b7e1ba836d30760e5403880750a8e287c386879b145e0b7cc3286c729de0de41c686eb0c4a0b9455e8a111afe251a172d83b072a00e45028cbd0fbe26ec49982e513e11f7e08a85690a4a458a16fd83b00de00dc01e80750fbe0b7a517d83b06da269c4ce899513120b9c4c387b930ca269250fc39500de01cc03a87a130ae1abc33182bd05be25344d38e49145e38d216fc06f00ea60ec2568073072a198c16f8ab914e237c44a142dfb07601c403a85471c660b7c31a8a7514661f244a342df807200dc01d803d05be4b1c88c8fcf259a10c450f4e33b0760e54038806f00e601d455e87b915350b7e0f2894712660b7c49548dd80de00ec03982610542079415e92be8ed70824380405b80b642c48598467215d14761c5955e898b18d43148ac4897f01cc03a8663077a01c401c803d0a86147416f86351c66394c54442df877a00e401d803d26e2454c9638f2d097e13143b582df11b9147601e8a2f133214749b84e538a3a453a728c6a30d8e1baa727c6a30ddd3936a40859107c538d601c80371fc244c40c29322943f38d450f4e49934a0a844914e4786d6285241dc17521cd1c0e08a883a80cb01940098011002e1c0a56cc6c515b138fe3508e3e9c8b00ec01e86a10c0638fc31291a7159538fe01d803d313138ee01e885123322aca71bc37106d2249a71ac115131938ce08a89a49c631cec3024e2b957228b4713c73b1bd9385639986993119383e04883470f1137c63e48a2c9bdb00ec01e86ab0c0d200e01d803d100536ee101919899ef1d5c320878699b307144064cbd94d227241738a02970b1abc01b803d084215f42314abb8eea1dcc9c94a2f934218d44d24a2780824f9a4a2cf47274524f63168ab2925b1a8430348b38bb25312455d1091f7e05e490248918356068c8ca4873a0da069c81548678b721ea2432d1fd2b424622406c5872be1201e8859811240d200e39d94a08fd71acc14347918f224ac23efc4ab08c91e360a491388e0f1d7cae246ed87ba509231dc9df05ce285231bca03072a28522fac9c9072a277a2f9c6950d3a24ea245c9df135a0ccc570444d8d3a55921ddc7330775100e01d803d0d561804301873b0cc10e963b38091058e5fba1cac73f31390856163833b0d6100261d1806310ea00241ef41d9808600fc31b91af207e076431d8f970dda085435286ab222218648cf91f301c246dc1318945127a0e542f591e7089a4762070c0e130cd08560ec863708061a8410a83a523ce010c8d786ed03b2100c3509111233e18ec7cb8431125a289c13185eb236e1b8c8f943a5808646bc37681d908061a84888919f0c763e5c31b84050dca1b841d291b723e6476413185eb1279100e01f903f0c6e100c8f380e30915100e20191f3072a1c1a201c4030dda18ec7cb81d9007e40fc02191af047a17cc2fa91d9233e10c44968263236e038415e47078dda18ec7cb8945014e28ba201c6ed0c763e5c02191af0c6e444430c919f23e60e5455d8a2f0bd6100c1d291d88ddb18ec7cb81d9008646bc31b86b30d4e1ab430c91f30dda101420191e7072a28ba376c1d90d5a1a9c359803f207e18dc1d291d90dda479c07184a68ddb18dc02191af03b21a9c356861923e61acc31d8f97072a10c4517463b807e572c81f4619847a102430b865c8807101420191e708624762293c0fb2dcd124e1b58170842b476420183a483b300fc81f849301c6479c06e8f9701c246dc03c8043235e18dc10a9417043a47040ec86190c2e467c14391f30dda098c1ca8944842b00fc81f849300f201ec02191af0c6e085401f9493207d085610a821927fa137604c80c4892700fc81f8043235e124c31b4395872a1b548db449381820094011809701324ff4c0383e4872b00fc81f8043235e18dc75383950d96010c8d7803f207e08e407082bd0c6e1acc36891e7091710142534395ad4e18648ac42a9851e0aa207cd5b301225b52067c3871a5d017667b858080b7016c9b4846926c9016e237846b26c5002e0e8805b1d16002c02e80f9019e392402396df2d760dd41ca8e9101b63a6c22982c91d450e5638a85e10bc61c3c123839d056a1fac9b740cf80b6033c0668e9b079a3a4207cc05d03a2016c745800b01f23a6c06780db1c923a44b5d83751d521c542f085e30e1e0e7415a878906532e1478040f980ba074402d8e8b001603e422995ab05e70dd42c040f980b63a8c02e81d11d16031e33b870f018d01760e8805b1d16002c4038e9b019e572c724405b8d061c6c02d80f910060172063c7a10591017600580f900ba5d3c06393d90cfa115202ec05b018e5cf407c839500ba016c005827f0b6209bc38787150d061c7407f965528de53341948dbb071e1e2c179439586ea03e4792800a862f3c240668e6481f3016c1cd80f885e718ec40688651d2503e600580c72d2e03e2107c02127b20dc4b3f40f9ad22394c0678f0480bb0e6402dc1d10016016c02e80c70042))) (q (ReplayFast.packedGroup 6 0x505a216c133038e2b741718ab90d2a0a2c51680150022004c00b8ad300e601d4216848b07ca197456284372bba2a2221bc6370e6200e401b960107ba232c7ff915b0f8e06143cc442d8266071c56e82e315721a5431b873112f60a2c516806f006e00f403a84ab15421194404856312465dfcb0f8379273e282a171c28b026628b403980751c4e100ca418387070a0492145c2e3026629341458487147e071c52c848b085a10dc3d98a52886f04cc24582f7002a00f43aa978f0cea574a216c2e3149204cc52681c714b21a6c31b8731148a189c6038a3885ef00ec01e807300ea200c35686610c050a2e0e382e314b21a6c31b87310266257c03780750852129c00880c1002a01cc17b892f05160dac4f582c304a615dcbee837905220a34a418986851701bc03a81330852129c31b8039006e00ec1458f7f1f963f7417083971fc90a2e0378075026610a42538637007200ec01e828b085a4b148a682e1072e4cc2216c2e305ee24bc0998a4d038e29643d98a53100628e41de8a4485170b8c4af8133149a1af40e38a590d3618dc398806f00ea10a42538011018200dc00a8017007a01cc847930f0f6e1ecc2168a3f14a60a2c2fa848b11c60f8c10c8a490db24c5430592d685ef0b8c4af8133149a1af40e38a590d3618dc398879300de01d421484a7006e00f40398261049e0a8415e8fdd261e3c0c21a842d28ad0b8e0378075026610a425381c7006e005c01d807305c626144bd847f05ee0af449087b70f6625b44c085f509160f8c4b4897707ba3fe4964826326290bde0378075026610a425382e312f611fc17b81c7130a10dc23ac7b3130110de4018973077a259217bc1330c6e00e401d803d00e601d4962914d05c24cc41c582f729061974401866085ef00f431b803b258a00e48a682e126620e2c9b59483002a005c01e807300ea08641f2897725ea182c9b142e380de01d40998429094e004406081c700e2004c17b82e3086e250c4a4847f0f6e1ecc49c89472abe17d41c38131126e249405d8129207110de171806f026601cc17b82bd00ea10a425380110182005c01e824f29020f9402d8437017600dc01d8f6120ee098c84744378d3e106431b8133038e11fc2178add158a1e4c39894550f310b8e171813308fe11f42c78aa085c7160c05d82e285171a6c3c987c70f3210d471e8fdd05164e82171c06f026601cc17b82bd0d86106403a8429094e00440608637038e00e401b803b007a42c47b09077203e26248478475086e098c17188852ae2252217bc6c3083201bc03a81330852129c00880c10c6e071c01c8037007600f417b80bb1cc242c47b09077203e39744c4843705c20b8c84d851d0b0611d444287c727421e641298e468a3b50ac03880730a3a0d3a17bc0bb05ee04cc0e3847f15ba1a6c31b87310f261b0c008806f018200f44c68a0b0586094c47a97dd10ae10bc72b88da85ef11fc099847d15420de405d858f00de01d40998429094e00440608037002e00f417b83e500b610c47b384671ebd2636008806f01820e1401b803d214210c47ae4989806e00f485884351ec1261e10c9080929b0a84bc0493d8f6e25b2491c7b70f371ed4259476d833a06bc8c24637929a04cc4d281c7135a01bc008801700ea1ecc3db89a7133a03044c880bb0916268c1f285f50eda26622fac75500ea005c24583e500e2004c06785910a62582a245c015002e01d48e28e4d2ec904ce09981c7042e1a9c33a961f06ed04ce09985f506d661940398071069e0054a0b81c700ea1b1c1c29607238e520c38687150c0212fc31b89230f36158c2c086a527ca37b4126865f0dd60a7449e898513be122c5608acf04124b8249ed5691216242440a88332a4a2af478989c89247071c53a87b514f11e6e03a80710a8601cc1a781c7007200f439b913509161e4c34e85670f3224243da89d9151e432c5654637838e25243da89468c03163ca2345f5b0ca18dc099879b139217d44ec86a10c021c3474087b513851e6e1608923066632f43a681c70d4218043cd870d1d0218ec3da8a04924726045088abd2a0a5304722479b807600f453489f112ca1a8471f860306f629b4312953e8c6f071cc3283770d8e17a400a801700e601d435382b529da197c3ae9627306a0f8a099c07300e26194491834f134e261c00a9417129a004c3cd863713120e14a4191c7134604cc104893d13421a84300493d80e601d42f486290cbe46c4970830125e5248ec3289870d8e071c4d6803d10a25d74b0f82171342262435286a70e5a2634491858f2a7615ac4ce493386fe5f723cdc70d30ca581c4c389890c6f0b9c4ca44bf940a2a920e3c373038d0e560bf81731f3d0d661298882824b282c09289d105ce29c216fc4c51279079601c80372571071ec1d806f007200dc0098011002a01cc1b68375038e1ce43aa82df06f20e2c1c68387071e03040b8878b0f12505c16c862503ca25344ce84bf131107960388013025e004403780c130761e5c01c803700760d6431b89fd124e07140f291512a62068c8fa435980e60054a0b801100de0304c1d839500e200e401b807506b225cc54d84bf838a059c8a891f9051e47da1acc2c30f2a14642ec87351afe250449285e329024f7c27a8583095e34cc49b42df8eaa1ce41b6983b072a01c4009801500e601d4a73955f2906) (q (ReplayFast.packedGroup 6 0x1ecc4e84011802e0d1c260871900221b2c42980390bd20244038801500e601d4aa987890cba5d94245831d2901004601e8017002625ec1b882e50021004e01e825300e6005400b8853282e019401c872d0d2a02441a384c1057e1c643c4801323322744245837b1baa2a82009c0390bd201cc03a865d007a094c008c1c7042e19e400b84c10e3e0afc01e806500721cb434a828b00260044a73837902e24adcbee403d80e6005400b8853282e019401c872d0d2a0a2c048807512aa26bc3aa83470f12189401e8a0b23320b7c17e93f3234e279446585772ae100f600b828b1c6e0dc44aa80390bd201bc009801100e601d436582a1057a1974a41848b071e27f40b881c503c900e61458017012201bc01b8015007600f4039803912aa280c10a87e71bda1814a5186a1282e26bc4f28927057a282c15082e3142218fc17e80a704123f42171c28b007200f400b8a0300761f9c3508a0b0f66019201cc01706e20d540328017012201c4037803b007a01cc03a80390fce08544e49505058a0dec42b8855292a531c1718abd05be1d541a38ab90f12197424587b715350b8e00b8215139201943da98ad1532122c559403980ca00e449d86a112860b8c3d9894685c7005c10a8925058a00ec01e80910c0a189414580650f2618fc4a040398072019400b8091007600f40398075042a0b8c36587b30f6e2af40de860509161982171c28b05c632f455e42e385161a8409240398cea1d543d58379002e0b8c1aa828b0122004c008834709821e2415f8171071a0e3c312985310ae2054a4a840300e6005400b8853282e0d541298039006e10b48d38e3b1c560a8413581e5072a20ea216c017012227246f689b288070d5400b84c1057e614c42b94950c4a214c20185db0d82469c8c589b6880710a40398015002e214ca0b8355038e38ec35a863f07922b121aac065002e024401d803d12e608543f38ded2946254433a868b0d42256c17282c512f61ecc4c089652efe1cbc2b8945885c7019400b803b007a1a2c3f385f285170da400b4065802e0da40e3828b146a261450a825305c6277ca828857102a100c4a497d3038e100c4a48985142a0b8c4ef950510ae5254145801705422b740328ac106aa1d743aa8acf2efa2b821aac1c708060d544a4440386e2005a1aac1c7142a0b8c0388013025e004403780c1051628d44c2803705422b74a77838f02e2029c0b38f9b05ef3e240cb8f5485c7085400b42df838e085a145c1c7002e02446f6828b15ba1a941b49865142a085c4ef8ae106aa29e2145c1c7130a005c14582a106e22522145c1c715821b2c03980750516198c0e389850d7a005c00a807306d2085450a941713be094c1bd97df24222b3a145c6cb002e01bc039828b06e20af2145c1c7002e214c4ef875515821b2c0098011002a01cc03a828b0cba1b24b1383692aa62854b1887a909f605c454a812902ce45ba145c1c713be01cc00a9417130a5f7c567862704124b72099c7b312f5005e14581c705c610b409982f705be005c4c2895b100611d217bc03b007a1814bbc8602802f147409982e30c761ecc00b4133885a520c0998015007a01cc03a865d0cc20bdcbbf86752f1d005e00b8073085a520c1718637026601d4236880306d6251c46e8403157911b614580bb1431005e171851d0d1e1af403a8017085a520c1f2801500e6086414586370266210c32e82df0c761ecc4598803143211b44f248b38176294a16fc42d29060b8c145813305be22cc4018acb0c4e2af2401c42d0266200a459ca2b0c4e2892421c42d29060b8c145801100de0304099807300ea100c17b8a1913ca0af449580bb06fe477231dc42d002201bc06090ad002a01cc21694830432004403780c10c6e00e401d908720f6409c14682e1212a0e5c84f446d8f26094c31d93511e3e23d423694308c7700e401d829105264aec89292dd05c20e5c974451d80ea10b4a41807305c60a2c008806f018218dc09981c714b228d456784031582197431388dd12920dac50a84c581760dfc856442d838e0e1c1c284c5085a2b8431d8a78885b13141c282e3085a1ecc508442d85c61474262842d06f218dc21b87b70f6606f42458aca8a3b131417181c708ea2612262c2e3038e1474262893d1309131628e82e30516071c2628a350f6e288a262c4c500de01d4099851d095600dc01e8809306917d63988842898b01d4216838700e2004c097838506f20b8c00a801707c65d94262451d885a0e1c0388013025e0e141bc82e3091617d42628075002e0f94145813300e6257c4ad897712d2389c1ee812912e619748f144c580ea005c1f2863705820a2c26282fd14da28ac541879511ea12c4713875310aa22cc55944c5802201bc06081c7098a296454a80bb07ba04a481b44c584121d4435e863705821e4c398843713d627c44fb84b1305110de47a835910ae1b4cac1442d870a0e1c1bc82e30c6e071c4ef8951135e0b0c47a87b70f6621544e189d9091617d44dd89cd303a2702171c13305c60e1c28e89d085c704cc21682e31572189421b84c509660a2c516880380de00dc01e80752abe5dfc33a867f1012118c2dd84aa8a3b04cc4bd842d0c4a10dc56282090ea2071c56e82e315721a543c980150022004c00b8ad30c6e0de41c28a0b04a61f2c47a4437802a01cca4197df070e) (ReplayFast.packedGroup 6 0x26e2393c5711e1d0dbec1d836e8be3163c1c3955e84d30634c1d85f104d20dbe4c180330b1e557cbae838714ee2b6c4ee87332d4109a61b782690d2a1cb44bb8869121232fa34cc5751e1d09a634a872d12ee22f443489090d32231c41c8817113e06344b1872714de09a4498836b13de0b4c1b889928e4f1264aee8a5d0e4e163c2e647278932247429d85390de61894b008a368d33158c3cc436f92b21a544bb886912120dba2f9c58d0ba10dbe50e85752ed6210caaa892913c60dbc4c542d3806600c416945f1b0762b7c34a897710d22424075857514e509960b385f2831b0994566802f006a00c4c1d8a9d0be22b24af98a290ada291c23e843b11021fd40c645f184ca2b34c1d8a9d0be228a42b6869914d600d4018907900751a661328acd30762a742b68033006a225c9be8375127d17c61328acd0be25d7c55845f184ca2b34c1d8a9d123e00bc019803500621c9c4078ac30d461b1cc1a8a6b150215a464c8899113a53743fa85f11e86062c34c8a2902ca24fc210857d1145203e1328acd30761ee454e4265948e099454e87b70f6a2b0c56498650d8e25d44e5961f317a0bf2132ca4704ca2b0c34787b3159225d4407897b127d203e05d86bb049e0a84134880f103252e414b838106fe080c4e588f305f925ee4bd897513020dac17e4981805e00c40b3988728f51ca601780352fa109964c08a470e52619436389cb130a126486482652f1225d414e880f127e1b0c05d838110323382132c02f006612648649789053a099449f49858aee28a24c0c69b1452126434e98c1127d1ca601a898112162424a6e889712ee2ac44c28ac930b62a043948a6a930b247c4b249818f321cbc535497b8aea29aa4bbc033006a1cb42f84269805e00cc1344973843a087c040896d80560f92008c011141925a60088a128c43004431044bb802212ea273c01109cd0d96008836492cb004475046f380221bca4afc0111661256e00897ea92ab0044a654951802258724a4c0112c21251e008964c92870044b064941802258f249ec0112bf924ee008952e92730044a8d493780225352499c011297924be008939a91470044451492b8022529a493c01128a124960089398805b004401640838022020a490c7190f152416112823125c500261f7800881d71cb407548f7843a535c11e878e91e31c6c38b87112f21238e364821888370df420d48798b0e21e246ec5891a29236e3ac952091b30e04ab5420d82be0832154c0cd055117d616185f481b30a7406c48b3808a4e52446c2412e89214e38f88f090871cbc690431d81360c72067c75f019d20ee23d968085a3179c16847298e525532334c37b0cd118de39b863686470fbc19147078b261c1a415c75f1a5d200e3b088f68ff3024444647d18122541a3a2c0910e89076602081d88f8b164c6a04061812201823dec75d30d91be63c98d548d6b08ac58546b18d4a5582346c67f315d198e3a894988c87088c9eb463b8e6a1ef231bc2c32ab1181639b95588be71cd4c44400d893e003228ec0352671142e34897f689db0bd4adb44d7ab125fd2267c1bd048234443358dcd139e2f9a260c191207912fe2b283bd26cd122e0ce81af231d11e6112882b055111d67e092a308db10c494844699f2210cc8eb442d896a5cda201d1e108d2479a1d5c19d033240fa1aac04d008e4a94836846925390c76008825b2a690c6e18d872085f3056cb4982f90eb214fa17cc15b2d965a4a172c09105f1054e27f94f0816f054c28380b7025e04d4285880a85c702ec35e847908ee19c436b829880271a9456c91990bc63facb0480132d620eacb0a42df8c8a3f1a145c0112791099e00896e8841b51bc2a2400f8086003c10642178d1a1a3c66f4215805e03243e241e580f601e433041c78c1a538c2384133809e55ec19341258e4a1cc448240f9806200bc7b740ab82b603e203ac291051e4bba039d09121060a3485440718d26093c150826680df1acc12c80ab050d0196243847f1a0500f67fa97af261d00ee26b86f9099d00e682f9259051e498a01bc6a10c965d2200bd3551fe210c49a4401584a21f44a8240138d4a1b1424b86430dd1004600b8013057e1ac41cb838b00e6005410a9417002200e42f4828b006e00ec03a94830cbe00f41628955142238dc17e862904123f6495d826325b900f600b821500ca236401c8017042a254414589af06e22494032872d0d2a1e6448184a909d9004e00b821500ca00e43968695007a004c037895104a624ca037c013007a019401c872d2a76004c01e806500721cb434a80170f32240c254950506e22482009c01100ca004c25f87b50ace29d2009c563002e08540088065002627643d989d123de15dc4d94013807a004c197801100de2604245837b0cd22b2a037c03d05ce2594245803d05ce1d34009832f00720deca4c8a6c807b004c1978017042a004401c828b00ca25544d78a110e9a1ed44fe848b05fa0e04a4c4013802e0854008806500721cb434a828b002625544d78a11007a1e6448594952efa1fe424587b513f900f614580650aea27c2009c0170d621c641b882150022019401c872d0d2a0a2c17280132fba00f453a87b30f6a04947408a60807b15d40324013802e1ac438c801100ca0de4009898129de04ca009c017042a0de43588719002201941bd94ef13b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1894bef94451af20a54652491d90fe24741b68cf909061d545d9891f19e224a43aa8343070e2404a4183e905fa0f749a549299072322412786bb11ba02ec1ea83dd09020bf4101956e923f2ecc43f8cf90e7223741ea84b5276e60d42c9867d27fd24761b68cec91f70dd459f88fb12370db459248fb85860dd459c837515ce614c42c87fd02ce0714ae048bd858635fca58862510ae21543c794dd10660cbc4a24735a51617ac93f45eda4e649341709100824f1cd41618697024e0ef445e85ed095219c41a947dd8fba1242088c1112241231e0538b02918b23142d985b526a5231694285af250522be97685b324b5227e014802b05b122768bf819720ad220694491d1031e48c243fd57f0af61ce4125875529ce1b1cbb0838b071a1e2cc288e4e90e30e34a73483999120b04616483198620b04646481785822c42407cb890412305a3fac1cb03921fd431085390b961bca3fac1cb0392250c310849f2c1d131657884c5163a0e04407881716f21d74364858f0b262dbc5a68b650d8602ec3a981290ff60f5431182030fea2cbc12982c50901205e2628b1d0702203c3a8883116ca04a45a686c101760f7440b48318b26203a40bc7fb102d208e06280c30046206603c9416902f163c5b744c5898a1fd459744c5870e520c5bc986516f6205c5be86590c5a2d34578837f098a233c13693590dae4c2a40bc761070e1eac33e880f0686205c1018325009e1c4cb68878a902f1d841c387ab169a1adca418b7915e2094c407837f01760a6c40e94410e02164c5b2480f901e50ac58e480fa9022de457886c10412203c5be87552abe1ea41bc8385169a19fc59780bb04a60b1414d848110362d949d488e102ca6132407c7f5165e0b9c5ad4389871251823fac38506da2dfc3fa8b6f0b1e51a4aaf8b7b0f662df23fac7b70f6a2deca738b7c8f630e144154765858e0cf4172423ba82e08ec11e87888e5346f4a0b4727814e04542b98f828d33090c12482e48ce70dec2fa466d881e0ea41e74645ad865c42306c14107e6138c3d845f18bb60f7497e45918bc21cec39045718d6e1b1c63e8b9518aa164463f857118e21edc2c480bb190257cc1ba8c4b16124ed4411951e8b231ecc3dc8c81307631c22b8c6c718fa2e54c1d8c6119021a3c421454182b65baa295c1290a8113563ab863f09a71cec3c444d1880a5bf2256c6a3095912de1b68373187512b63ab86411fd60e5c9e74491912620bc39b81150c6e571c2684213842619143b2444f92561bba1e3c41309590dbe05980b50042561a169c6ab0d124fac12e83c70059063639882d280af023c0b840558816129a028c3dd1a75003639d878680030634c1d800100a2003455f873b0eaa295c4c180552aa61e1c3c589ab0c4a0cbc1a189dd070209a202ac6bf0a3214c453b8a9309621d3c1ee858b1236509431288a529ca52546d189dc801b0144000800d00ae063401a808d00621d5402a873b29ca1e1c3c485190a7214c41a394d707d212441b78967137e0e0410484b7070a447a1b7c03106de28dc4b189b907ba0824891436f8e9e1e4c2ed8035011a00c439784b109a6226444994950fba0afc390836f136a0b044c7436f805e00d401883dd2c02452c7be94870da2113c8aa40558f261354521897114ce29fc39784b10e9e0f742c580552aa61e3c4cf832f0686271c160975280af00340c6862500ae135453f836f14cd13564b89557019e20ac4cf89c706f20e1421b8a0086df1cbc521874f07ba58042c580551196554c418858f133e557c16983851401015e328873b031a00d4046805707d2163c3aa873b0c4a1a3caaf8387070a0dbca7884d512ce25744a783dd1b95135634784d50a560f744f48843146d14ae4fa884314b9135601a808d015600cc01a8031222617ec8a544b7937e265c21b89f4892303f4bd4436faabe0e1c1bc87552aa61e2c19783930ba217542b188cf09220dbc4da8269131d1246018894f12961cc416088fa86df02ec1b7843f87ba162c85e436f937e265c134c2c12a81015e3aa836e801b00d40468755001a015c39d86510c96292c4bc80bb04d20dbe29880cf0b2212dca8a958484d3292c0c6802f07d22a1c1ee858b0b1e3ff4ae590bc801b1d5400680579d022ada006c755031a1ceca7287870f1214ec29c853129e20d2ca6b83e900ae214435086c7001a1ba202bca4b12f202e48388a8680a714c40294055806a00c428c853114fe12c4a12956309a501460c68051151a60ec56f87930bb6033cc2d882b14a2275c4bf84b306f20e14104868f141e094c33995dd146101460c68a5114e660ec56f805111325254380858f12fe0824a1589d680a31cbc01a80310d3100060c6983b04d21a5c0288adf0e5a25dc462889b00021c9c53940018d2e60ec56f8977118a226c43f88bd113e1cb42ca802f006a29cc2b8843f08761ca4336800080a71d64bf6405184d206341b785f10fea1a5c4bb88c510fe21a4484889b117a227c3968595005e00d4407843f08761ca4336800114ba555c69f899280030144029805700aa00d40188c3909aa14ac37f88af10e2000424886270c19203e2b1857114ba14c43ac8f390b1a579497b85cc8feb1fd40c64727806a00c439347f58d2e25dc462887f117a227c39680330eaa1fd44da895d2d423a0452547f58e521c042b889630412) (ReplayFast.packedGroup 6 0x30c468b832f0eaa520c5db94d705fa18ec10482a119fe17fc1ee83ad25a914ae45b856329fa0e641cb838b06860cbc01e837306da21fc1ba87552efe520ca6b86b705fa203c39b82fd022a14ac64b8d232a062f04aa28d09041212c449f452b822a0bf42958c8f16562ee410482a1223514ae08a873705fa12c43a7852b123e0a84588861f164e082449fc3dd1cea5b3a48fc2fd2252446c14982092032322c9de83dd225514ae2588b9d176a0b04302852b106a1894bf9480f95fa30cc61d8b89185e203c349824f05421c0492b911b119605fc64a48d7a50e451c0b9922e83b7076c10d48b787161ce43d086752efd18ee17e88311a26345c313863a80e30dcc0388c42916b2c6c0948b62913f048c215818f032e415243dd28f086a3ef21d6c3ad113e0f9a43bc37310fe01c443b951917160a8462647db8bb61b0c12887950d3e10648c587db10ae222ca589505017e307a43bc373123d12de25b8b2c902f009c08e47c996ce19a457646bb95c62c2457d866915f9187e161881689af0a841ac44bf82f205d488044b796360dec577443b834a4652168c2d120123e140bd8fac85a30b44920818521e90b460bc817d22cd07765ac8c5d1b9224fc5f3412786fe0f2201ed83d024e00f43ac837306da21fc1ba873906f20e341c5838f0f1614c416881dd16062d64bb9885715d63aec5a341dd86ea21fc1b6803d024e0e341c787590e720e2c3c5853105a20de40ee81898ada059c0e2818883bb0dd443f836d007a049c1c6838f0eb21ce41c5878b0a620b441b981dd18b90b462148b291a22345c24381c5176e128c150926a83bb049c1bc82c30eb21ce41c5878b0a6200f443f8dc907922f9a093c7590e72257445a81268317077412f802105b1049e01e83732be6310a01ec37306da57cc0c5861f007a30b4620894b171500f630f818b2be6049c3ac837310fe0dd439c82d127561aec2b28595094612dc24380a7077a10ec01e887b0da6569225bc59509460ef404684b718ae029c3ca825108fa38647fa84bf0d6e02cc3cf96c285a3062c2b2861f0b2a57cc093875906e60db443f83750e72178435485ff2ff612d4bf781d72b020b4428c97b52f1e009421283b109ae02cc2b084a30b0621dc62b847d0f9121de24387c9814e10ec7d38f7f10fa05cc45b46bb8316159430f812706e60db443f8c3704a21e5463c869f18a6512435d841910ee12a446b896330310d2e1b98375040257441a593ce8c3f062c2b4861f0586049c12881150529187e3ac83730e72253408a818b0ad2187caf9812706da21fc3e4818b0b2a22d6af989708f9304542ca87c91a6a121c2c984a31a0a16248af461f83161654af9875906e60db443f83750e72178435485ff2ff612d4bf781d72b020b4428c861f2f6a5e3c01297d90762256c01d858309fe2304251889721b643bc45a818f0b6d062eaf981270eb20dcc1b6887f06ea1ce40c5894f19e630d4696988b014e04542f086a90bfe5fec25a97ef03ae0b44bda802501660194551418b8eb21ce40c5895d8a621e2c1cc85f2905f18dc41784a912b3094416194288be715ec2f9418b86e6062caf98c470ae6049c4ac869304a21e5443f895d18de17641de8c4718a2617c35d93ba8317062c2b1984a83170454161812704a257cc0b3942910b21fcc0c580a712e3258c0384959abe6049c3ac837306da21fc1ba873918e635cc3e48e030bc21aa42ff895892cf012c11e8082929b56cca7e878a8a57045439b8739279e1e1c197851930e90a560e281672cfa50a2093c739049614ac4a7894d06ea257426285d910fe0a542b98697077a049c5b98795306a2bbc5a586b704a63212093c94f0eb2257439c93ab129a0a542b9811506ea1314295812712c70de4c1e412786e61ce41de808d2ff644fc1c5838f279e440c31285b5024d14ae4a7836d10fe0dd439c8b33165a2c9c24181c50b12092c251852a929f1d6439c894e92bb1ce4125895c852b0a54038495d8d521d642ff85e106e60db41ba873912b35fbc9db81d7913e5ed41e581d6929b1d641b983750e722534583894f8a621e2c1c5882a929b0dcc1ba836d15fa2b8c580894b8b1225160e295b4928759ec60e4015989230dc053977f070e2e4c61182a1002924fe16183c892631f2468b4929840257441a5878e923f0dd40388afe923b16d42d9938892372ffc23f8bdc91f7622c68848e780f6020415e48c180ca563c696406580ca33cc2418cec9107220c36b86d32475220e90c86d1243d20fe369931c8db31d64c2087868b0b00d4019802f1f910a5614a837506fe2b9a14ac3751235075e0eb860680e301c46a588fb10fe35cc1b68cf304a252c45e688570542207c14c407190fe128c47d82db0e72247416182512962215c2548815103e0a546a886930eaa2f1c41f82a111ce01c46a6820303c21784a22863f1a9e220c64e958106860e1c02787ad281e5aca14ac8fb05b621fc251891d296221643fe887f052a2f4c36c8d6b0b0a059cabe46d990fe2f4c9db98bd19510a5643f84a3052a120c2c481c50a5760f42c9838f25490a5624186bb0d2652c442b88c1292a1ce414a94e50c4a1b6415083871796520cb008bd0852b120c35d94b110aa50e414a8bcb173e16143a9852b17910a5634994b110ae2304a4a881f102a094415088e700e2253436c820303c2)) (q (ReplayFast.packedGroup 6 0x265c0c8818f201d265e86a81a3202518de2958637033a066481449958da246e24c9c1a32369264684786d1212925de7f086d11fb903264bb905d01923eca4c5c98b20cd263e02d895c931b463c0d892a49317122c9414989832e066c8494987a072066c8614985829204f486b40dd808e0374041498380b60d2a247d5bf091e423a4c0c62d30d525fe93586d124e1224e89886d1225921fe449887f201d091611f824505c925ee82e9185036249ba4bbc0d101963d6a4bac4150a8925c63d987b70379258e2c8865c916f050c45b495da022438c0cb90d292371b2cb11891b1799256e0669066929f0fc49c0494da0a2252e0cb9178928b00fc81b4943819a034c7ab491f833e065c8f94901833e065c87048fb832e3e5a45bc1470276464244cc13d02964372449c197033a4362043d027010e3e1a448c197033a474a04fc045013d001601a833910922134430800528e91006200969490ff066480d4877851a0a4480b48738dae400a429c1bd124633aa417c6d722c1203e3b082c706491f7635687db8e764eca3e4c15f2dd51ce633b868308bd1bf62d4859d201108a637e82290466089497442298dfa4b4c11493028dfb089c11a823125b91bee11697068dcf0b5c42946bb8966121c2418d528ce31b4c8c046438da6416231bd17323fa065c825452b8a5606a40c981a5205514ae4328191031e40ca18dc4f90635016e26b805b031e065481f44d789ae016c43944d7a08645ac0d8920889ab367c6818bdd0cd232ba266cf61203e05e482843ad8412162c1ee83ac899704a48d244af8cb210248d5962487931afcaad43c78ba21734133c15d01da099a1ddc5e10d5a1a22175c09105d50eb605d86c3289a120442086712bb50046023801084af051c0a5814d21fd075e07786e70317104c253412782be14fa038c0b9066612ca02dc191112100f603e9878802b1ce41ba887f06da0dcc01e81270eaa1e2c9e789010a3256cc1dd852b06f20e3c1c38071002a1784354929909aa158c1d6824b3076075c111864301861c842578549290e445c30381e100b6062c12b83c7170e306c57d8c1918421f6c61243c785860f1a12bc2c504ae0f1e08a933705d1095e1628795295a2154a9e857083171bec39b84cb04ae5434a8885a10b16319a02dc05b0316133437d873704af2c046208c1b18ae0f245c6418b913220540c580b9162a3274a3b8ba083175e4c44940158e7221fc1b6803d0eaa049c3c593cf120214ac1c383c706ea0dcc1bc838d071e01c4ad9824b30764eac111853f016a58dc364948103161e8443b868b04ae1314393801518f10f1ebec983b07c614fcb1c963701e61b24a1096268697411c8fc819722dd01c6038852b070e049c3aa8901279e1ce43c5803d06e60db443f837509ae062c88b4071b0761ce41ba83730a560de43aa92990f420d2c35783870776049c3c595b3279e00f443f822300e202d41e381dd0ada18dc243915d2596400499e82e1118d18de05c85f1acf62d7a0c5c7550e721e7c433853f2c7215242a5872103161a2226bc1270e721d543c5852b007a0e1ca78838f07764f3c312887f06ea1b243d384d7307617c226bcb571b7e32dc5f284d71b7917c62f88ba319b22f9a2f8c5f12a0a215ca4a91a71b8e62f46c745f1997232b42c389448a57049c3aa89010e721e2c01e887f06ea5dfc3d686752aea16e4111853f00fa057c53d43bb824e1d549e7862512021ce43c5803d06e60db443f83750776345c6188d0f16522edc6c382a11a26178494c84d50ca60bf429587ad0b7233fc1f48d110446120c1ee82bd09564c52295c2fd176e0e341c389e1191a08748d043bb824e1d549e7862506e61ce43c595b30a3200f41b6887f06ea14ac61d8b8918661af425883bb09aa194c17e85f1071a0e3c1c3821d101d17c63aa87ad0b06556c61743bb86da00f41b9852b186612c40938755279e189439c878b0a3230dc1dd824b185914ae0938755279e0dcc39c878b2b66240401e836d10fe0dd42958115049660ec47d82230a7e56c425188c10ad202d4b1b915d220e3dfca4081750a9a43ba295c73904960db40938755279e0dcc39c878b2b66240401e887f3076088c06188c10a7e05540af8643022a124686d9107032e407a1ddc5730775049e01e837310fe0cbc1a1838b0a56049ca4180b92a8a12446eb8c0b18fa18dcb38950489230b143ca85db0cd22fac5fa8b970c6e12c439b94da824f14ac3ca88b70ac60e2c1a1832f007a0dd439c81270be21aec39b82c30eaa520c2488b19163e18dc25897fe89231f2425887530fba2bcc37e84908fbb0b0c39b87950bb61f7235dc5f107160d0c197837306da0dd4a4186ba8be3049c295879507160d0c197803d06e61ce412887552efe1eb4a418583105e247c60f8c25183617c41258c18923f1eb42c1948304a2523c42a9439123e2e545c68b8f127f12c43a99546923f520c33485708c770f74a6988a12849049e295838b06860cbc1ba8127162e520c575866916b9187e3348bc887930dec1e441278a5622dc1a183730e7215ec12581271886250c62e41278e72092c45b857b0a56158c161812700e252c41e4885710fa51245ec4127868614ac39c824b06fa327c0938ba28bff43ac8fe817f1f4514ae45b879f072e0e2c01e837306da21fc1ba87390a562ca41a18c8d1a1e) (q (ReplayFast.packedGroup 6 0x29142e085bf0b7227ac5198a2f2b9614acb59815529e25b643b0840d14fd295e2868a4513d616e42df85c1113e0e34073853b0a721d54bbf97ad14ae091cad64a57815a0e5c0128a8d0f1127ae52285b90b7e170454486cb13d6295ca418a30883f1194357929908c2107c1e74a8d8e760f3a544ca450a1a16fc2dc83b32efe170452bc4c1071a295a543c38d129929165228a838d962a061118ddc94ff5eb43d54a678d6609d43444a45ab6214f4b898a67148a09b45304a45ab6214f4b898a670446224a1cac395257128964bf8883148a05cc51248b5916a2c6c5778ecb16e124ee387871d0e3624ea52cd5771c9504ae763812b1e1123e647c880702ee060c7b6494381ae250a4adc6752f41123e247895a9297600c8e0828691c7296447181911295238e828818f207107a647194828197472c8d490db207246741498143019607a253dc64922f24144516c1af245519265168649207128b60d481a32395264e516899294f30d0c1c3813294cf1d54b5994f1004e040c1a1838714cd29d6837920b0346465a1e9c40d07a614fc39d94ba94e334c43dc8d4490a725c466b86cb10a528b636981a323d1227ea8c86d70983130444f49a392fe220c0c789a3132b1b5c4ca49a392fe268c3698a2c92ef09b4295487392ee1b4c4394a698da647a2429c7b910a5299e3a0832494c30e3429549eb900e130436889ea8a1b14342c7853c9127030c4a6482f91261b4c4174a43815e0a14b61450d8a1a290c365875501560e5c70f4a43948616fcb844a438b1e14343aa8a4294bb0244178878894875c4c53a80aa936729a453346118c2226cc0c8818f206925361a58a7114ba29844a644c18982290c883450d8b1e143253bc27b2f5d29a636b8a68945b28b44414a758d96178c2f08dfb107514362868a6b802a1602286c75514d629d4136838d0f5614ac33f81550a1929d653594850446030c52b86cb094629d43bf8a0114b21306260889e94eb25fc441819114dd29ce9519107030a3ef2538c6d7069529be84786d3218929b636b908894d71d540938415071e0e643c487ab0e2219fc2af4a698da24c8a533d31b0da64e32530c191031e1b5c81c4a5d8dae29621a5c34b14ba06440c7902e94bb41740d1918494b3463c83381a3240528b60c791e8944b224c36a882e900f2894403489fa47245740b992a2898306040bb90ee885728b444f84c10855295e36b9518948b220c4bf8a5702e61b4c8b04649834a429216cc0832db2197400e82d90b2101d6324808280e701d40398a45260d20eeb23883b0da63c1252bd219225a05cc935497fa54e25fa529d241031e47c2528d193035e41aa51bd283231e0694901491f923e28dc8204a4baece29220edd3d303b60b924f4c9e922d205fc80549e193c2292c0c181811ee9238e1c388e2943f5e741bb4a199432294487b4395943e0e540ba8f7494a305fc7d74a4d82e605fc7d349e593ca408a525cfdf02fe44ba524c6770d06116a523c6770d06118a522c29325b1290e0bd9202947f465c95981a7241527461f889d12e1e28e60cb90ae928b01044a243a7881a0e9a51bc19b21a128be0408a2e946b0b2c1724a3380f601dc2a14a31882a1984517c07d0a8528b644f917c945744dc0bf8fe493a73f740bf912c91c74cecc1589d32fbd074e0e988e2935b26b40cd818f243928a66ee845e944b23e487981751f05288e0b0834e940305545004a1f872a439a50ecfa102fe43a22fec0810bf928660b981751f0d28569d28e2f293638a40b98e2c94273e540bf90de9423464c94381a5240d01d603a8072941f3dfc0c1915c941b05fc0c08ffa93c349b44f090fc94174c7484781b1236928160a4941294074454929817f1f95280609894f10ec2202a4e6d71b015d18d631a862d1af126164c289cc93fb03ccc4249eb93d627de8878fc502f2482a4fac40707d10a06138828093e305e47de49ef8d6611824f5c8f922d227a60c081831f0d27960bf81811ec9278e07896d693c306147d949df830a3f124c9d2191326423a141ccd7090632d2139c28304e51aee35d81bc887b10f4bde8e1693bb0114021803f20fd27660188035005e3dea4ebc199032e42924a2c045128927461f883f723a927364cc90d5027e43fa4e5c9cb0326063c8d949cba42e06648b749c98d96617c24193ac938f00c4019802f1ee1270e0cc9148938327040c7819523e527068c0819b248926fea7a8e89098926ee86a9101035e404a4dcc89121890c26184932723960c0c9754309861246fc17f91a886130c0418492e2936f0c0418492e68c6f0c0418492588a5718dc2954987931a261c0cb819f23cd26364c6906682671d8409949b5923e41624d2c041134926ce826819722e921960cf9028891740e424591ca891f035c247452b90ca14ac82181af22d526be17f918292b7256c24749ada2de06548db49ab831e06640cd9230930b050c4c249a7845608c4925495b81b6256a1fac3f526260fbc98c43f587f60fd498645eb845a08d495f43c5806617ac1fd83c4934b010c01f902c933f01044cf47358e6a49324d1d26b2432063c8da49a19342485c0d7916e934306a40d191b2923b168448e499792e230543dc8c0292bb265c4ae499f807e40aa200c23508011e3612b878c933b45ec0cc922c930326040de4999828a050c09d9186932f) (ReplayFast.packedGroup 6 0x2aa042c085002e2322042c1fd010a0d8c2bc853c86c7005c16c8362875310543eb4085810a29dc1b141fd802e0ea4042836303fa09b4317844712b6039c4a1462f83fa25ec4c143a992f602141b181fd01ce005ca4086cb04da0ea42e9862f2bda238a1b1c1fd010a0d8cae5801729021b2c3464983802e174c29e494392860dacb904363802e02143aa95cb222e19f4aaf81fd0d9625ec4c4898307a61dfc079805706c6153c477498988a6295a4c1c0852b9607f44a6497b802e07f404295cb222e19fcaaf83851286256e215898f0302135a4a1c08f10935cc40b841fd8736212450f8085002e08342e381fd011e5c8c1b5817108425cc20fec6cb143e005ca408a312db607f40424849802e287c04280e52bda02bc10680930b8e15720fed5cb03f907c60f886068ce31b5ca0f8991036246e2042c0170d960214338884902aa53c43b087a90a8610344a14849810a28cc061895b010a14f42e285c7002e1b2c424495b802e0214338853d12f6256c4c3497b82be5b6c543495b919e174a48fc1b114dd24164f492b113be443a338c0170ce22326a1594f08d1b28c41e94671810a19c434686cb0752005c1368849a90228c41d986d113a51a361cd8671802e520404286cb146628c406183d3002e021429e86cb290228c4b6d85c709a721cc417818513651246959906f08de4a7a1e9c7c90da60ece48f97da875310445ea433d938228fa166c67122dd0b2e86291e9034648ea0f5c1eb0f5907f64418a1d132629ba0f5c7af0e32562a042c755002e445c33e81fd0d960f4c4a1834707520b9438f81f50eaa005c88b867d03fa1b2caaf809109220f4c4a1833d29020d1c1d482e50596087c166871f076626143c4838d06d20054206842905b65c4c1118ddd0d1a1974061805d0bd205c404284d303d62632269c6d70f910cf619e876507530bac1d484d283d71da44dc8a031456241419c88490fc24f54b5a81eb1fa912460aa96e487a7005caaf838d03fa024400b91170cfa557c3aa86cb002a0d1c1b4838f0f12280420a89b5281a03ccbec8171266a00641e9853b130e295c0788083044227640fe8091002e445c33e8a01290227d44a280c9130a0b6c3b4927b149a0ce4426947513a2232424843d38b020f4a0fec01703fa0b661c6955e847705fc17b41fd802e1b2c88b82d9128608ec1d9955f07160e1400a91170d0219d43aa8377050e134c012802b2fb207f4062898289a75a3caf484d2928719fc33a895b08be171454047c9931225ea064c943019108ee3aa8155026200a4082810304750ece33f86750766088c3e48a288767171c2e583b285b3005caaf838d002e557c4da96bd2902445c3aa86cb143e0e141c3940d1496295c53485390a76153c52680f1002a1a0433a86cb06ee0a1c15f824305b129a65358a4a94af17142514a4b802e26d4b5e8a1f149526264c497c3236d29364bd86d71319292ea068987aa26261cbb1819b1425261e4c3819f033606048074987af8a0614be343d38d96128c1e98986943b1b4436b941f237206c484a48e389ae238c36889c093e328740ba81731eed26d64f889b50b8a171c00b955f071a29164f586d70729287e00b838f2abd27c653589b493d727ac8778a4d240527ae4f58a4d02ea3dfa4f5c9f1220d26d600b91170cfe15724c1c05b09ae260c36989b493a712444c688c982fe23224dcc9d324d526b64d697cc8a1b10442324017802e21bc2864433886610bc7dc491b8f461c82464cf93032e3d8200bc58f002d12de15f897e85bb29a48da42bf90e605fc41740178a7a163c00b423b8b225a3a00bca83002d07a638796390f11005e3aa80170efe143436584150a7e58e4079812703d2232448d41e98a1a153400b86cb082a14fcb1c850d024e246c2aa88ef070e1e9cb89855703d2608cb9782dd27e507a62868755002e1dfc36584150a7e58e4093891b070a0e1c2aa88ef002a1e9c25b803d057e0de431289eb05965f6411d96e10c460f4c53981e90f6e16b44dc931b26ee0a8448941e993c2287c0f48c031776341c5f34a1f854207a24f5c0150d9614343aa80170efe1054093853f2c72246c1c283870aaa23bc25b8557143d26e65c18b4516aa27e45b644b781e612da48dc7550efe58e407987852d82032c1cf8555007a23bc45ac36b096f0dc4a1143d38dae27820f4c4b71169032ea418ea50265005e286854d03d2108406583850446005c3aa850d1496015c546873b01e507a611180172bda1432065c22319aa005cad887550a1a1eac2a68a572f5a10341458065a9fe0e7a00bc7550a1a153400b8a45304611941c286ab1511005e286854d2b62005c1c6897f10e6060c4d940178eaa0f4cb8981e90a1a5b0453c821d0a9a088c9bd80152b621b2c3d586750cfa1f6c5478783073e0af4130836b04ee019453983091372032c4f58ca3197206642b9801680cb019448d837f2a1d2a3e2aa878901e61c841a394230aae1534bce43ad87020eb2546c08f139a2a26bec968e94ff023c1af817094af088caf64a458f5615341d949eb8f6e17066558cb51986337c73e8ccc8a1b143452285bf0b7227ac2e087a5149602aa2e0ca4513d6056c2dc85bf0b82143452b8a7f2b962a1ebb6846494ff5b742954a578eaa5dfc33e80aa93d729144f595cb0b7e170452b838729e22a1a52bca570a1a)))) (q (q (ReplayFast.packedGroup 6 0x1c3c33b85e3054e1a32004d84b002200240af94ab00c615343ac8aac80c70024008815f2956005403140d7a4563fb40bc914280c70024008815f29561d641b18f1d00c613fcba08a4b071e035c36b82cb9342283a06bc4cd0c9228b48bc4011b0960044004841501ae1b2ca55807d0cc21534a404215837a09046ac40d78012004406b94ab02aa5b4c44940d79462004600880b194d6612a008c0090efe1e1429b8759082a612c36582cb01ae114418d865d0022153405897350c260b32008d84b054e002420a853701ae0b2c365831b0cba1824008984b0eb20d8c22584890f0a1364308834b01ba13ec4ae898504764544a9881a324023e6c8fd83ef074608c410a886b07c10c6e06b83138d96082a166c2cd08590afe0a19065231a068c90041438286413c0cb9176828706440c7903681bb016c26b889d0336219206bc0090efe14dc3ac84150286035cc2582a7001210540a18537057e03744a642bf82861d64004877f06c614dc20a82be82871d64004877f06c6090c18984f9028602c4b55956d00de1d94125837682870c4c27f84f90286612a189c0090eb21dfc189831b0647572c4a6431b811e02c2189c00930961d643bf83630626153405880950f921b5c4e943138eb20d8c52242eb87ca5072165c0090efe1e1429b875905960b3618d839e85971aac004877f0eb2612cba1854d01620094b9a9733283908ee0b9823a81af02c404780d6857f035c52242a789fe13e40a1c01500b9035e058809513c502c6079890d02e1002605886cb001237a2058c0d70286292c00496d31456040405897208287035c004968d2da65cf425b411382f2220a06bc0d730960024b69973d0a9a28aa06bc009107e0b74b69973d033625fa058c08f0925002629b80092e82002403180b109fe20fc06b8991071e06d498586d12609035e36986d714de06d41c7935881630b74c25800900c6021c05889910a9a068c44140b1b096002403180870da61b5c2a682ca810f0b7441f808714161b4433840878dae247a031c537108d002629b87590a6a612c26c82cd09fe140c0318a6b132a1b2c4bf848901f210a422593f1010e0324058927121fa49bc934926720ba0e8c23783df2d6e21b443083c1022618e400440b18c861b4c94f929520de1244191886d10be1f843f498450542578a043c2a712fd018ec258a6b0d9614d4c2582bf09120b3428184ff0eb226542b184d90852114422587db13b2021c1fa80d7054e0324189878901220bac0588063264a067c84a4063845e018a058c1430292449a031c0450fa6018c430887501610bae988819f211508be11782350452502c95e42a78d96270206bd317033e2704846408793b21f6c28184ff09f214dc3ac85350ed21b2c26c80d70da61b3c1e98a4d1382294c1f783a314ae297453382a7044a08ac04387e30fca218c47483bf07821ccc2f7886912121e643dd858925a24bec175940a94cf295c1d183ef008a035c28e947529b21f4c48b87e310c2021c1e082630e6617bc43489090f3207143dd4a5d81ae0c8c004886d054e1f840434a57a01a067c7b44087815205fc0434a53a6e6067c85a4a4d82860524189913c87a74e140cf89c1217d0026022800881630e8c05883e0857f0b3427f8759132a20fc515819f03420afcae5938314da29ba166d84b0d960b3452683d312fd2936166984b0d9629341e9c54d13820f4a526c2cd30960b740cd854d107d0b3636582cd12fe29343698a52949b270453a46438da63f12166c6cb1456294c166818f032e270432142cd8d96294c16681910da62932529c9c1069529364e09040932b2974ad942dd932a0b72525c0e52e7928fe44681bc94631b2c6f44a2b92fe220c4d1819509fe20fa514c18110fd0c6e405831b025d10de1bd843683d31c540f448f9837e23e23c6c1430f19016e0b2805a8dcf0b3c37346fb828a1bea10ac03f04290aa611282a881b30cbc06c494381ca250a50fc10714fd17ae11885ea943b055cb1a48998286226225dc717015508de3e284ba83a708dc0e947bd8d861ef223cc04308f10a7ea95829e89030e0424041c78d7e071a507d089205e06948234a0d86ba0e7a500d5cb100d236e50095b28edb60cc3b6902f033241723c1c19b033e40f2189c7830a6e236c189958491c75b0c4714a03ab265c82500c3711de527a6357868893bf10444e8c0ed09552736b698de9139927060718ddc9373101c1f249b59f16061486a49a79eae0614809499386020bfc8d6498f851e3f4a4c4d2df0ab9238e53393d8907f507c41f938e90f7269c924822d24c518d650688e2810b18d40424475a6ae4d84984443388ea10cc43d4983930626240bb81831f592626904817d1f85260e804924102ea4aba4bdc36b09720d9a236c46d1f81256e4a08ed891c73df40c19156900f201c47c88e31f36061487148e382fa05ec7b747d794e6283c0bf818120010ea6018950885ef0bdc5298195033645f217bd2072326069c95741fd83060bda042cd831af9005e00b80852dba056ca4086cb03fa1f5c1d4974d12b621bc13688e292b70e6c3eb4943acde1fba3ebc1fd010a056cba686cb002e520451887d710de5b744d147d783fa02140ad86cb002e5204518974d107614f42e3976901561c5c2ad468d882a18beb12865886c7056cb6541fd810a005c88b867d0eaa) (q (ReplayFast.packedGroup 6 0x1c44288417baf562a0c0be817b1eed2a0e7d0818521d129be1f783f326d9298e1208dc894bf06f41208a5f14c629ba540d1fd02f644024c7c18103063daa45bc031006643e20a0c8b7131e050486a478d8f1a3e040ba90f08f1b05fc0b98fa88c8f191c7b9817521c9191e0bf81731f39095e112911c828b1e3412b9277028a052488441e783ce41d203ac64700e926be4d7918694ff2fbc5d882e7178929e6aa88dde94eb2f045f582e7175929ce022803f213129be1fe94109393617c2ca89c92ae529b60ab93ee85070a0c6744a6b8ade15b4655468d8ade1a32376c74f0dd9121e5358d49090e3662535c48318d129a62d285ad14cf3efc0c2910894bb458c954817f2009295eb3b811f097a4eba526d50f2d8a2932529ca5314ae060c0bb8f9e94af486c0ba8fde94a747e4936817d1f65290ebdd8a43030605dc7d04a43948647ea528ca5114a606040bb90e894a75f8c89d4a51a3f649e40bd90fe949b3f8c0c192729497292c89d927902fe3fa2525d3bf0302060c7bb4a4382fa3ed21f3c02b07cd118624c86a508c127ce31289f28d271a4c150824f04d528de128825315e928c66ff94631b8528b616382e4945710f4be047019aae0b9c65044ef89621e5416187372b850c1e25883dd0e9e242c484949528726074b008701060e189473384ee93cb18fc4f28cb094233c6c0de4a0f9b6606f20e9c1d305c91be63a986f8838f0f740e34a0b807a0e7a4f8c7710ee64ca21d0c4b1074127969cb87dc93c701742ad487393e221ca4efd7353091111e29186a704f6238c22382ea938718d494d49c1830245021e9c3d302b615124d0d2a3247205d4800497f9be63b522ffc68f216d12fe2ff84bf1f6e05cc7bc4873a1fe3ed40bc91fa85ab1084b54427981ce09e4a4f425b910625fc0ba887283bf096c16a81de85230a4414992da933b19e433f86e8880f101c29f482f8e221c5c3c445eb9102157a117c5eb045e4b041159302882b105452180b4882b11644714127882a049a089c82f022621ca4cac4d72f9d220633c867f08425ee221dc43b1101264647d91fd036645aa4c7c899116e4422119c2b51e9108be119822e91d324f42af452591d2149469e48e9afd23782244c8e9091124ee03f80770955247e68c85211a1d06660cc8a368913355c2928d6c834b069485491cf034648ba0d2c48920aa069481e489d913a481494281a52321247648f891d239a068c853491d834a06a481d464f811a0ec452345af8b5e193a46dc8db0fd2069481f45af923a16ba327c91d25561674950464d8c9e1934041489391264a144499205035241a248fd053245a06bc8bd48db83521fa221dc8db08751fa6855923103464742275c7e909d5243605e80252df1064e486819318012436918819d20ad236e46d89ab22fe06848b9477d8f021df439045af8b5e166c95248fb834e06b48c448e98a42146c6b041998332064c0c791ca833348ac0cc917891b7064c0c791d0811758542514089811602247b1489daa722672449c893245a064485348938326067482948779202409243acfc311f63d9a356d0ab23a2065c944442d885a2944c1741f18d5a07c2436c75b2e5915ceb8e8d770ae63732435c0e92e9e12e402f443b88764822434c45527b12196357982290c71084251486181d257b242fc07b16091cce2ec873310f1211e04894b68fd306640ce903a8803053420047e5999a146c66147e38fc6149428d8bf68fc72fb42908be48fa71cbc396873118bd1eee1a1878e8f071a24b61943c8ecb16cc7a24739a3264a6c27192a88d1b15b46b746718d1a2b522cbc5970ce11bde24e849701051b3e03f98948ce319c42cd85a125511aae12a802c8d1b16a42d685a52541192607d98848b2f165c3244671a72216cc95746498b4a16b4955431b8caa0c6a321c537035e13fa31cd06d035e4652315c62b0ace15ac6af462b9b1215946ef43c5811a0f1428e8ee48bdf02e44918d43182662f46da45379426464a286c26d119e1bba223c2752c8a111c34444ff93ca41aa027c387290604cc705804e8927124c8868fc302f2482226bc4d709fe0a341488f5889ff263c7ae44d7896e05e4266c4cd051a0a4482244cda0960a3c90944b790ee447c147901a8927124c87a81751f09124e0bf81731f5912463639786891306a40d7917c889b45c4824819723f510362068a10885b10b40cc8197215110b68e7819d207910362068199031e48ba206d17d0326473a1fac9c321c10f860ad984287bf105420886f087a7103428642b7866619a2158c2b1056e020a175c6790cfe1bba058c0b130c61d6429a85932e8660f4a4097d9070e5aac17543c1871614aa1dfc44d2fba1a5426243638046629a0c4c37903110c6e32597390c410b3638a867d29d50a9eb4797ac80c70c64295400980120e34c1e4059aec61e0c8f88197219900460d590608013612c00480111076016403187150e36153431540638cfa13fca2e405980b21b2c0048011107627044ef8a5880b3002438a871b0e3a1c3c27f86f68023612c004867d00221534a2e40118d96612c00497670e1e19dc2f1868d002a160436580092ece1054b1c92cf2c9e020c00888db04161ce2008d84b00125d9c36592cf2e7a004438d871d0216018c39c805914b1018e20a964f0e2a12244e0893a80231b2cc2580092ece) (ReplayFast.packedGroup 6 0x1984b3f8113096605149118a9b02f226fc7f3425b82a2040a07ec6c7011251bca66800301fa152c12a948329de5964054870d2e825a2436786eb0afa112c32f8377050224b212ac38f011105f69f2858081fb0e3ca7780a90e2e5d049d786ce81130e7c3d3808902fa03f412a854b0b26096c2be853d06ee2a1cb2d8a3e84b71e9c1c3817d01fa572c001859305e60ddc05a80b30f3e01dcb61813514b1095622984a283bb06f41208a1106fe34420a2c4b32b32298a07ec17d0a9602240018593073e0e1c3d387a5028a077410580f104aa0ddc20f879d0242047cbfd807f00fa58e401387c303f203f212ac20b119a0e7c1bc856306ea160452c86b308be5fec3918745099e17dc12d85ee841703148ed80c283bb27ac4398ae10a7a1e320a2c20b1276128c467853d026a29642be8451089603240908377072a21cc0a282610502252c154864682fb000ca4280890b260e7c1bc83870f4e1e940be95cb04aa077433c84211102608403b845d06ea04d4338894d04e735cc708857708550776a4282550abe09cc543853d0e2217ac260867104961aec460824103ba085212ac863150e21aa0bec807148656cc13988630ce206f43ba817d247a2a5495440898d8e02247288f4906ed0226054839f0f4a1b1cc3280030b26104c12a854b01120eee229964484ab104ca4283bb10d603a422340a98d8e124440240898d96233c370853d01f25ecc9c395f508260f8c5ba86892c060224311825503aa197cc1f83768113104c5ba86892c06233c07c83e32bea589c32f808915460dda044c8cd0192158c1cf837904c20dd414085850c0e1c8c0908581069604e421484cf011221ec2d988988113269415692ad104a1f843f6851f011202a40e28fbe8fdb0fe4308451fa0a661147d444cf837a133c12083c582ce344207cc0c9142a0e544398689046205143c68775037a16cc07c9151007e0f14147864709a708f4b0143c58556147c5fb43bb900e09cc21082eb0d9e0482139d4850abe1c44bfd40738de21fb437740038b265f64001946f07c6585c73c832b29f653341b1854d0aae0e3ca418133043e08bc4e8866100e65c8cb1a826106ea04e411482c9136508a61148945096602e4184894f04e62b24556427381b625e49568031096d01cea3789d1071e134c25980b914ea298c18485a900e508be1c783632906087c73c946f06561b1c32782c9011f01cc50887e326b6431c0d791ea80070d8c2a685570b26000c1398acf011e015c117839f0f4e0eec1bb80b304be38944f443bb84ea2a1c1dd85e30cb214f450c422f82022614ae5844309465e9cb288411080a104c13f8275300225141178429073e1e9c02f800b053e251c7808569078909ce001854d04e62724432885e9393155c139854d06ee27bc001885f873e0e1cb3b89e114961f5c36b8071139109ce00183630a9a155c2c9820b1276128c08c959513c2292c139885f06ed09ce4f086b308c6102c9cb8a4b009e5a2cbb286611209000e1b1854d0aae5f642c986cb30ca1b1c8d1940d0c9e0ddc13084910d4e08cc00182df08262b3c02b8a8704e626941f1898500360234095800b19ce39c429e8221255a0fbc1fc8f308c9f1a8c1ba8e2513bd000e1cf940d0f4a1b1c1bb82332cee164cbec83770d4e032436386cb0a9a155c4f0800305aa193cae689fc8007292c11897d908260f8c31a83770d9e12944ba8af70796000c5378a690ae52b8e0d18f5c95c31dd4b394adf8d4a608a56ed6d32e7929ce362865e93876214b9a89c290bf4a64b4589050826217c25549c3804e097a001c261310a0a0408089c7130a000a31ac9c30c6a44140c28fba900b393c1bb45eba90a2a1c1bb41e7b0720b52022c0e91e4a52142f54003855a4ab44138805008a00fc0018a7303ce407256dc4c72d6d253e1ff83fd129d2b56121987103fd2b3e07d8056959b002400b4acb919e14aa561c20b12760d3a2fec5fd144529c6061852a8e831d04429897106fa29c23a0c0b906fa53846a1432d8e820cb24dfc7730eea48fc0bc90068fbf0b2c36b8a7a81fb51141cf87a501fa26fcad996650fbe2b0a564c4b315661dd43b9935e958b12cc3ba891c9537044c54d441fa9f2233408f8121004201fc0608a592ff61e74255841e95873b4c75e81751c810aa63c68775037a16cc1544ac180ee048255fc17d0eea16940de417d82fa3ea40c1920482fb05dc0be8fbe957b4fb41f24abb816e14aa55cc0e5268d2a9655d89b309652a6e2598aa50eea2a6a55bc021023d040e0988135004e040caef497992f20aaa559c07101720df461d4ab1a29205fc94443c3a50a44048c4927f2502131c1e14aada6061dc497f4aa5a2721dc489e4aa383f260fa550c6f10dde102436283e48b4316842494a19acb658b2455cfa521da05fc900478d8f1a22aa40bc5af1dc6165a23cc21d043e01f440b42a993b2454445582a908f20fe44139103249e212c37d49f7943227da54ec07909492a6e3b9916485bf0b7ca0b4a998cf653da2d0c5a10b3622aa16fc2df043d2a560ba90049527185ca1b49b78242047c03b96fe932726dc4c991c2951f060c0c08f508c8b03a43224a8d845608c411292b484e7598c13942578462095a2ccc59f0b3222aa44cc22504624b920a0c89902812a2634188808c8f191c7d84a8784ea0a143444a838e1a))) (q (ReplayFast.packedGroup 6 0x8dc09b40f98a9a0e5443980f92d1625744fb823b2a62134c3238303099b214c05c40f98a9a1a1c340867b011e1b2c50b84cd046e03e2266c54d011e08dc29e44518d0219ec4e1880686c30dc4047432b865603cc3d193e8867f1c5cb6a432bb10a155448d42d387ee4ab20bdc08d07625e2cbd38a48811f023c38a867d2bf6000a047c08f06da000a047c08f00060dac4db810b00060e1404782d306d63b8cae5959b02f6069419580e5073658cc3ef82a28657000c047836b070a042cacd817b034a0b4ca418ee306560e7c03f93fb144a0a8a195c003011e0dac1c2810b2b3605ec0d295cb065602b2169c003070a0dac085808f2b96566c0bd81a505a602b41cd832b807a0084180c12f0a550b4e001808f06d60e14085959b02f60694a4195cb05a651bca668ab901ca1984b9e82ff93a20d82169c39f2b264f64010945b0a55069636386a510d635d4377417bab5602d4bd78c748217023c001810b06d65c8a085c17b011e042c001417b82f6023c001836b2e425e9c1b6958d0cfe1534b93845d067d05ee047800330ca042e1ae836b14060192047c10b0e3a023c001868506ce0e3c50a88cd04162962089c11306020bfc7c6916d02ea460a089c4cd06063f4c92d81752425042e085967f021623340478003070a082c295410b834a5334a37810b011e000c1b6839b07320e3ca41866102f60a8c4e8811282f7023c001817b0d0219fcbce836682f7023c0bd94cd0006566c76e9417021651bc3d587190ebe0d9c19595a90cf623b45628453132d0696085808f0006201c1b682a3070a069425f425d89ba1a220d2d59b132e0e04429410b8d8e023c001836d2c0e61941c2870d0e321c5c3af875d1dba0d9c33d868704ba031426b946f299a0e6cad4807308a21bac08597410cbe01a416982c90b02069226bc003011e0e14b03871906ce097406284d7119a14aa26bc003011e0e14b03871906ce097406298650eba3b7410f875f0e1a191c25f852b016e054c439878d05fe1dd426b81bd052616cc8a844d7975e2e942908ba6899b46247c7817522e512de554922088a3055c08e974105ae1142229c4d70595114654c8366889b524c1b34447889a111c82f81a3230d111e0c8818f206103660308286811f023c001836d0a9a111ca3794cd07360e645ba82c91e9e3c2406c8f16888f59dc0b6d64b1c71023e2a6808f02da0e641cd94cd28de000c1ae836d2906198456e946d06c30b245529301268203f49a1408f8a9a05b41cd94cd28de000c1ae836d2c0e619436394830ebe56a4039832b2e8e0b2410e808e867f19c451f416d867e59dc001816d0a9a0d741b5859306c20f06a06832c86c324645058130869f5b041964341837a15cc3bb8a5c867f000cb3b835d0a9a543c19f87d706820e5c93a8a4b15c261942c9853d234613aa1a0c39f0de20924c3286c7290601fc039433f8006155c1ae83612c2a0e7cc3286c72b2601fc9f284a4865b08a4a87819d035e26d421642a9979a300c2bb842c845313fc54789a683bb49cc181925a82671a9c36397b901d2598207ec6d32acd011636e86e32e69000e02288cd000603f4090811f004201dc1cd838d018214aa07ed677008902a63a089f1012742b4448928a808b01141cd8002808b000c0228377015253fc0568a77012604ca054c003008a0ddc1cb80fd100e21cc2be81dd0b2614f425180a883bb000c07e838d097e0e5c43985932906619429e93d10f1a191c3ba82ff037a330428d8cca81fb000c0228377071a0e5c2ab854d06c6543c94c8a4b0b26520c93a80fd234607745598659120a1de44c085690c850776363864e81fb0e5c02780fd007a565207ec38d072e0ae432798570d8a1c3438995de808b0e341cb827b055e0ad41ba804510e612fc13687410b261d84a41852b0206055449d80a98f1a2b844f540458a9a543c3a08593009e5b04aca893b0ce20772001c0a900062ae442e8003008a164caf780a92b9603f41e0407f80fe02041a74045808a02a4ae587610b2608a4001834101fa1eac1bb86750cfe19f4154879d2dca14aa154d8130f4105163f18a10808b02a4ae5876130ca164c1148003068203f43d583750cfe0aa4022832d0a7a28940a2432d92ea05144b888930a4a283a0a2c14511250aa62af85070a5501162a4804482e713340b984b684530e2c00140fd8152015c080810706c615342ab80030b2608a407e95930bfa2b0cb90867106ea28fa12ac741085a2704a8040fd870e03f2114d8650d8e564caf697210c7a1244a2f8a868153000c42e80a881fb0cfc3b0832c815302a42c9800301fa0e641ca838b097e08a44f586d70a7a05143c64229900e24ec2518f230afa1e340a281dd12e2149207ec0030732000c2a6838b0152164c4f080fd0fae1b5c259853d0ce2298a07ec9192e8e24ec79180fc8153000c42e800330ca564c9a385930bfa08a450a838b015253bc38680b7159508a69a385930a9a24649bd838b01fb543c2168a6903b90226b7e852a80070224154800301fa5bbcad5809306ee04ce2be9813049503f604482a901ca073409c96332b962874a3780fd13a2164c19594cd0006098412a948306ea19841f48133043a08a444182f312e2059c698441f947e0bce49185ef0f72265c4298d45317a36da154c08928de03f44e885930656533400182552906) (q (ReplayFast.packedGroup 6 0x4ae179812b02b60aa420882cc82570bcc13982a9082202c41178ad702da03a4a428b8102f6098466a8145025602342f185e531360b541f7853f02aa59a40058139011a00d40f486cb268a083495642d59d9e39ec0c08f32845f0b54117827305fe0aa2180cf4d1e7a167c76a42d58cfa445a154c7150e1e0aa416a8788859b09cc058853e85530bcc13980b105e609cc33e85e10cee178cb898dfb059a1bba106c20d05510bfe79283751dc50bce38787150f160b5638a867d285905360a6814b1d910aa676f8efe84e7163c26f425f8e2a19f4433425dab96037212aceb31da509162c785d4845f153450a420d8456089476d41ed8202015a0edc1bd04825a8a097c01b025d05663058a84811705641a296d9023500f601e9659011506960d28a0729090696b46816c828b05b4a7f948481f719f433b80fb0dd502a6036806b16e9022e0a2803d0bc2178c0548659011e0da41b987150cfa1eac1c5838702a659940454145807a1c5433e94eb007a02a40a287150cfa1eac1c585930bc2178c32c883b096614f4b324145807a023c05487150cfa200c3d585e10bc619641b483730716022c6f49664815300f438a80a929dd04be034811a81f7517c37740a9811e00f438e86770cfa0e3437586ef19ce1a64209807d01525a342a385b0815300f438e86770cfa0e34375808f0dde339c34c807d00f25b74061831914b100f62c9803d2b4e00f41c7948307320e6c047836906e60d84a3794cd041a02a4097880301f6055cba0814502fb1b1c03941458cc21d0448e82cb14f62b8407e932e825f096c3b095a881f75334a41808f1006076c20f94cd041a51bca4186c700e621ac48e8453028902a601e808f06d20dcc2a68e791006155c10694cd28de0e3ca418399073608bc33082fe8127185432c40898d8e1a94a49825c808b1cd41e1403d811e00f402282f10112024c1cf4089811e00f41768089011e02442a487a50e410226044808f06d20dcc1c3841e81170bcc0de4089871a0224022808f007a0bb417883610122022c0d28a43157e1a94b4687a70a1a10aa044c03d008a02241c68093ad1a25da044c045011e00f417682f106d20dcc1b08091073e0de43d287210a92023c048855301120dbc2b984cf037a1dbc521408b82b60f7c27a85448113157c38b84bb2daa1b3c3384045807a023c1b4852705da0bc4044837306c20244567854d0aae1554b4687210656164c3e893df0f4a0e7c02286a507a6024c05486a512760c62022c39f2d1a022c022886f012602a605486710379024e12381e5057901161cf968d01f605c45678045012610b40e285a91315024e0de82a9012603ce1c0837f1921024e2168a4d0ee6024a01ec36102fa5aec04780f30a9a04bc1c68a7701ce02b40d28021057a00f412282c7060104be04780f30a9a05f41b096bb0122097c04780f302fa02241b987a708921602079c36102fa5aec09781a501e60e5c1c694ff015a2944010852b2d66224c57084c111ce110a079c17d06c25aec079827301e654640be8361025e0694047836906e61e9c1c3886b09821b5c25982f3111903ce0be8361025e0694b5d808f06d20dcc04897212f4e015c50f97d900f6040408480f30b26200c9ef87a508ba0f8c0328671065e095426a412f86c205f4b5d808f06e65e2c53b80b501665d3ca8c8077004213040f6812f04e7023c048825f95760e7a097c387025e1b5c13985a9085507b60598023016a01e403d974f14ee023c36386f10dde01cc350948306160e2c172871f30b905f6047836906e607b42a6825f02fa0b52177d4e901710b5625f82ef0e820cec16381d3101d05f604781ed01120dcc363817c84bf023c1b481ed0a9a158c1b9836107160e34439839504be5a2c3d2838713ee134c26682d50c8e0c0ca9881c5037a1dd43b7878d159a2dcc708953b1a590b568e08a350fb1097e0478373011207b43d3817c83db07b4a878807011e0da42aa855706c602241b9836101220b5412f80b70781097e12f839e85ab1f443a0425fa9de1b1c38c868905ca1a848ef41ed900e023c1b4808906e60e2c1c68a4b04be50340f6425f900e155404787d1083d07b62c98229007e032440397d904be07b436393e883db1a8435281ed2cae1bc212fc807011e0b6c16a89d90a7a1e9c9f4825f120a1b843eb867115c215cc52e425f868210045348a5c81131a0433d808f06d20d8404880891aea12e403b825f05e20bb4567833f0a921c843d2839e867f1a1c19f855e84bf0d84044867b0d0235d4047809104be114405b839e88a30d84047808908a2097cb5d852a84bf1a0433d96c30d0e0da41c5878304bd11461b080890d0219ecb61808f06d262c2044c6810cf6023c1b480892d1a114426e84ff22b214aa27fc08f01121144178839e89bb1a0433d864888a3023c044968d05da0bc4340867b06d202443d289fd01561c842a48a43157e524c21540f982ea3f5a044c6810cf6023c1b4836108a2153407c8089072e45643d587190ec21d7c172943d004204dc2954089811e0da41b0837308a2153407c868101120bbe25f87ab0ec21d02044c08f06d20d84228854d01f219ec0488a99142e520c1cf841305de02dcb6387e70896022207cc08f06d20d841b984510a9a1e941c3838b071a134c07c809709af50f412fca3504bd134e04780911016) (ReplayFast.packedGroup 6 0x4fba20ac00b08291126005877c8887002cb7144318016211a20fc00b31090fee00588e287eb002cb7243d380165ee2140c00b05010f3600589fc8787002c25d42f980160be21d2c00b074902ae00580aa8783002c29143a380164ffa1cec00b27610e4600593e486df002c3fc436180165b0a1a2c00b2d990d0600596d0867f002cb6a432b80165b2a194c00b2c290c5e005880a860f002c4614301801626f217fc00b11dd017e005805e85e7002ca0742df80161a2216ac00b0e41084e1098954859b176c38588d8855702ec129841a84d30ccc13442a9818e50ccb00429f853e0dfc1c08c8a853f2ed45f08ba105ce2f62112c2252cd509ce1be934c84df0e443c742559c460f746ff4159adbe0562117c02500561094492421594f212ca107c75d2c0d03a638480e8841b1e343ba8872832349948448191242d05660ac852a83f70b041d641f992ba131c30841e990ee5f1a0edd68d0242047cb3b80770042030406e41d18d72624a0d4c1a92f96067c0cd903a835347b4955417b82f6124a0d2ca25034a29dc4fb41a58da2289453b89ea81f710ec07d8991135645ca0a6cd2316660bf4684814d1a2d06561fa910c832706844c840118022064c0d681a1036a410a0c9c011032648240d4906c802306940ca801123f906560ca819f209506960c9928882f75b7c0ac80dc82db2ac47f941618e2624820acc1352ffa04da0a6c30727f102de0058781016d022e045885c82972b540fc4147a8120b7a0a2c16511b504be47494728257041c45a41278aea17fa07dc19511f502a629a80a881eb161ca8b40e98e9e3762063c58b127d02a654186d8811b1b242b8400b824e002c036806904e6151c0058159041a0232005c20d0016023613980c70151002e106808d1e9e002c13980a90cfa19dc71280e90dd21bac20882b9126503a609385e10bc60ca2046c273029a002a021c2151ac21ed46b1400b841a09cc054808d07621a0c33b800b148e537c02180e9041e1fba074c20d1e8a023474284c7045e3d3c1d88a47024e19f42f085e70c7a4c843b890fb1ba5010e04683b1041a2924054812705fd002e1068f450152049c046803500863d3c07a967f2d1a250c16d800b1d46390c02080e908623cf42d8826f08023c5c1ce80fb053d03d6106812b1c863d140468e85098e08bc7a7812701ea1dc4bc1412b845e02a4ad580f58cfa08ca021c20d04e602a4179804329f23a12021c20d01ea390c09385e30bc21964365808d1e8a0fe40a3812b08623cf41e68ce72b7a3c24110824301a6010a095c20d1e8a023426382f30152049c38a871b1ab2122401e966c81eb049c2f185e10cb21b2c046820d1e8a0fe405480352b565b7c4a18261056a399418b8e851e1200fc0a392ad046203ec78b40e9841a02a4b3f8127011a0ec42f094fd05ea59d487d8d7c81530834093808d076217842f185e704e603a4035804b009a02a407a8ed52a4e3b6454f8ab527b607ec1ba856f15a103d6074812f01d201a40368273041a049c2a38159028a09542d38a6481d3083404683b102962924095841104e6049cb49808d01d205b476c812b041a0ec40a58a49082210a407a8273024e1a0c33b85e30bca39bc2a384c9027205840aa8ec9001608d428e8abd05a905b60958273029b049ca96814c81d304ac0a5827302da049c106808d076229243128a4701d219f4341948508aa21a4a7f8f49139905b6139812b041a049ca96814d1281052e13980f502da049c2f085e303b615b40a5416d81ea04ac13981272da654b40a68ed902da237c7a0416d824e023421785ab0429010e1068ef900863c240468035255a0aac1308ee92b4607a207ac20d1daa07440958273024e02341d8853d2da654b426c80f501061044524816c81eb0234106814d1e9e0fec01a85e30bce04e40ad816102aa3a1478b8ea301ea08d451382fb0606086c77c416d84e6049c2f185e1041a54b40a68f4f03b65b4c0b6970d05520c020a6c127289d052e2b4832a8257083413981270bc61784095814d03b504ae095820d12b504ae1068273024e02341d885e10bc6179432c814b0852292424b83cd28be56f41f2814d02560b340de82411b8e36340bd83a30a3a0f740e894971da505ee79887751e21052e1068273024e052ca2f8e25029a06f42b9820d1e8a1dd478b414b841a09cc2d1814b067e15ca0a5c273024e08342d182150bc617842f28ed51e8a3cf40e8814b034a5bd4204946b09b2514cb638ef902f6297a0d2c20d011a09cc09381bd04823b542188e430e2a1c6c0d28db90a26281c75f81912b9639920d2c20d034a3c9a0acd55d024e02a4026804b009208342f18f4f1df23ccc7938158867f0834712432b824e17842f1967882db08340b6897e845f049c2f185e10cb208340468f451e9e3a14263822e82db57b40b642ffa99a339a179c1272875083610684de859b05ec77682311ddd083610682a9824e00f212fc37302410836106867d0e2a16ec3d4420d84be0832117c1270bc2178c3bc822e841b09141cc839b041908be09385e10bc6223a106c1270cfa178433b85e30dde196441d8e1283d33c2477c828f1cc905160a2808c816314c4058417b844e089477f414d829a3b4c2d28ed4829b16b43b2414589861324741412b829a5c2c769412782560bcc13980b10e2a1c3c1cc81270f11))))) (q (q (q (ReplayFast.packedGroup 6 0x32e40eb8be680cb000c6e4986519721b1ca40858317ce094cc1a8d8d1b7202ec0b3841a8007000c3aa8be704a6042c47a885700ca371c36494810b0651c46c64065800600546e68be7021619ac2fa8563086e32e4a1583870b0661f4032410b86fe2f9a001c00303160df465c40038006062c65c4003837a2f9c16183330006371c316954080070b6c1a88003290101961c38db92922074ca4186811b8e36343a783dd00ca0594a3e83c480cb36345f380bb070e520c6e38c5d30ca372413b80651a22094c1bf82c325f20d6c0918857009e52541a181d1037901966c68be7017650ac1c3959b021650342a696770686019411442779b1a2f9c05d942b30ca37240df95a7037234441b5836d2b362d64164839b0a9a0a8484841b984a60dfc0dc93cd06b5096616282590b0652045f38dc711c252d446c425986fa04a40db87f7275223845f3418b837a1b2c137888c8283062c6b7983b0281062e5e5825919e2062c0a081d319420b141be829f06a62154a638857292a09dc6b6827d315a35a43ae95d2853f09646788253179509f613b8d6d0d8e13d20e9c8030ec20e1ca48987f058e0cecb6e81d284ef05040c59553002e51e46b5418b84b233c40a08c4504ee35ac347801704fa35b45e5837f0bea158c4f3858f0cfe17442e685590396062cb8c427d89ea09de622825919e209f43aa87610eba09dc6b6427d9d02050213bcca11ad20ccc3348bca84b3050412c86011ad5096612c87b31ad909660a083852bd505066b282770d1a35bc12c8c4504fa2cf40a089030952256467882771ade35943da87b71ada491c6b5427d84ee35bc6b281c506d633c43da87b71ada35acbae8bcb0b0656d46a4425984b20dc459e4259812235940e282770d1a35bc1b48cf104b254ec65098650ec20e1c19d880305e657fc24384a30b024a8a12cc2771ade1c943968d6d1ace0964aa94277802a35b41b68cf10e0209be00a8373011e50aa12cca2112ca005c6b54099a9260264062424992aa113a106c5db0e9e0e84b0041f791a63b2c3e781a3053507c6104860f288660120ebc2530e9e0824382417d84b21aaa0bdc52f0a6624aa0a6c05b285604ae2dc808480b70004042812b00b616e45198a2f00aa0da41b58a23057a283202dc12b010a00042dc8579146653c42b18017096654dc061805b14ea0bbc05c814d0d36357c6b5934d19f105363cc89cf1212348c68b820728725672095c085000216e42e28a2f0d8e52043d7838d07be05f2000c085000216e4a154001810a16e4af380850b72520404280010b720b62000c57903ae021429885b904264cd4c4d814d06e21da400085310b8a16e42ca89e70cea005c05c95030eaa56cca788563041a52b40b3885b121e07dc39d87dd03e252843948785130a04ac13f817b135a22ac4f582572f9107de3e981f70f3108365e082fd1a120eb469141f78d361a546bd412b8256153c16a414d83ae02142dc879704264cd42988563168207dc39d820d06f2279c00b867501721f6c303878503c2053451b82c506a65f7442b872f102a2d7c9d38d5e841b0e7c1a3837683ef075c5a080850a6216e42b1955f002e0de405c81f70f322424a1c820d05fa342468b80c71a45083651b82c5077d07de397872d1ba1064e389832481f710ec0c980fa83af02140cac5b92eb9052e6778c43193e19cc5e44141967a55a462241338e9a4fda092c7530599026604c82de81df1d34a56812910aa531c9fb40d98d8e04ccc2c408b98320b9c62740858af6011203fc0bb0b1660c43ba909c808b15e412285bb0b2a233c06c942b008a229c117807f0942127c363940507960f0438687170ac219e4a3486c70d96229ca159481099e5a3409a81372b7208343df838d072a01f409c802710e6245448b80c90dd608c442588290cbe0ce4156892d05b609840a5407f919e61ec09a80dc80ab0e140f54045848a16eca1580d9119e15e4a4085632e7e15442a7807f0426011424f985b28d20fa41e591a3093e128404280550716058a042d1a3128a076c045831c80ab06a424f86cb0b2a255418c892b04420504064805509aa1dc412483b280ab27644a287bf0716245448b927b11665a949468a3923a90116a15987b063261ec03f88cf29024cfc38381a907d603bc253805508260ecc07e87710f9212cc4738045087a36dc7118c151bfe351467581f729920eb2022c3b303521a3c1c6827d06e209dc09284df0c061e6404287791216011443e829f0a16162c263819481df03bc0f284c30f9101fe1b4836b0712511c03f84a717aa564c506407f91ce01fc50640d9848a16ec2bc89e72abe19d4340867f070a075c06c856107162dda06cd73f06c603620ebc1d704dd0366aaf83852aa60e2c1bb93c701b21e3a022c813008a131c43f420dadba57bc10644f58f6635aa26fcccb1bee34945fb843718d513763a781c684275f64117412d896a127c3b395e50a220f940968212880308c4a5f833686532524a3e431d85b6468c93d81a90632122417a831d065216141d980c9080113560d4877524f50c762b084c1075e468c18e848902c5134e080933f28b64f02267c56111120372261c0fd0765002e00593e88983002c36d44bb80161912099c00b026502260058088892f002c47644898016137222ec00b202911560058a8688a7002c53644518016) (q (ReplayFast.packedGroup 6 0x1ae00c893c80d3006449c4067803224da026c019125d012e00c88a280930064493404780322492016c0190059007e00c8082803b0064145401b803618dc0ee401b935e462200cc04b00d2019c00f81cd003a006c00c8047009201b49ec80af0a561554035804d023a0dbc0d7c755007902be1c2804a80db0dac025406b8a9a0072025cc11003600640b8804700d2019c00f81cd009214ac15f849f00da0e343e2804b09562532026c01b0032201c0b880470092201c1ae832c8097127c5458461149d007e2c7801d809a012421f850f093e01a4033806d003a0734255801f009616bc53e404b8b16161c520401f80ce01b424f801d095601a40e6804d009210fc2878355038a29f40358a40803b01a4033801b0032011c02484ff015e007400f84df01b9007e27f806d093e019c253801d003e01ac21f804b008e01241c784a3035e40fc8d7829312c106be21f804d008e06bc557406b887e013400d8019008e01249bf835309c604a485e80bb034606bc91b84a302e20e0c4a9401f803a01b424f806709fe129c0268049087e143c0238a21147a2a2c23f850521850076036849f00ce13fc253804d009210fc287806b182260ec00e8a8b152e1ecc548955f0eaa17541c9939c803b60ec2c58a5b090e007c00e80190036127c56987b32bce2952243c4ff0b16286cc1d8a5b003e007400c801b093e2b4c34889ed090e28ec9a6884328562e82282c0bb12d513fe0fa87172c26006c00c851502e110fe24f8c110f8a005c563849f002e2a2c4be843f149d13d60d7917e86ab0134024929d232a4aac1aa94d089bf046c00d801902e2011c024887503d205fc1ae961884f309e421644c38336418224fd86509ea012426f806900ce073401e94e71822006c00c8047248e0e340b8834b093e059c26184ff038a410c8b5838b051e533c22344ff953e25bc4e244c38096011c02484c322da065c822449f803600640b8806900ce07344ff849f038a130a27ac58f09bf511c267804700360064024817101b9133e1c794688987012c023804909850b7e36382de89972ddc2af44c3a306416c0d191f689470134024934f23a2138c9ae44a18f26093cc5043c5827e0f1221fc0bb009a011c21f449f85fa26c4104895689171534216448786fe2582230c3dd158d0afe026804700920afa198c44906610d96831819f033640d2192c737303508962c7855d0ab619fc38b95d2818b02ec3618299044a0a6a028c0c5190e0144c1d81bc80a303146438c650b2a023cb818c4f064a31ec0288c3d0f2a520463f8b9904a61b0470c8c58864b03146439299064a15f46274325818a321ca1f8051187a031464392990af606f4047967b285630a2062c0c500a230f42c7942b29022e646148c7f04a60dfc36082c50412316405d83ad053631ac40d88fd114d03160de8923037a1b1cc328c29173260d46358051187a0df40948753058a094c62c86c301760eb424087fb18fe080c1ea832480a32e64028808f037a0e14a15836b2902511cafc8c29161a31fc2598c5918d60e041ee88dc80a32e641c28c59017620ac635858b0b1e0144a158055096630a48d18129141101462c7948118fe2e643e689a90d8e616ca348c6b06ca0b7c2138c59018a2c8c028412b8b7a04aa22ed2932166065c8ec445b9316275c245444f8286494221ed2212376068c84b443b88ba107a18bc3170a0a53c220dc593002d102646587c72aaa100e2ba8002824f216c487812700050fa6a2383e786d2023a1f0c10129490f161138303144d0f06b6980b104450efe273861a87670f8405885408743184c1da438988122a4c30b83e6846b104c4b3409f846a027a1adc12906350d4e201903e86370b0476542b183960724041427986ba10aa11fc69b0fa61e6201bc5790d4a126413c9419047e175c072803703920c6a13cc23f006e192c24c86a5084250642bc866d0abe287c17f423f806e192c2bc86b0806f00dc3fa9591093226742bc84610d4a116c036801f047e5d241e7423f80d201ac0368278806f564424c899d0af21184352845b0bae14ec29c823f00d6007cb478279006d08feac884990af2175c29d85390562267423086a508b6039c49b823f2e920f3c0129628864b1d74311431d946229fc6ca83ad1bb50c660948132862f0c5c93e42f385b2163c16442d98a62005a16ac7b717890b363da8bba859302142e8429f97861ecc5e0429792e2538213ec1bd04ef0904001426baa2a0fd2107c0850b9d000e0018d1106da01960328b5900062442032c0031a2201941078dc9248e09660479446841f37340328c5d000634441c2826117ce19ac53289712c3e19fc6c680bb041e206c3e388111a7e55543498d590ac60b240c28183025e5e7c52b9012841f2f9c0018d111b1a02ec150820f049e52e414b8381040623cc65c420f97ce000c68886c10d7a371c1078dc883a30e04265406580060da4688400383a201946e4800318ba25c4bac41d180ca37240018c5d159a554a0c5c0172aa50196032818b00063174335986506e232e45ac82c504a20df40b394292a76215c42a8563102a531cc258db9289a09640c1826b17ce0a3c6c6858b0835062e53287250e5a06f44b28dc482171d64058878a80cb3734001837318b9000e0018dc90d8e60d40018dc930ca32e46dc837d00ca371c0018dc930ca) (ReplayFast.packedGroup 6 0xbc0bc80d5228a44cc1cd83fd22522754118819182525c520b9d0d902f23e3a036d46f00da05e41cc819102e643620c8c39928de068c80d817382ae0be4a0093c680db2b8c7c7401382ce004c072827d2b965334a37806d02a202a45448ab9087a04e41a9839b02c21e3c5bb82cb12f6157c1188d1d13f632441dd8415025229ec3ef83a1206658fc8e44013ab960b34295823901526094af78135026e056403e8077004e008405693dd084211641fd819105ca1a04a0b8367002630d40b985ec859b13cc50e852a83571fa4074c0e90356069c81940e9a09606c48b940a984fa229caeb8593096a1d7ca4080e9042602a4a1584d28153145c05483e4853f09f400a8c0281d3164caf34069875a04a42c583dd01d1019e033808500d108662e48084838f34346a186c700a6071c67e80371a6260d41c88d27049a346c361975d0b061d54a7783790a3612c410c86250c82556c17e421981761b1c31e873d053a11ec14c87bd103a086417e41c7838e575c6a141c79a86077469c86c713ce349c6868d311cfa346a095c56d307609f2029c013053e0c52009c01302562eec0e3812b1776014c5dc858700262e243a5826f173a04a41ed8bb6853f004c09582cc838f1ed45e2412b8256004c3b481c7053e0c520e3c1c702560dcc5e28053293a163c267814c838f2ed40e382fd059f163ca4041c780a62ee40958013059e2e74094833717661d2c20c858b07ba1afc1a4847b038e11c43b88887287213c21a4c6c70dde0e340a543378256004c3b498bb178a027414f412b8b1e04ac5e28337176607d438b80130ed23a0414f4337971250ac5ce82c100260ccc0298bb902562f14094874b0f662f04a348379061a20f43e38d3e82572e242bd97952e060dd45db96772f162ecc3938ae480a7014c5e2812b30762eea18ac373178904ae0298bc500261da42ca812b05b31d7ca0282d586e6023a095c7b91781014e0098769053e004c3da985b1775004e5e1800182562f040ee8bbd00020b543d3858f17762ed40298387071a2edc5ce8bb91cfa03d45d988a5002618f4a4a89f2825700042c7812a85ab00042c7834917750006aaf975d17820004095c2d517750006029975d1782005c3aa95d33076520433f8bc500022ddc095971880032ee45da82fd07ba162c0fa85591766000423f82130b920fac9bc4053abae2f042c9983d066e2eec16c80531b02229ca4083150f1e084ca444337abae0cda1a4d4e7066f2f0416ac01505a9020e0b78082860312c42ed874f0c750a4e38690c08473235ca3f8a80846f08cc209978884471d9c2184219a8721bb2077c0ef0432358c00a8d6104720864c1d8d6284332f2411181411a8e03bc3c9868f04320de41c2838719de327c12987b7000657546ae843704121d4462187cb046e059445f421990560862111c0ef0446358c10c82231ac603bc26c80171792351c3d98d612aa6310c1498cef070a0384a418c9f03f63572149c0ef09b2005c1118d630f663584aa98c431a8e162c5e4837f11ea215c40f88eb05c60f742c794811ab9088e00a8d6101de60ec11c40ef808600546b08d5f06e6310c0778d5d06da61946778c9f0666187a021c0ef1aba2f246af804330ca616c64f8d5704460e1467782c5075a351a111cd5f0297163ca3440439ac6357c021800303ba356c34a872d0d8e587c6778bc904a6539c1bc9865193e0b146ea40ef9abe088c07786c5306903be3ae8d571886052c6b09865193e53bcb03837901de33ba111cd5f04460dcc6b14223829635843ae8e810525052e3ab8e8129ce0de4bae84ad1ac62b64b7688511ab61a5432086c5248e33bc1808c4330ca08cc1c6814b16761bc4acf8563117a1014252972704450c0656c87570c82024467b878909f65c4c111834909cd0b3e06781d285271ed400142398f72000a10cc7b700050196120806481cf12d42c694070ac21714175409f920a292c31a8337013e2132070c0e101ce072c1e083430706039cc32875b059e1e3c5bb85910725039e479886d01c205441c182cf01ce020411e87bb016239e429f83670b8e1a1cb9440e7b0ca21b4070815111e60d0c3ad8383059e039c1b38edd0d02086403a83bf0f75039e3ad96331cf2019c47f878f0f16164430c8d9281c321b447983430eb60e0c1cf823906ba0a4c3dd80b101c20aec2738ad902050386149838306861eec058835d10da0da4479839f04720dac070830100ce039c23085b92b2a0042230c8cd2b2a201a180c38306860a4c3dd80b111e60e7c11c836b04460af2149c35d10da0a4c058830102610a4e1a18383073e23cc1b5835d052608e415e875b059e0d0c5bb859107060e7c1ae82930727520c930429385760a4a1aec8f306860e0c1cf836b00ee6194c33403b8aea045401d412b86ba0e4c0004019803204aa107c019041d0b2600c82c88563006415842f380320bca02dc01900b505f600c817c82f700640bd42138032084a096c0190259000600c800084930064124408580320212194c0190651053600c814c808b0064022422f803208ba133c01904cd01d600c8074887f0064326412f803204ba1e3c0190ded0d7600c83c686ab00643fa435380325c0215fc01912d10a4e00c862083e700640f9428b80321bca0eec01912c9047600c895e815f00644aa408380322542036c0192d71))) (q (ReplayFast.packedGroup 6 0xd434b85d9018e5d84396856b0f32242c481887d11d612a421c804b017e2f92025c03730ca52b45d54035806e6194bb08755280a163ca7383790d8e07744388015009600d434d84c50d4e3d247f58625018a15ac22080c717e627e460240c788321e5412995290d8618ca062cccf1bc62fec0ac8e00806b00dc3ca98652ec21d54a02858f29ce0de40ee82510d3e02246678de317f6628409480351b763802044c0370312539a025ccdf1c0e61a46044037b0ca491cbb08755280a163c2c194e706f2077400a86cb00a6071c01b804b0d36324c6948d1f1a0a15ac0949529110e221437a95708097012c01bd24700a66194bb08755280a163c00e94e706f221c46448cf319da05040448641006e0bf446888d304120f7444587cf1c39022664481410ea604a40298ced01761b0c67985830d8e1bc47a4847b164a093c3de8c830ff5012e92380150d96071cbb08755280a163c01c86250c8252bc17e800319fe27e46874039aec21d54a02858f003a539c43886f130a20e2c3c740378c4a1904410401d8eaa501404488710d8e1a94377849d0c7a195400e842101ee0324c328feb312e491cbb083b513ba07741c881130cae0f1c09c847b0c4a00dc2c194e706f20054365876900725c34a78877f138e0f344ae834b088e2a34025826106ee0b6c26b8339004a213408d95f528ea18441f7844f0286098c7dd404b88424ab4156882710961bec19c844f05b60fbc1bb86110896012a01cc755027200543b4954906ee0984062805305fa00e46458d0106b630ba01cc0bb018e071401c905b20ba082420040c79a3a000c1548c90818b093409c8e0510ae215442c881f11d620cca1c87f30ffa059c086800302e6048c0628bfd174e031c5f84123955606344cd410d838a06dc0918163021a12240c385a5240905ce0018d97195e09cc6d240c58d8656d405d8477038a03141ec83d71bc905661c081d682af1c4c0bc413db0b60b62041c049010504862e282188237079c56f40f787f60f4a079c0f705de1edc0798ba681ff308461387b7185503e62e08cd681ef326c1bf8bb081cb0df41c0805281af1c5c02e40d593260642068c70d03250106328878e806b1d4c1884009ab96048406f800902425a348be8fab240e00d416d82f505e2483c91280d510460bec4679239045a034409e8041005e5abc1fe923d015608b4068813d008200bcb5783f107fe48d49218501071103560048121006a0bc491282f5241e0b6c7d5968d242a035c91e80ab22fa0c0c90380d1027a233c91c80d507e20fdc91a92330a024e5a06bd17d242a0c0c7d5920701a204f408d83fd01ab1ad4136921a806b048455b812115820302004c1570716073406a803d006a002409080d700ee4b7c265803c81af50043c540d581fe0484b4682f6806b03fc090871702ae1c3407287a505ed00260e6812102b602ac004841101ad002609080ff0156056c0e6800902ea1404203400981fe04841e1815701561c340728159039a290c00484e90f4a260a004c9a1076606141fb8465006a04fc07b80410156063c7e0846d01aa05041e2800909fa03e44c181730919073607f8121039a19e446785d70786157a0bad29b02ea3fea0e6c0ff119e175c09083c30abe19fc04c40df81be5c143f74173845a08c40b984ed14a506469778993239e0c0c99540f981f249720c2d29102ea3fda0abc0ff02ae04820b9d25502ea3f320accf9502ea464a0abd68d0819054e2ad8717060d03fe09080df25be03fa090d5a7100d046e4679238817b008405e400587f20012089c1d504e20c2a072c44309e5035e29f87590a8d034e06980d70336067c7c795cb2065035e35695cb1fe5034e94491891f6e06c4ae59060815b42240d8930880db4cb40d89096802709f40368013015a055ca0095530eaa114a056d46f05f1004e00980ad22e601b4a3794cd04fa1da487580d32b962ae41a99221123a02a406b92290c1a138c4588cc5109e0c0c37d92132382483206bc0e5015251bca66835315722a243c78b77074210542af40d3802602b48b990eb027600c4020806d28de09f43b48fa3030a48bc1cc839b2442485c11880d301ae037cb9e922d0f1e044c914811b24260c0ca0a83fd07f248ac913844b09a1046eb7d861712d9044e09d80310082046a06bc0131f4601b4875839b242e034c1cc9221046202b48b9813b0062010413e87690152044c06b815f123a1e3c77d922902370fcca8e40d7802602b48b9806d21d60e6c1cc9221022602a48259217046204ec018946f04fa5d0406b87df2c7e48a477d853f0f1d044e4ca921306062e9a056c17300db004c13e876923fa070c0e0806d2d1a43ac25f82390062572c8258011007e02a40a981592bde04d409b889308ae01f40138021244e02b426383f9282e485c12b94b280db47f40e081c30ed214ac8b995cb1f4612fc01794fd096e044c03683ed119e0be40cc83fd1139044e118822d044e272c90684ed242501b60209415140a04a416d97152b662272009c06d002612fc2798a71002601b425f827d00ee13cc03c81670656046c0908757004e0d1c1b4821b096e044c64841798e320bb4228406d802609f40368173815256a2036c76900da037ca7c81cd268e5cf409c88cf01ae05cc02081791ef23f8c7f7803107fa0e6c7ed823101b606441d441798082) (q (ReplayFast.packedGroup 6 0xccc17e866300a5022e012808a817f005407b408b811660ec03c801504fa09bc05f408b821a1a8c03186c70dd61894c32837300f20054077837505ce022c70a8b12821b0dcc00a977701ef023cb8140bf81de0b9c3dc8ca880f302fc012c36d002a0dcc3579703049615f41ba87110e7e4ebc04780792e46009205fc36d01ee043400a80bf19f503de1ba810f002a0dcc02881bd021a0db468c8cfb01ee04540e295af0fe221f49da8d0a821f0054086836d1669043600a810d021e158c2bd81bd06e60dd40288b610586045432d8294821f00541ba802f168504360868015005e0dcc028857b02ce256459081bc821b094400a80ef021a35f4087837300a1043e08a8264821b00541b9929900a2158c2bd82c3022a0a540de40f79a32159467d40d78f5a035ca4540e381fa337c0718cc701ee336c00a813c81c7038c66f80fd81fa03dc66d801d0f6a3372071c01519ba03dc66d837301fa161c36385210b2a13640e2808f0f5e0e3c07140fd999e03f4c1d8cde81fb03dc66d80fd003a337207ec72501ee336c36395d30e2e630c652869b0b1e1ebc1bc838517521d0c64940f9802e0b2207bc0f719be085c3d987b719ba333c5d495eb070a32ec4218c9281ef005466e87b93076333a074c5310591038e29e92aa81b3163c04740c78ef602aa00fc243003d03161489085051a424a05fc57b005d02f6365893a816b11ac23390a2815f03a40d981b5035a40a2053d88f0105028ebe38901201e066c0f4406390e20e6c053838d014a00f40bd826d0146056cb6e806281470e6c05280a7015e09b41c680a3069e201a057c2bb056a12e4bd793d908461a9416f40a785720e6c43880a5007a028c2eb80af056a1b9424c974f0dbe02d40538117029e233c1c68369083e14aa05ac39b100e0e5c0b181010aae10ea053c39b10e2029401e80a30bae2334467967714c102961c6946880cb01940de40a3871a21c4a3480190079027e01e85a0813721c41cf40258afe1c441b686af25324ebc24d972500f200941e7406d80da46ea04acf5d1f1e065c7db4089a66a0f2c20585cc80f701ac1b7400d8eaa0032021c6232ef61872012c6af00f612549ec802500860d8203cd7d908425f5a021c37325320a9c021404b84da0372017c375005d010e2eb827d011e165a017c36d005e07140df842906e64a6400a827d2e4a0f4402585d70ba217ccba78079119a59dc08f80bd008501e6b9281c3038206fc47c89d92e8e155c114819d032e543c1c6838b13c2292c11880792b2a468c080850930f60bec0b8809b098224143b9809e80f3263c509404b837e10a4ad9804b11f2022403c96bd012a16fc9bd87d70452065c509842f08d102562e98987111202544244079837e3ce42c692df00f2544a044c1bf146616342e9951301c601e60cf822880975e2c05a95e11465010e0df842b02ee07f2017c02f002a04aa017c02f30760e3c1b98015011e010c38687ac80871e8433a87ae805f0db402180a106e600bc0048807119a10aa017c373002a4a6402180a7098a028421497d906c607fc92a83d108664a443c883b9077a0edc294926d0456029c05180a5005e231cb3b893503c6442c0878110808710a403c80431f825e2c0b3920680870dcc00a95ab00864004c1d808f0dfa09f2021d5ab06e64a640768043299a4d1ca7c82011fd23e0c05f8fcc80870724ad585cb200a165494c879707363f7c044900b0ee203f436987c1008624541cc825f009622b47f48f83098e14b2044c373253257441338fcd04be3fa405f8f8280f310a41b9929900f2022406395ab07363f7c00a86d30dae402c80082671fd25f94ba085cb0b8640141b690090eea1d2412f80510e4e346205fc0c52e82172c05f40c79f825d3c9e286d7254501e694c84292afe1a8c03c87a11f821c341c794ee818b05740af8fe9017f40143ba82e100a101e6ba797af016a6164378807b00f229ca044c36d06e64a645998c3b126234d2025d2912b563fda021d5cf305a1bc201cc843000500de9789309051e42aa01ac8af2b4e41f200ed4e7071e0072015c2c504a61b0410491a703ee62a200ed8650eaa50140ee80150d9600742c79761006e00d40a0802b17ae2e7c5e78bcd0e5a176443c8042805700e405d8037003a6194bb08035028200ac3aa94050b1e160ca73837903ba00540258cab194a329c651874f07ba0224075890928724ee40774089b0ca00d43aa94050b1e0074651801514d5012ea8281590252216442d8d851ae235e43fe890f01d616b40dd4039803a6194bb08035028200ac01b8bc7193a05646a74035805600dcc3297610eaa50142c780350072365c5ee8d9f02b232ba01cc035005600dcc3297610eaa50142c7801d0b06539c1bc81dd10e2005404480390d4e12441b880d908f61b3cba58345026a012c1298e0510b2216c45c890f0ada07142db85190b0208fc39c8d9c80972f6c5f18ba1025215ac0b38537038a15348b5403995d22d2458a8159169d00d601a802b006e6194bb08755280a163c00e81dd002a012c01c8625000652bc6f580f918060564706402bb0ca5d843aa94050b1e007436388710c82603c8cc86f1080a0f8c252802b1031012e01b80350d2e1764063847d08325d843aa94050b061b1c438801500962fe460784dd0d7e02fc312888b1e922a9c57c404b806e) (ReplayFast.packedGroup 6 0x58dc11a896728de2312091c77f0681047e1c3811b8eb602441d2826b27c1024e312800c8073007405c80150072024c66b4039803a02e434780930071045e00e80b90d1e024c20483852906136400b8caf19a203deb008d8b0c4a00340714039974e00e4648409385e60e3caf54079822a000a028c0290965012ea78875b07e90116313820c808706540424029805225c4021804b008a044c65940458096014402284d9005225c402182fb025204441cd95a917c20e040328d0b070a0dac8d982a116a501961c086b90125014601489710086163ca408dae8097011426c802912e2010c2c5804b00a20bec094858f02225204ad480f7181901462c7942b2902338a025c0450b16136400b802912e2010c30483dd0096163ca1582c9175e0e6cad380bb212642f436983b521a1012e02283dd0c12162c26c802912e20bec094858f02220e6cad491b723c21b4c1da91f2808b00a44b88043008a2fdc067804a808b010c0228d9b008600a44b880450096033c6cd4045805225c40228051070e012c014868f008634944218dc080a300a44b8868f0f26010ca41882b1a4a37dc129837f0b1e50ac3d68ccb0e8e08243e5947a808b00a44b880430f62005c05d811319960da402887b1070a520c6fb807905f608241c080652b4e082ca0680450471019683e984708f2535c839901b05c2425a014c04300f200a46a2838500ca37fc3d883e72bf1019602180791b6e1364021807901b2162c0328cea81b350ac0e980d880cb010c03c8c150702010c03c80291a8a0e14a4184d904aa388c60a80650ed500a60218079182a010c03c81231bfe045c711811f0052074c08d8ceb01270b140494123808601e408b8e23005202443658593306a229c25a83a5074619d40b28ceb235612bcc5493b31455045e08f804300f252043649491182a33ac08b85931bfd045e162825302521d4ca4183790d921d74a4081171b6e0f5405d86230406120208fc04300f21af460a4029808601e402880291bc1045e2c78db7037a02ec3fd409391b200ac1048117108100a6021807902360b0c3ca873700521bfc2588dff0b26229c60a942b290205946db825319d6388c98f802b04121b343e54029808601e408d8795005237fc60a8593114e50aca40816519d6388cc27931e8053010c03c811b0f2a136400b809319d604a426c8795182a049471194810eba1b242c78029037a149474e8878812713640218079285652442c186c9182a36dc71182552fc2221c049411b86fe305208bc6d327c501fe1d2808680135034004406591a2222c049404380ca010c03ec0cf010d010e032858f00fd00a609a813700fa00a40139417008504361ee80bb214501fe00b8065002a1ecca15810d00fe3332086d42b290204341a880150f660b9c162831c8223012c2c780f8821f1c5cc61410d80ca1ecc00a810d021e20ac0888ccd0227163ca15411180ca1ecc00a810d021e20ac00b858f00ff50ac1648cb51762569c1cc807e821f0e1c1c28c9a821b019400a87b3021a014c3d8838517f2520c5f18c0f0c5a0aa45f7410d80ca0b3c1c08065002a1ecc08682fd0f6237e40948db106d232040998841103e52e41b58b82821b0e0403280150f6618b40f8810d166e09a41b88c3e821b0e040f880150f661ec41b4836b16aa2db40fd8b0e80cb00543dc806481ef02ec504409381761af423b82e30da22074a209600810f044c2c688a701ee1c1a025d3cb009604346c086cb0b1a577425a810f02260c1454185110a1e044409097a30126585c1cd80868227043c2e3984a82231634bba84b5060a143c27b85cc821f1634164852f021a12d43af94810a2e0f9428a8212809704346c0858d2bba12d4a038561024219e408780850a5e0e9c088804b13450446365811104ba012c5224111ab6602ac04887630c5d043e2c684b50ac219e43659407021a36042e383051506143c2578121073620fc16e81a7110504362c688a701ef0f84b5582c881db0b0c39594c2818b163c0f54037818a00da05fc145035613d482b405f80be218204fc1f30ab9022e27c8222805f205c04f402581da6292011d67f03b50056011810d3076005416a8025085200bc00a827d01ee17a405f808b017104360118025005e03dc1b68079002a15ec1b9808f2902043402982fd117630c4418833301ca198a086c373002a0094017857b011e09f42f4842900f20b9c1ba80bf011617c205fd481002a1b1c0318e511c9e104c54e865e81171ee403c402386e60094017983b01ee022c01180e2811760ec011983b01160054047948106da01e46898c5f1b9e0adc5f4408b802a023ca40827d01ee0db403c802301c60b9c17e8053186e1ee40728333058234d4aa080630c4a3942011c015011e0db4109948104fa009421486a90e7e0dd4bda8023004e0d8c059811f114e14f404f838f28de51a4bcb402586da00941b9808b307602fa045c37300f200540458cf5185a4a641ba856301ee2c9441c8c89066603bc3028835106e207c44d8703028204f467c8ced00a60394a5c408b86e60dd403c80ef05ce022c94c856301ee306458982c3022a094414a983b048103de13780192855022e03c82e706ea1e5462484c501c60b0c4ac826f238a033c42a8d79064a0502012c36d01160dccc1d8025185a01e400a826f011e20e4644948101ca)))) (q (q (ReplayFast.packedGroup 6 0x88c4624185a90621c48e39865006e06240c28159030d02961c680a528561eb40d794832abe57e40f980290966086416281b0842f081c0e080b115b9081ead881c1871e00ca0dfc2d1071e02ba0d8c15d0f6a085a0d5c755070e0d0c068839e829b164ca1588a72902134a087c10f2ba5052e1c2803282470214091401f8f1e24a4020801e81830314b0340b5b122030204ed87f058e0cec193968d06e244445164071af322394a0695a71139016e926919b032e41ca01bc037037a016c2c18029096600cca40940506f237dc3a380c50ec2349466594ad10ae207c5fb82530d82082418881b10535016e02881c100b606fc01b81bd029a1b1c04e858f293a143410f81410aee433202dc037037a163c5fb9405018a3494ada8d9a806f2fdc0e080370196349201bc59503820da404781af280a248a019c2352bd60884a41882b0296057405c822d096608e410d80190242016c3d695a900e20bbc53a8033035600dcbec820707d60b9c05a8d9084730574a0680c32b4e05341cf959306d20bc41778238845b0e6c0a58221045a02e411ac58f28c108b6110948310560bec0ae814d0435088e3c7878b0826105a110d5eb005103461a187bb306e0584b0280d1047a096a10dc58f0f5a1ebc38b98b683e35194a46945a82bb088c0ba40c5870a01c60d780c500e21d5401481af03e21d843ae8221044651a410d85c302ba1d8438b871906d20e6c19886f08447088c05c421b835e1d84a3480190ebe468c38c821b00e21d541b583692b263e64b90832c844301c41cc836b0ebe1d848d181af00e21d540a683692b263e64b90871904360cb2038c3690ebe1d848d18755005207c4038822d02520884a3484b3172e2f7c1999332845b1d5401481af0ec208b2038c1af0ebe1d848d18755005201c4116c601017101c61b4871904361d5401481f10ec204a41c09033237602ec110946900e2315a110c58f035f07c43b0875d0eaa00a41c28221035e51a449181f30447057c0b18069029d08863b0875504420fa40f942218ebe1d54014875d0442088c1b48c7284470b0410b42218eaa0fa210fcbf70176366a0f8c1f10ec21d743aa875f0e320e141b58b4916322dac5b38aed01760e04104821b20fa535cc4b90970ee642b210dd493281a0d9a0f8c21b0ec21d743aa875f043e33140de8de517e20e040f883e91bcd087e3af821f021e050210fc69f04361d843ae875f043e06346628de517e21e4c12798a11b2d087e30087610eba1d543af821f1996075c3d98cc8843f00a434f817517ea36642508df48437086c3aa89230eaa0da42ca8258843716543aa875f06d2086c12c817484371d54014406984121b0403441118b1e50ac0884219852e055a10bcda11c122ffc1d68de6842b06c426142058d8e52a2101c36508b9035e4f585990925005600a80d681e7005407940ff802a03fa100c0150429071e00a81c683ff005414141fd802a278a0fdc0150a4907de00a87e483e70054266405d802a017208ec015023907a600a891283cf005478e41e3802a33920ebc0151999075600a8b9a83a700545fc41cd802a36720e1c01518b5070600a8dfe837700546a241b9802a38420dbc01517dd069e00a8cd6833b005463b4193802a38320c8c0151761063e00a8cb4831b00546f54189802a388a0c3c01519d5061600a8c14830700546d2417b802a36c20bcc01517c505de00a8df882eb00546fe4173802a33a20b2c0151c35058e00a8db482bf00546094157802a350a0a7c0151c41051600a837682870054636413f802a320209ec0150b0104ce00a8daa81b7005466140ad802a377a036c0151bb5013600a8744805b013476e812f06ce109421382d7005900ce9e98973043a087cc4b93d129ae01b40d5836306a204cc01991cb23a646cc36a86f1040d00ce11080b50362066c09f80ad20c242b485190a520e6036ca6686d5006616544ed4133844202d435691d126ae4b0c9a7930908ea533409f80330b2a0a92096c7611d0104aeae580c3281a524c403807702ae0d9a092ca670302060c7c04123841e5dd409640fd8a36247a025c155009502d6a8580b5214a11bc9a540cb824a00ac36380cb0f6a15bc091806328f6215c42d9495121e03ac07e86a127861bac6718625306a332cb008cb2824715bca82885b121e03ac092802b0f6a62f4bb081231b52366c9e181591b5d049600e802a8247541442b881f06f6094c14e838d06b2520c14c8dae8057248c2ca8125069a048c015812b27162d44a40412b824a032c19787b701720dfc334812b026500ae491812506fe1edc06580b90eaa048c3c38625005604cc095838b290504ae6eb8567301a164c6fa4123924604941a38711024504960928593024a160c3db80cb01720dfcc5e8d990252059ca3d81c5040904961bf87b7019602e40928625005652040954133a9021edc06580b9025762f46d6412592461d547078789105e048e39d81250b061edc06580b904a6523c42a885b2872243c091812b01d637442c980f51bdd04ae3db87970ac6159c2d6862b1b2234dc0dc41258f6e032c05c8923222e19fc1ab8253291e216c48780eb317a369a091cc6318f2159c07540cb8b2a6194491875b06860dfc1c3948301961eeca7280b12e260a4c0aa810281970d0c1c3948328561d6c2ca80cb024660dc39d80d124c2) (q (ReplayFast.packedGroup 6 0x5204684806905f901b60a5803a80d700ec04380cf007700b4036803b19a609cc0548de6807701b4016806b04fa2ffc421947b0d2a2154701889710661cec1b8983718e61464161803b05d20ec40f094a080db01ac1b58d2c80d72ffc0168b730d3a210c696805104f901961c3800c80a30e140064045805a248c054402d805a011403e81b8808b01142c48162808b01440ab8045017200b403e81b902be62f40b14051805a164c0af804501720e041c2841d28ce058a022d3b7005b00b40b98387001a036201ac63f19625edc4f293972c5638c2016c2fb005a0e14a41815c805b02e40ab815f04021d540b180bb005a229c2c98087029a12d4a0694810372145c0a7858912e61ffa016c0ad017205d40ae86c908e6279c0b287330371004e2988084801b60f43aa955f0b06539ca41800d0f2a004c01687b700562fd46058bdf17d6146c258872f06020f2416186251c1e2e5a016c00d307a539ca418033006a00b46f38bf11bca005c0c58c67086e01446624035801a60f4a73948300662f746d08d9f002e062c628843700a232ba016c00d0eaa00cca41803517fa094c00987ab307a00b40c5808d0e620b0c00b87952abe160c038837f11ea215c42a881f11d60a64171829d09c2136c27181ab01be3a54a614035b07a00b40c58013002e00343ca8033006a2e44161873100060114106809317f500d6c1e802d002e00341a8983d290600cc0348051007100b600694e7290600cc5ff8e090bb61d3c1bf806919a6047c63984ef0005004ec1e9483006601ac0068351307a1d543d594e7290600cc0ae80a5002e23dc009802d03a607a414f81790252120c01a95ef2b52061406f4035a3925d2c8e5402d805a00d403298bd02f5004e0d3818f032207dc038400db07a1d543d586b72abe160ca7394830066004c006806d0172075c0c781ff03c6064400b80bb07ba11dc443944101ed01b6c1e94e7290600cc07081570036005c0d5400db07a520c019800d005a0a7a006d83d2abe520ca7382fb02ba062c2c1800d03a607543a9812907b606da006c2fb290660f4aaf94e702ba005c47b818b0b060e04006803582ee073410480bb006900361c0812900da070c0bd831b0c4a189c006813280db04a43a98069027e0f6c036402d831a060c03481928027004c3db807b016215bcc1e948329ce557c05c82a3005a00248d1842d040e0e6447b80d48163038403dc0130f6e60f4a7394830066014c17e8d091a4601a405c806b8686006c0d58207073d004ec1e94e7290600cc009805305fa34746968d03002e01a46488051803606aa009c0332abe60f43aa94e7290601ec07080b100a22ff46f28d9f070204a405d8013281a468c81940518066539cc1e955f0eaa01ec07080b100d6005ca4188f70f5619d40608bf117ba04a41ee80d10a9a468c02891c9239e241cbb740d1b07a1d543d5868129ce00cc1b38013304a0142060c3810412004c1c0940d2346074483e80bb1b2d02c6662811701fd01ae019983d29ce520c6f38bff1c12368403480e101710146aaf80b1014a0144103841b01720a8c1c0812b17fe15bc13c4051aabe029403583692efe19fca4180b111ee034406086d70eaa520c00d80d700a20e7a06bc755069a0e641a2876d2b9650341ca40d1814a02e41518381025e2ffc2b7940d01ae0e644c940c1aabe1d54052836929060392058c0c12abe520c3aa80a506d20344058815d002e0396052806b0036037c072839900a351bca66805112c61e3a072c36b003601ac1cf834d068a039422d876d0a561b4c1af97a70a9a112448240dfabde1f52058c0c12efe034405286812906557c00d80a901620e7c0f880df01cb233ca068198816302c41cc946f299a0a2408540df8162035e275852b0b4a122a068c1ff0702057c14f848302f103061a1801b073e085c3dd80510c620544c1b873b0eb6557ca4180d124c23ca2052c0e501e500561c78014812f04140fe405d80ba572c09e8429097a079c04b80fb2dba5e9424984bf0f1a06b40d090e3014a035c2c48587089624348ff8adb1155029638b871104d609f204bc13d00ba233cae58421045e12f438b871f0e2202944f584930182117c04b810300360e2c06f8286820705141c582e501bf1674af4878904f9025e04b817d028a0e2c26b40a5814a076a060c675061e0172052c09100ba1c5c19f80770185026e06f81da80a31c4c1cf81610216081a027c48b0a55006e052801b0ed200f200dc063013601441c69483072e0e6cbbf818501622b34060804f27a202e400d85b5177e0c22060c75529060554b8981028137026c1c69483072e0e6c0de977f04da03040588acd13ea379c5ff8e091b4201a41ee80bb0172428c070837f1a5903063aa9483278e088c3c7873b0006091c930865d2c6e0af4207827b015220242ba8103027a10b204dc38d29060e5c1cd80c1037a026cbbf875503720a7c1368acd03064f1caa482230f1e02ec39d824724c21974b1b82bd081e0d1413d8809027a08a2060c10d030e21c406081ba830f04341c69483072e0e6c028977f030a02c4566815d01c2071a0c2c755030d04361c69483072e0e6c0c280512efe1d54136810d02be2b340c3d3c704461e3c338873b048e498432e82bd081e09ec404813c821b1d54a41837f030e02c456689f502ea053c0868162830f) (ReplayFast.packedGroup 6 0xb4a00cc01904ee00140a28063073e5034005927b0032001c011962101460324130800f04620ab4413884b038a1ed40168335022a0e1c06d402d866620340468142803300140a280070016018ca0680c904c2003c93d8231055a20b446a840100320714406809f011a00da011c00700c600140a2940d01920984007800b24f608c4156882d11aa01b41b182c90352135420082fb003207142cd9195060603dc92f401980061f02005c005028a155c2aa854d001e001c031940d019201b413097d90032002c20f8281014a03940828489020e271c4c28a4b045208c401f92ad004601142df82ff0079008e1f9863530960f8a00cc0630031003e0028063281a1f240318007000a1534b3b89e0800f051400297d900ae2b3c0f695cb04ea09fca7f82850212001c1c58985001e21ec45b8023133e09843e48039131a1b5c016403980be5cfcc5b402d81be123c07f8559255a4a5cb6493f4801f001c0a28285000a53fcae581ed159e003c0cf8197005a1f24051818123e25cfc8f386d7022500b60038005028a0a1413a8022801f001456781ed000e051414282752b96003c0c080230145003e0e28007071600140a2828529fe09d4ae581ed159e5f6400780238f4e002a007c9850f92028c93d8059006208c4b9f800f033640e436b80ff2f9240da007c26103b2430c36b80ff001e0fc485e4007800a572c0f68acf0142001c514804f01a6004c1d54007800a572c0f694ff073e1db402b8109028a09fc50f8acf04c222dc4dd802d019a008c4cf800700b64624115813b255a1b4c0148449251500b68308023802618e400bc033001a00f2009c043034206d481540058046004c0118005028a09d413d8285005a163401987a70976035c00b8244805b00140a2828504f6008c01e802d119a00e40068323022500e6002814504ea0a1401c803c805b00f40028145050a09d40168039801a1e9c25d402d800a051413d80d5007a0514002827b0046289444f854b2b9611544a680b700331e9c1cf4005804600e440380050046004a002c58300320014016403984162334011852b071a03742c787a5007a00741a280bd129900160118039028a014c4ae823b2a6245440d1801b072a14ac1c5887304622664403803d0ed2032400e87a7159a045cb8482810f1a10a422591f50c2207e4170800480a7008c403813d0046201c222984d004600f400d801d072a1b4c4fb80b7073e02f41c381348073008c01c809b092500e601180390416201a01cc0190046082c467802d803600f4522801c8047008c1c780ea80470704047838f0019004e011801303fa079c01680dd00220e1c478402dab96017440340138046004cae58807010a04840a2802d00c60abc1598067005100b64038a45005a039c01aca330185004e112802301ba00441c682c911921714b098013096a140c04380e70ac20c7c0d28a450cfe2a24bab80c4800702a4032827d001a340c68e8c35070e007401c80530d1e01a417e86c9006a34a42ec80030aea12c437c406584fa00740b380a900ca00a400683790172319c628838718420aac5c840b9824e50ba032c40301524dd405c858b18a2160c075837902ce0194a1740eb801a00a403d40658e62160ca40879310ae215442d9495298e243c3cc86650cce1a3c037809f00e201ec0de87470ec20de4076831909ca0e3466880652fe102e66338731023e216c48780eb0f32378c34780b904f9047ea3d8bf0823b164c04640e381d200a2032c6250c52019403580e28027004caf041178d96218a000c1230001018e031800082270814000410d825a0002016c02d0001042e0ca8000803b00740004105846e0002073c0e700010026365800882070924000407380e6000207fcaa1000103de0a3800081eb267400040f3887e0002072c2330001037e175800081b30f7c00040d7af0e000206ac49100010346a3c8000819f567c00040c58d960792060c2bf000102ee14580008173077400040b1823a0002056d85b00010296bc48000813f5d7400040938d962002046d5d9000101eea34800080e35014000406f8d8e0002036c6a7000101ae350800080cb1bac000405180a200a2022c12514b9010e0d982148077027c2ad402d86aa010a015c0c50a29003e0a484848013134c8d14001801e12cc01d800905f600046df802b005a345c2c794811bae056453a402d829600ae007802d0002248c001400f80a2000468b80090076000401680650056003c022406580022faa007c0031b22279c034800e808b00046df403b80120bec043806b0089003e3648dd6801302e4089803b0006000601680090ace0194259800d070e0e1405c806b001e00046918d0901ea01a445082fd0f8e11cc0758d3480d700341c28755029a12d42c987072902145c10989b8801f00b4004800d06f2003c0158bf4801f0b142b3872f0a3603d43a9887902522284454866f0bb617742ef93a9112a211445f8c39289a0c340b4816b0056089c007406580121ed4016403b805a01943cd40098076052c035806d0076163ca408df5005a15d401983790e5e348c68381671a562da440d8bf504a6210c345869b0d2a05046f7857908425f54c618009120e0d8c08487111b325c7c0b8805701760a64841846321760a74305806f0bf6433a036c03b00660e1c01d806d005a02e413980530b1e))) (q (ReplayFast.packedGroup 5 0x2ec02680f300c603c2007c00d00fe000c043839d009a01ac000852f0a66001c33f8049001e077c0f785f9018203d2007c2110205003607c800b801600cc1c7800b0b1e018ca4080d1021a02b4037810f05920364a788a2f1466150c039815b0b8a233c05182252eea022402c95ed0406132407784352f8a21d40cd819f1ea5002e005801d0079002e037830f03fa01ec08e809f04fa0034037800b001e02c404f838f0b5e5d1c0d481fb0fc61ed406580fd006d003e04f827d001a01c403187170b2e156421080df004a033a005c11d0016468a006c06f306a007429e400b8ec201c2003c00b000e0054b0980092b56003c090800c801f07ac00a800300fe024400381cb02a626242ad803b037e1c5c04e88f0801b001c00a81eb000601fc1cd800f001a56a4aff811b004e008401480df008d003ead3800680170e3c003c0150592003c00880dd0016000c00a8383000d002e0aa809100160c5c19083f4801f003cb46801701f600541c682c9003226b4063833d0da6034200cc15b005203642a14017802a0b24007875f0155003e00c800f002a01fc001400fab9600540078121100d003e00c8015002e083c281800f0706021a00bc019002a005c0434019803200ac00140199402024400a8085003205540258a330169006600a80fb2b960214090838d148a042c01a4017a8fa0e0c33d868101f6125c0064015802a015400c4015802e00542b084bd096a1c5cb4697a511e20ca400180092a9200bc13e4019802e005406e805d0ab9005e00a867f0cf2005c04c80dc802f025cb4684210032006c00183a5026257fc03b8a89002d006e194801983ce04da00bc13d100d004e07095790005003e373844c801b02bc05f400986e20022005c09101160c5a004c36b0005001e04394f0800b170c20981f52e75000e001838f0066003401e80ea80070014005800f0026005c00c80230006002c01480190716005c009801b000e05140028363159a445c9e385970f1e04f434080308007000c0ce8029001200b2018c0610fd50026a408387001100b603c80a280475034002401981d6005e00b801300162b3400380050a9a003c00580130036278436b87d70da62414209838b011e1554bec836302c21e943d3984b0b225dec1898093070e1f62009c1110015003eb3b800480170514036800500160404037841e8017001c002800b1f320e2ca06832d0a9a028c007817f012a004c43a400f801e004c31c400f839e05b2005c005001604e408c89848017003c002814500c65034005927b0462001c064806d04c25f64011962101b2261c051854f006200640fa8121079603fc4e98203128a) (q (ReplayFast.packedGroup 2 0x241b4836b07321e3c5bb801f000a01d40fa85cd076a154400682b112ce194c0ef80a6801b0ed40038081081e0ebc041821d03bd002600183632a920d1c38c878f05ca002434c830b00820ac2000c00d01d20034071800d010e01fc001839d000e05bcaee836b016612d400085330a5e503400785590242) (ReplayFast.packedGroup 1 0x2c000802900a21d545669549000500062c7800b000201f401480070392072c10380132ed2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39305 : (runProg 6 (evenMask 217) (s39305,get4 s39305 0) p39305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h94 h96 h103 h106 h109 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39305 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,Z6870,(R u1 Z7 1)⟩,⟨Z916,Z4397,Z7300,Z916⟩,⟨(R u4 Z1838 4),(R Z5295 u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2608,Z5838,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z173 68),Z3679,Z6965,(R u68 Z173 68)⟩,⟨(R u94 Z1120 94),Z4601,Z7454,(R u94 Z1120 94)⟩,⟨Z2035,Z5410,Z2035,Z2035⟩,⟨(R u117 Z2745 117),Z6147,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3868,Z7073,(R u65 Z424 65)⟩,⟨Z1347,(R Z5077 u103 103),Z7639,Z1347⟩,⟨Z2223,(R Z5533 u103 103),Z2223,Z2223⟩,⟨(R u57 Z2922 57),Z6462,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4242 u87 87),Z7186,(R u14 Z665 14)⟩,⟨(R u15 Z1570 15),Z5183,Z7825,(R u15 Z1570 15)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5698,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3093,Z6743,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,Z6896,(R u65 Z28 65)⟩,⟨Z970,Z4480,Z7344,Z970⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5320,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2663,Z5864,Z2663,Z2663⟩⟩,⟨⟨Z228,Z3718,Z7001,Z228⟩,⟨Z1186,Z4658,Z7474,Z1186⟩,⟨Z2076,Z5445,Z2076,Z2076⟩,⟨(R u117 Z2780 117),Z6217,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4122 u87 87),Z7099,(R (R Z492 u78 78) u106 106)⟩,⟨Z1386,Z5098,Z7680,Z1386⟩,⟨Z2248,Z5554,Z2248,Z2248⟩,⟨(R (R u121 Z2945 121) u125 125),Z6602,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u15 Z715 15),Z4290,Z7215,(R u15 Z715 15)⟩,⟨Z1659,(R (R Z5211 u87 87) u103 103),Z1659,Z1659⟩,⟨(R u64 Z2464 64),(R Z5734 u103 103),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨(R (R Z3205 u125 125) u128 128),Z6768,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3577,Z6915,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4528 u103 103),Z7392,(R u68 Z1010 68)⟩,⟨Z1950,(R Z5352 u103 103),Z1950,Z1950⟩,⟨Z2697,Z6010,Z2697,Z2697⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3778,Z7022,(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1239 57),Z4686,Z7520,(R u57 Z1239 57)⟩,⟨Z2145,(R Z5470 u106 106),Z2145,Z2145⟩,⟨(R u53 Z2819 53),Z6286,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4170,Z7138,(R u4 Z555 4)⟩,⟨(R u96 Z1426 96),Z5134,Z7723,(R u96 Z1426 96)⟩,⟨(R Z2291 u106 106),Z5581,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2979 121),Z6666,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4334,Z7243,(R u15 (R u14 Z759 14) 15)⟩,⟨Z1735,(R Z5231 u87 87),Z1735,Z1735⟩,⟨Z2487,(R Z5758 u106 106),Z2487,Z2487⟩,⟨(R u64 (R Z3290 u32 32) 64),Z6789,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3633,Z6937,(R u4 Z157 4)⟩,⟨Z1076,(R Z4562 u106 106),Z7421,Z1076⟩,⟨Z1974,(R Z5377 u106 106),Z1974,Z1974⟩,⟨Z2717,Z6079,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z366 68),Z3823,Z7050,(R u68 Z366 68)⟩,⟨Z1302,Z4722,Z7580,Z1302⟩,⟨Z2197,Z5499,Z2197,Z2197⟩,⟨Z2897,Z6358,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4212 u87 87) u103 103),Z7161,(R u68 Z592 68)⟩,⟨(R u94 Z1481 94),(R Z5154 u106 106),Z7794,(R u94 Z1481 94)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5669 u106 106),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R u127 (R u121 Z3038 121) 127),Z6725,(R u127 (R u121 Z3038 121) 127),(R u127 (R u121 Z3038 121) 127)⟩⟩,⟨⟨Z864,Z4364,Z7275,Z864⟩,⟨Z1789,(R (R Z5265 u87 87) u103 103),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5786 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,Z6827,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,Z6878,(R u1 Z13 1)⟩,⟨Z935,Z4404,Z7304,Z935⟩,⟨(R u68 Z1854 68),(R Z5301 u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2613,Z5843,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z180 1),Z3684,Z6973,(R u1 Z180 1)⟩,⟨Z1130,Z4606,Z7458,Z1130⟩,⟨Z2051,Z5419,Z2051,Z2051⟩,⟨(R (R u117 Z2752 117) u125 125),Z6170,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z3876,Z7077,(R u65 Z431 65)⟩,⟨Z1358,Z5083,Z7657,Z1358⟩,⟨Z2233,(R Z5538 u103 103),Z2233,Z2233⟩,⟨(R u57 Z2928 57),Z6478,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4258,Z7193,(R (R u14 Z676 14) u30 30)⟩,⟨(R u127 Z1592 127),(R Z5194 u87 87),Z7834,(R u127 Z1592 127)⟩,⟨(R u15 Z2410 15),Z5703,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3100 u128 128),Z6748,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3548,Z6901,(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4493,Z7363,(R u4 Z980 4)⟩,⟨Z1924,Z5324,Z1924,Z1924⟩,⟨Z2668,Z5958,Z2668,Z2668⟩⟩,⟨⟨Z251,Z3724,Z7005,Z251⟩,⟨(R Z1203 u32 32),Z4664,Z7479,(R Z1203 u32 32)⟩,⟨(R Z2080 u103 103),Z5450,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2784 117),Z6226,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4141,Z7109,(R u15 Z512 15)⟩,⟨Z1391,(R Z5105 u106 106),Z7700,Z1391⟩,⟨Z2266,Z5566,Z2266,Z2266⟩,⟨(R u57 Z2949 57),Z6618,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4304,Z7221,(R u15 Z719 15)⟩,⟨(R u65 Z1694 65),(R Z5216 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2468 64),(R Z5740 u103 103),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6774,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3582,Z6921,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4534 u103 103),Z7399,(R u68 Z1016 68)⟩,⟨Z1959,Z5357,Z1959,Z1959⟩,⟨Z2701,Z6034,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z335 4),Z3784,Z7028,(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),Z4697,Z7546,(R u121 Z1268 121)⟩,⟨Z2154,Z5477,Z2154,Z2154⟩,⟨(R u127 (R u117 Z2843 117) 127),Z6306,(R u127 (R u117 Z2843 117) 127),(R u127 (R u117 Z2843 117) 127)⟩⟩,⟨⟨(R u4 Z563 4),Z4182,Z7142,(R u4 Z563 4)⟩,⟨Z1436,(R Z5139 u103 103),Z7772,Z1436⟩,⟨(R u109 Z2322 109),(R Z5654 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u57 Z3001 57),Z6681,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4346,Z7258,(R u96 Z803 96)⟩,⟨Z1750,(R (R Z5248 u87 87) u106 106),Z1750,Z1750⟩,⟨Z2495,(R Z5770 u106 106),Z2495,Z2495⟩,⟨Z3333,Z6798,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3641,Z6941,(R u68 Z161 68)⟩,⟨Z1099,(R Z4566 u106 106),Z7427,Z1099⟩,⟨Z1984,Z5386,Z1984,Z1984⟩,⟨(R u53 Z2724 53),Z6094,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3833,Z7057,(R u68 Z373 68)⟩,⟨(R Z1313 u30 30),(R (R Z5062 u87 87) u103 103),Z7586,(R Z1313 u30 30)⟩,⟨Z2207,Z5504,Z2207,Z2207⟩,⟨(R Z2906 u128 128),Z6386,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4218 u87 87),Z7168,(R u15 Z611 15)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5161,Z7805,(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u14 Z2361 14),Z5675,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3052,Z6729,Z3052,Z3052⟩⟩,⟨⟨Z887,(R Z4377 u103 103),Z7281,Z887⟩,⟨(R Z1816 u103 103),(R (R Z5271 u87 87) u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2560,Z5799,Z2560,Z2560⟩,⟨Z3385,Z6835,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,Z6885,(R u65 Z20 65)⟩,⟨Z945,Z4410,Z7321,Z945⟩,⟨(R u68 Z1862 68),(R Z5307 u87 87),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2639,Z5848,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z207 65),Z3696,Z6978,(R u65 Z207 65)⟩,⟨Z1137,Z4612,Z7464,Z1137⟩,⟨Z2055,Z5424,Z2055,Z2055⟩,⟨(R u53 Z2756 53),Z6186,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u14 Z452 14),Z3881,Z7082,(R u14 Z452 14)⟩,⟨Z1367,Z5088,Z7664,Z1367⟩,⟨Z2238,(R Z5544 u106 106),Z2238,Z2238⟩,⟨(R u121 Z2933 121),Z6506,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4270 u103 103),Z7197,(R u15 Z707 15)⟩,⟨(R u96 Z1637 96),(R Z5201 u87 87),Z7843,(R u96 Z1637 96)⟩,⟨(R u127 Z2433 127),(R (R Z5713 u103 103) u106 106),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨(R Z3104 u128 128),Z6756,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3564,Z6906,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4501,Z7367,(R u4 Z987 4)⟩,⟨Z1937,(R Z5330 u106 106),Z1937,Z1937⟩,⟨Z2673,Z5974,Z2673,Z2673⟩⟩,⟨⟨Z277,Z3730,Z7010,Z277⟩,⟨Z1221,Z4673,Z7484,Z1221⟩,⟨(R u57 Z2086 57),(R Z5460 u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2788 117),Z6246,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4149 u106 106),Z7116,(R Z541 u79 79)⟩,⟨Z1397,Z5110,Z7706,Z1397⟩,⟨Z2274,Z5570,Z2274,Z2274⟩,⟨(R u57 Z2953 57),Z6634,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4316,Z7225,(R u15 Z723 15)⟩,⟨Z1712,(R Z5220 u87 87),Z1712,Z1712⟩,⟨Z2472,(R Z5745 u103 103),Z2472,Z2472⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6780,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3589,Z6926,(R u4 Z148 4)⟩,⟨(R u53 Z1032 53),(R Z4541 u103 103),Z7404,(R u53 Z1032 53)⟩,⟨Z1964,(R Z5366 u103 103),Z1964,Z1964⟩,⟨Z2706,Z6050,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z345 4),Z3791,Z7034,(R u4 Z345 4)⟩,⟨(R u121 Z1276 121),Z4704,Z7564,(R u121 Z1276 121)⟩,⟨Z2159,Z5489,Z2159,Z2159⟩,⟨(R u64 Z2876 64),Z6326,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4194 u87 87),Z7148,(R u68 Z577 68)⟩,⟨Z1447,(R Z5144 u103 103),Z7780,Z1447⟩,⟨(R u109 Z2330 109),(R Z5659 u103 103),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u57 Z3014 57),Z6713,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4354,Z7262,(R u1 Z814 1)⟩,⟨(R Z1763 u106 106),(R Z5253 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2503 u128 128),(R Z5775 u106 106),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3341,Z6806,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3647,Z6946,(R u68 Z165 68)⟩,⟨(R u94 Z1107 94),(R Z4574 u106 106),Z7432,(R u94 Z1107 94)⟩,⟨Z1998,Z5398,Z1998,Z1998⟩,⟨(R u53 Z2735 53),Z6114,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z384,Z3840,Z7063,Z384⟩,⟨(R u94 Z1326 94),(R Z5067 u87 87),Z7602,(R u94 Z1326 94)⟩,⟨Z2214,Z5523,Z2214,Z2214⟩,⟨(R Z2910 u128 128),Z6414,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4229 u87 87),Z7177,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R u94 Z1537 94) 96),Z5173,Z7810,(R u96 (R u94 Z1537 94) 96)⟩,⟨Z2365,Z5688,Z2365,Z2365⟩,⟨(R u64 Z3069 64),Z6734,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z897,(R Z4382 u106 106),Z7287,Z897⟩,⟨(R u4 Z1825 4),(R Z5278 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2585,Z5804,Z2585,Z2585⟩,⟨Z3455,Z6852,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z6889,(R u65 Z24 65)⟩,⟨(R Z966 u87 87),(R Z4470 u103 103),Z7337,(R Z966 u87 87)⟩,⟨(R u53 Z1874 53),Z5315,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2658,Z5857,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z214 65),Z3712,Z6985,(R u65 Z214 65)⟩,⟨Z1153,Z4650,Z7469,Z1153⟩,⟨Z2070,Z5428,Z2070,Z2070⟩,⟨(R u53 Z2760 53),Z6206,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3891,Z7093,(R Z487 u78 78)⟩,⟨Z1377,Z5093,Z7671,Z1377⟩,⟨Z2242,(R Z5548 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2938 121),Z6526,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4278,Z7202,(R u15 Z711 15)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5205 u87 87),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2459,(R Z5721 u103 103),Z2459,Z2459⟩,⟨(R Z3183 u30 30),Z6762,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3570,Z6911,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4514 u103 103) u106 106),Z7384,(R u68 Z1002 68)⟩,⟨Z1945,Z5335,Z1945,Z1945⟩,⟨Z2679,Z5998,Z2679,Z2679⟩⟩,⟨⟨(R u15 Z289 15),Z3762,Z7017,(R u15 Z289 15)⟩,⟨(R u96 Z1226 96),Z4678,Z7493,(R u96 Z1226 96)⟩,⟨(R u121 Z2125 121),(R Z5466 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2807 53),Z6270,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z546,Z4162,Z7123,Z546⟩,⟨(R Z1420 u32 32),(R Z5127 u103 103),Z7713,(R Z1420 u32 32)⟩,⟨Z2285,Z5575,Z2285,Z2285⟩,⟨(R u121 Z2973 121),Z6647,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4329 u106 106),Z7236,(R u15 Z729 15)⟩,⟨Z1724,(R Z5226 u87 87),Z1724,Z1724⟩,⟨Z2481,(R Z5754 u106 106),Z2481,Z2481⟩,⟨(R u64 Z3281 64),Z6785,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3595,Z6930,(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R Z4546 u103 103),Z7412,(R u117 Z1059 117)⟩,⟨Z1970,(R Z5370 u103 103),Z1970,Z1970⟩,⟨Z2713,Z6070,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z352 4),Z3803,Z7044,(R u4 Z352 4)⟩,⟨Z1282,Z4712,Z7574,Z1282⟩,⟨Z2189,Z5494,Z2189,Z2189⟩,⟨Z2882,Z6342,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z586 68),(R Z4205 u87 87),Z7155,(R u68 Z586 68)⟩,⟨(R Z1472 u30 30),(R Z5150 u106 106),Z7785,(R Z1472 u30 30)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z5665 u106 106),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R u121 Z3028 121),Z6718,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4358,Z7269,(R u65 Z849 65)⟩,⟨Z1771,(R (R (R Z5258 u87 87) u103 103) u106 106),Z1771,Z1771⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5780 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,Z6816,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3672,Z6956,(R u68 Z169 68)⟩,⟨Z1114,(R Z4582 u106 106),Z7440,Z1114⟩,⟨Z2003,Z5404,Z2003,Z2003⟩,⟨(R u117 Z2740 117),Z6138,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3861,Z7068,(R u65 Z415 65)⟩,⟨Z1338,(R Z5071 u87 87),Z7625,Z1338⟩,⟨Z2219,Z5528,Z2219,Z2219⟩,⟨(R u57 Z2917 57),Z6434,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4237 u87 87),Z7182,(R u14 Z657 14)⟩,⟨Z1553,Z5178,Z7820,Z1553⟩,⟨(R u109 Z2376 109),Z5693,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3076,Z6739,Z3076,Z3076⟩⟩,⟨⟨Z911,Z4388,Z7295,Z911⟩,⟨(R u4 Z1833 4),(R Z5283 u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2601,Z5809,Z2601,Z2601⟩,⟨Z3463,Z6863,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3489,Z6872,(R u1 Z10 1)⟩,⟨Z917,Z4398,Z7301,Z917⟩,⟨(R u68 Z1848 68),(R Z5296 u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2609,Z5839,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z174 68),Z3680,Z6967,(R u68 Z174 68)⟩,⟨Z1121,Z4602,Z7455,Z1121⟩,⟨Z2038,Z5412,Z2038,Z2038⟩,⟨(R u117 Z2747 117),Z6150,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3873,Z7074,(R u65 Z427 65)⟩,⟨Z1349,(R Z5078 u106 106),Z7641,Z1349⟩,⟨Z2224,(R Z5535 u103 103),Z2224,Z2224⟩,⟨(R u57 Z2923 57),Z6469,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4245 u87 87),Z7189,(R u14 Z667 14)⟩,⟨(R u96 Z1580 96),Z5185,Z7827,(R u96 Z1580 96)⟩,⟨Z2401,Z5699,Z2401,Z2401⟩,⟨Z3094,Z6744,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,Z6897,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4486,Z7348,(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),Z5321,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2665,Z5866,Z2665,Z2665⟩⟩,⟨⟨(R u14 Z237 14),Z3719,Z7002,(R u14 Z237 14)⟩,⟨Z1189,Z4661,Z7475,Z1189⟩,⟨(R Z2077 u103 103),Z5447,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2781 117),Z6218,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z493,Z4126,Z7100,Z493⟩,⟨Z1388,Z5100,Z7683,Z1388⟩,⟨Z2249,Z5555,Z2249,Z2249⟩,⟨Z2946,Z6606,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z716 15),Z4294,Z7216,(R u15 Z716 15)⟩,⟨(R u1 Z1663 1),(R (R Z5212 u87 87) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2465,(R Z5735 u103 103),Z2465,Z2465⟩,⟨(R u127 Z3254 127),Z6770,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3578,Z6917,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4529 u103 103),Z7393,(R u68 Z1012 68)⟩,⟨Z1951,(R Z5353 u106 106),Z1951,Z1951⟩,⟨Z2698,Z6014,Z2698,Z2698⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3780,Z7024,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1242 57),Z4693,Z7536,(R u57 Z1242 57)⟩,⟨Z2147,(R Z5471 u106 106),Z2147,Z2147⟩,⟨(R u53 Z2822 53),Z6294,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4174,Z7139,(R u4 Z557 4)⟩,⟨(R u96 Z1427 96),Z5135,Z7728,(R u96 Z1427 96)⟩,⟨(R Z2292 u106 106),Z5582,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2981 121),Z6673,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4342,Z7244,(R u15 (R u14 Z760 14) 15)⟩,⟨Z1736,(R Z5232 u87 87),Z1736,Z1736⟩,⟨Z2489,(R Z5759 u106 106),Z2489,Z2489⟩,⟨Z3317,Z6790,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3635,Z6938,(R u4 Z158 4)⟩,⟨Z1088,(R Z4563 u106 106),Z7423,Z1088⟩,⟨Z1975,(R Z5378 u106 106),Z1975,Z1975⟩,⟨Z2718,Z6082,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z367 68),Z3827,Z7053,(R u68 Z367 68)⟩,⟨Z1308,(R Z5057 u87 87),Z7582,Z1308⟩,⟨Z2198,Z5500,Z2198,Z2198⟩,⟨Z2898,Z6370,Z2898,Z2898⟩⟩,⟨⟨Z595,(R (R Z4213 u87 87) u106 106),Z7163,Z595⟩,⟨Z1485,Z5158,Z7797,Z1485⟩,⟨Z2348,(R Z5670 u106 106),Z2348,Z2348⟩,⟨(R u121 Z3039 121),Z6726,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z873,Z4373,Z7276,Z873⟩,⟨(R Z1813 u103 103),(R (R Z5266 u87 87) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5796,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,Z6830,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3500,Z6879,(R u1 Z15 1)⟩,⟨Z938,Z4406,Z7305,Z938⟩,⟨(R u68 Z1857 68),(R Z5303 u87 87),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2623,Z5844,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z186 1),Z3686,Z6974,(R u1 Z186 1)⟩,⟨Z1132,Z4608,Z7459,Z1132⟩,⟨Z2052,(R Z5420 u103 103),Z2052,Z2052⟩,⟨Z2753,Z6174,Z2753,Z2753⟩⟩,⟨⟨Z436,Z3877,Z7078,Z436⟩,⟨Z1363,Z5084,Z7658,Z1363⟩,⟨Z2234,(R Z5539 u103 103),Z2234,Z2234⟩,⟨(R u57 Z2929 57),Z6486,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4265,Z7194,(R (R u14 Z677 14) u30 30)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5196 u87 87),Z7835,(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u15 Z2419 15),Z5705,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3101 u128 128),Z6749,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,Z6902,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4494,Z7364,(R u4 Z982 4)⟩,⟨Z1929,Z5325,Z1929,Z1929⟩,⟨Z2670,Z5962,Z2670,Z2670⟩⟩,⟨⟨Z264,Z3725,Z7006,Z264⟩,⟨(R Z1207 u32 32),Z4665,Z7480,(R Z1207 u32 32)⟩,⟨(R Z2081 u103 103),Z5452,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2785 117),Z6234,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z517,Z4142,Z7111,Z517⟩,⟨Z1392,Z5106,Z7701,Z1392⟩,⟨Z2267,Z5567,Z2267,Z2267⟩,⟨(R u57 Z2950 57),Z6622,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4305,Z7222,(R u15 Z720 15)⟩,⟨(R u65 Z1698 65),(R Z5217 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2469,(R Z5741 u103 103),Z2469,Z2469⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6775,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3583,Z6923,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1018,(R Z4537 u103 103),Z7400,Z1018⟩,⟨Z1961,Z5358,Z1961,Z1961⟩,⟨Z2703,Z6038,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z339 4),Z3786,Z7029,(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),Z4698,Z7553,(R u121 Z1270 121)⟩,⟨Z2156,Z5478,Z2156,Z2156⟩,⟨Z2859,Z6314,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z564 4),(R Z4189 u87 87),Z7145,(R u4 Z564 4)⟩,⟨(R u96 Z1438 96),(R Z5141 u103 103),Z7776,(R u96 Z1438 96)⟩,⟨(R u109 Z2323 109),(R Z5656 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u57 Z3002 57),Z6682,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4349,Z7259,(R u96 Z804 96)⟩,⟨(R Z1760 u106 106),(R Z5249 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2498,(R Z5771 u106 106),Z2498,Z2498⟩,⟨Z3335,Z6800,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3642,Z6942,(R u68 Z162 68)⟩,⟨(R Z1100 u30 30),(R Z4569 u106 106),Z7428,(R Z1100 u30 30)⟩,⟨Z1986,Z5387,Z1986,Z1986⟩,⟨(R u53 Z2725 53),Z6102,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3835,Z7059,(R u68 Z377 68)⟩,⟨(R u94 Z1319 94),(R (R Z5063 u87 87) u106 106),Z7599,(R u94 Z1319 94)⟩,⟨Z2210,Z5506,Z2210,Z2210⟩,⟨(R Z2907 u128 128),Z6394,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4220 u87 87),Z7173,(R u15 Z613 15)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5162,Z7806,(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2362,Z5676,Z2362,Z2362⟩,⟨(R u64 Z3058 64),Z6731,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z888,(R Z4378 u103 103),Z7283,Z888⟩,⟨(R Z1817 u103 103),(R (R Z5273 u87 87) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2576,Z5800,Z2576,Z2576⟩,⟨Z3422,Z6848,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,Z6886,(R u65 Z21 65)⟩,⟨Z952,Z4412,Z7323,Z952⟩,⟨(R u68 Z1863 68),(R Z5308 u87 87),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2645,Z5850,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z208 65),Z3707,Z6979,(R u65 Z208 65)⟩,⟨Z1146,Z4613,Z7465,Z1146⟩,⟨Z2056,Z5425,Z2056,Z2056⟩,⟨(R u53 Z2757 53),Z6190,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u14 Z453 14),Z3888,Z7088,(R u14 Z453 14)⟩,⟨Z1370,Z5090,Z7665,Z1370⟩,⟨Z2239,(R Z5545 u106 106),Z2239,Z2239⟩,⟨(R u121 Z2934 121),Z6513,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4273 u106 106),Z7198,(R u15 Z708 15)⟩,⟨(R u96 Z1638 96),(R Z5202 u87 87),Z7844,(R u96 Z1638 96)⟩,⟨(R u127 (R u109 Z2439 109) 127),(R (R Z5714 u103 103) u106 106),(R u127 (R u109 Z2439 109) 127),(R u127 (R u109 Z2439 109) 127)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6758,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3566,Z6908,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z4502,Z7373,(R u4 Z989 4)⟩,⟨Z1939,Z5331,Z1939,Z1939⟩,⟨Z2674,Z5978,Z2674,Z2674⟩⟩,⟨⟨(R Z279 u78 78),Z3756,Z7013,(R Z279 u78 78)⟩,⟨(R u96 Z1222 96),Z4674,Z7486,(R u96 Z1222 96)⟩,⟨(R u57 Z2099 57),(R Z5461 u103 103),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2789 117),Z6250,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z543,(R Z4150 u106 106),Z7119,Z543⟩,⟨Z1398,Z5111,Z7707,Z1398⟩,⟨Z2275,Z5572,Z2275,Z2275⟩,⟨(R u57 Z2954 57),Z6638,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4322,Z7229,(R u15 Z724 15)⟩,⟨Z1713,(R Z5223 u87 87),Z1713,Z1713⟩,⟨(R u64 Z2473 64),(R Z5747 u103 103),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨(R u64 Z3275 64),Z6781,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3591,Z6927,(R u4 Z149 4)⟩,⟨(R u53 Z1038 53),(R Z4542 u103 103),Z7405,(R u53 Z1038 53)⟩,⟨Z1965,(R Z5367 u103 103),Z1965,Z1965⟩,⟨Z2707,Z6054,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z346 4),Z3792,Z7037,(R u4 Z346 4)⟩,⟨(R u121 Z1277 121),Z4709,Z7567,(R u121 Z1277 121)⟩,⟨Z2160,Z5490,Z2160,Z2160⟩,⟨(R u64 Z2877 64),Z6330,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4196 u87 87),Z7150,(R u68 Z580 68)⟩,⟨(R Z1469 u30 30),(R Z5145 u103 103),Z7782,(R Z1469 u30 30)⟩,⟨(R u109 Z2332 109),(R Z5660 u103 103),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u57 Z3015 57),Z6714,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4355,Z7263,(R u65 Z840 65)⟩,⟨(R Z1764 u106 106),(R Z5254 u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2504 u128 128),(R Z5776 u106 106),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3351,Z6809,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3649,Z6950,(R u68 Z166 68)⟩,⟨Z1108,(R Z4577 u106 106),Z7435,Z1108⟩,⟨Z2000,Z5399,Z2000,Z2000⟩,⟨(R u53 Z2736 53),Z6118,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z387,Z3841,Z7064,Z387⟩,⟨Z1328,(R Z5068 u87 87),Z7603,Z1328⟩,⟨Z2215,Z5525,Z2215,Z2215⟩,⟨(R Z2911 u128 128),Z6418,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4230 u87 87),Z7179,(R u14 Z653 14)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5174,Z7815,(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u14 Z2366 14),Z5689,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u64 Z3070 64),Z6735,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z899,(R Z4384 u106 106),Z7290,Z899⟩,⟨(R u4 Z1827 4),(R Z5279 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2598,Z5805,Z2598,Z2598⟩,⟨Z3456,Z6853,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,Z6892,(R u65 Z25 65)⟩,⟨Z967,(R Z4472 u103 103),Z7339,Z967⟩,⟨(R u53 Z1883 53),(R Z5316 u103 103),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2660,Z5858,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z218 65),Z3713,Z6986,(R u65 Z218 65)⟩,⟨Z1155,Z4652,Z7470,Z1155⟩,⟨Z2071,Z5429,Z2071,Z2071⟩,⟨(R u53 Z2761 53),Z6210,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3892,Z7095,(R (R Z488 u78 78) u106 106)⟩,⟨Z1379,Z5095,Z7674,Z1379⟩,⟨Z2243,(R Z5549 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2942 121),Z6570,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4285,Z7206,(R u15 Z712 15)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5206 u87 87),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u64 Z2460 64),(R Z5722 u103 103),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R u94 Z3202 94),Z6764,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3572,Z6912,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4516 u103 103) u106 106),Z7386,(R u68 Z1004 68)⟩,⟨Z1946,Z5336,Z1946,Z1946⟩,⟨Z2690,Z6002,Z2690,Z2690⟩⟩,⟨⟨(R u15 Z301 15),Z3763,Z7018,(R u15 Z301 15)⟩,⟨(R u96 Z1228 96),Z4679,Z7499,(R u96 Z1228 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5467 u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u53 Z2809 53),Z6273,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4166,Z7124,(R u4 Z548 4)⟩,⟨(R u96 Z1421 96),(R Z5128 u106 106),Z7715,(R u96 Z1421 96)⟩,⟨Z2287,Z5577,Z2287,Z2287⟩,⟨(R u121 Z2974 121),Z6654,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4330 u106 106),Z7239,(R u15 Z730 15)⟩,⟨Z1726,(R Z5228 u87 87),Z1726,Z1726⟩,⟨Z2482,(R Z5755 u106 106),Z2482,Z2482⟩,⟨(R u64 (R (R Z3287 u32 32) u63 63) 64),Z6786,(R u64 (R (R Z3287 u32 32) u63 63) 64),(R u64 (R (R Z3287 u32 32) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3596,Z6933,(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R Z4548 u103 103),Z7414,(R u117 Z1067 117)⟩,⟨Z1971,(R Z5371 u103 103),Z1971,Z1971⟩,⟨Z2714,Z6074,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z353 4),Z3806,Z7047,(R u4 Z353 4)⟩,⟨Z1288,Z4713,Z7575,Z1288⟩,⟨Z2191,Z5495,Z2191,Z2191⟩,⟨Z2891,Z6350,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z587 68),(R Z4206 u87 87),Z7156,(R u68 Z587 68)⟩,⟨Z1473,(R Z5151 u106 106),Z7787,Z1473⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z5666 u106 106),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R u121 Z3029 121),Z6719,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4359,Z7270,(R u65 Z851 65)⟩,⟨Z1773,(R (R Z5259 u87 87) u103 103),Z1773,Z1773⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5781 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,Z6820,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3674,Z6957,(R u68 Z170 68)⟩,⟨(R u94 Z1116 94),(R Z4584 u106 106),Z7441,(R u94 Z1116 94)⟩,⟨Z2030,Z5405,Z2030,Z2030⟩,⟨(R u117 Z2741 117),Z6142,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3862,Z7069,(R u65 Z418 65)⟩,⟨Z1341,Z5073,Z7630,Z1341⟩,⟨Z2220,Z5529,Z2220,Z2220⟩,⟨(R u57 Z2918 57),Z6441,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4238 u87 87),Z7183,(R u14 Z659 14)⟩,⟨Z1564,Z5179,Z7821,Z1564⟩,⟨(R u109 Z2377 109),Z5694,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3086,Z6740,Z3086,Z3086⟩⟩,⟨⟨Z913,Z4393,Z7296,Z913⟩,⟨(R u4 Z1834 4),(R Z5292 u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2602,Z5811,Z2602,Z2602⟩,⟨Z3464,Z6865,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3491,Z6874,(R u1 Z11 1)⟩,⟨Z924,Z4400,Z7302,Z924⟩,⟨(R u68 Z1851 68),(R Z5298 u87 87),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2610,Z5840,Z2610,Z2610⟩⟩,⟨⟨Z175,Z3682,Z6968,Z175⟩,⟨(R u94 Z1122 94),Z4604,Z7456,(R u94 Z1122 94)⟩,⟨Z2039,Z5413,Z2039,Z2039⟩,⟨(R u117 Z2748 117),Z6154,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3874,Z7075,(R u65 Z428 65)⟩,⟨Z1352,Z5079,Z7654,Z1352⟩,⟨Z2225,(R Z5536 u103 103),Z2225,Z2225⟩,⟨(R u57 Z2926 57),Z6470,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4246 u87 87),Z7190,(R u14 Z670 14)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5187,Z7830,(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2406,Z5700,Z2406,Z2406⟩,⟨Z3098,Z6745,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,Z6898,(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4490,Z7349,(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5322,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2666,Z5869,Z2666,Z2666⟩⟩,⟨⟨(R u14 Z243 14),Z3721,Z7003,(R u14 Z243 14)⟩,⟨Z1192,Z4662,Z7476,Z1192⟩,⟨(R Z2078 u103 103),Z5448,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2782 117),Z6221,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4130,Z7105,(R u15 Z500 15)⟩,⟨Z1389,Z5103,Z7685,Z1389⟩,⟨Z2254,Z5556,Z2254,Z2254⟩,⟨(R u57 Z2947 57),Z6610,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4298,Z7218,(R u15 Z717 15)⟩,⟨(R u65 Z1689 65),(R Z5213 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2466 64),(R Z5736 u103 103),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨(R u127 Z3256 127),Z6772,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3579,Z6919,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4530 u103 103),Z7395,(R u68 Z1013 68)⟩,⟨Z1952,Z5354,Z1952,Z1952⟩,⟨Z2699,Z6022,Z2699,Z2699⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3782,Z7025,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1248 57),Z4694,Z7540,(R u57 Z1248 57)⟩,⟨Z2149,Z5474,Z2149,Z2149⟩,⟨(R u117 Z2833 117),Z6298,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4175,Z7140,(R u4 Z560 4)⟩,⟨(R u96 Z1431 96),Z5136,Z7730,(R u96 Z1431 96)⟩,⟨Z2293,Z5584,Z2293,Z2293⟩,⟨(R Z2998 u106 106),Z6674,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4344,Z7245,(R u15 (R u14 Z762 14) 15)⟩,⟨Z1738,(R Z5233 u87 87),Z1738,Z1738⟩,⟨Z2491,(R Z5768 u106 106),Z2491,Z2491⟩,⟨Z3325,Z6791,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3637,Z6939,(R u68 Z159 68)⟩,⟨(R Z1097 u30 30),(R Z4564 u106 106),Z7425,(R Z1097 u30 30)⟩,⟨Z1976,(R Z5379 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2721 53),Z6086,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3829,Z7055,(R u68 Z371 68)⟩,⟨(R Z1310 u30 30),(R Z5059 u87 87),Z7583,(R Z1310 u30 30)⟩,⟨Z2200,Z5501,Z2200,Z2200⟩,⟨Z2901,Z6374,Z2901,Z2901⟩⟩,⟨⟨Z599,(R (R Z4214 u87 87) u106 106),Z7165,Z599⟩,⟨Z1487,Z5159,Z7800,Z1487⟩,⟨Z2359,Z5673,Z2359,Z2359⟩,⟨(R u121 Z3040 121),Z6727,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z882,Z4374,Z7279,Z882⟩,⟨(R Z1814 u103 103),(R (R Z5268 u87 87) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5797,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3378,Z6833,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,Z6881,(R u1 Z17 1)⟩,⟨Z940,Z4408,Z7311,Z940⟩,⟨(R u68 Z1859 68),(R Z5304 u87 87),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2634,Z5845,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z202 65),Z3691,Z6975,(R u65 Z202 65)⟩,⟨Z1134,Z4609,Z7461,Z1134⟩,⟨Z2053,(R Z5421 u106 106),Z2053,Z2053⟩,⟨(R u53 Z2754 53),Z6178,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z440,Z3878,Z7079,Z440⟩,⟨Z1364,Z5085,Z7660,Z1364⟩,⟨Z2236,(R Z5540 u103 103),Z2236,Z2236⟩,⟨(R u121 Z2930 121),Z6498,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4266,Z7195,(R (R u14 Z678 14) u30 30)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5197 u87 87) u103 103),Z7838,(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u109 Z2428 109),(R (R Z5710 u103 103) u106 106),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3102,Z6751,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3551,Z6904,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4498,Z7365,(R u4 Z984 4)⟩,⟨Z1931,Z5328,Z1931,Z1931⟩,⟨Z2671,Z5966,Z2671,Z2671⟩⟩,⟨⟨(R Z275 u78 78),Z3727,Z7007,(R Z275 u78 78)⟩,⟨(R Z1208 u32 32),Z4666,Z7481,(R Z1208 u32 32)⟩,⟨Z2082,(R (R Z5454 u103 103) u106 106),Z2082,Z2082⟩,⟨(R u117 Z2786 117),Z6238,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z529,Z4143,Z7112,Z529⟩,⟨Z1393,Z5108,Z7702,Z1393⟩,⟨Z2268,Z5568,Z2268,Z2268⟩,⟨(R u57 Z2951 57),Z6623,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4306,Z7223,(R u15 Z721 15)⟩,⟨(R u65 Z1700 65),(R Z5218 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2470 64),(R Z5743 u103 103),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6776,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3585,Z6924,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R Z4538 u103 103),Z7402,Z1023⟩,⟨Z1962,Z5359,Z1962,Z1962⟩,⟨Z2704,Z6042,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z340 4),Z3787,Z7031,(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),Z4701,Z7555,(R u121 Z1271 121)⟩,⟨Z2157,Z5479,Z2157,Z2157⟩,⟨(R u64 Z2870 64),Z6318,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4190 u87 87),Z7146,(R u4 Z566 4)⟩,⟨(R u96 Z1439 96),(R Z5142 u103 103),Z7777,(R u96 Z1439 96)⟩,⟨(R u109 Z2325 109),(R Z5657 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u57 Z3003 57),Z6690,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4350,Z7260,(R (R Z806 u78 78) u79 79)⟩,⟨Z1761,(R Z5251 u87 87),Z1761,Z1761⟩,⟨(R Z2501 u128 128),(R Z5772 u106 106),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3337,Z6802,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3644,Z6943,(R u68 Z163 68)⟩,⟨(R Z1101 u30 30),(R Z4570 u106 106),Z7430,(R Z1101 u30 30)⟩,⟨Z1990,Z5388,Z1990,Z1990⟩,⟨(R u53 Z2728 53),Z6106,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3837,Z7061,(R u68 Z378 68)⟩,⟨(R u94 Z1320 94),(R Z5064 u87 87),Z7600,(R u94 Z1320 94)⟩,⟨Z2212,(R Z5521 u103 103),Z2212,Z2212⟩,⟨Z2908,Z6402,Z2908,Z2908⟩⟩,⟨⟨(R u109 Z644 109),(R Z4226 u87 87),Z7175,(R u109 Z644 109)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5163,Z7808,(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u14 Z2363 14),Z5677,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u64 Z3059 64),Z6732,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z890,(R Z4380 u103 103),Z7284,Z890⟩,⟨Z1818,(R (R Z5274 u87 87) u106 106),Z1818,Z1818⟩,⟨Z2581,Z5802,Z2581,Z2581⟩,⟨Z3428,Z6850,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,Z6887,(R u65 Z22 65)⟩,⟨Z958,Z4414,Z7328,Z958⟩,⟨(R u68 Z1864 68),(R Z5310 u87 87),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2647,Z5854,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z212 65),Z3708,Z6980,(R u65 Z212 65)⟩,⟨Z1151,Z4614,Z7466,Z1151⟩,⟨Z2067,Z5426,Z2067,Z2067⟩,⟨(R u53 Z2758 53),Z6197,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z459 14),Z3889,Z7089,(R u14 Z459 14)⟩,⟨Z1373,(R Z5091 u103 103),Z7667,Z1373⟩,⟨Z2240,(R Z5546 u106 106),Z2240,Z2240⟩,⟨(R u121 Z2936 121),Z6514,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4274 u106 106),Z7199,(R u15 Z709 15)⟩,⟨(R u96 Z1640 96),(R Z5203 u87 87),Z7846,(R u96 Z1640 96)⟩,⟨Z2454,(R (R Z5715 u103 103) u106 106),Z2454,Z2454⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6760,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3568,Z6909,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),Z4506,Z7379,(R u4 Z990 4)⟩,⟨Z1942,Z5333,Z1942,Z1942⟩,⟨Z2677,Z5982,Z2677,Z2677⟩⟩,⟨⟨(R Z280 u78 78),Z3760,Z7014,(R Z280 u78 78)⟩,⟨(R u96 Z1223 96),Z4676,Z7490,(R u96 Z1223 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5462 u103 103),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2805,Z6262,Z2805,Z2805⟩⟩,⟨⟨(R Z544 u79 79),(R Z4151 u106 106),Z7120,(R Z544 u79 79)⟩,⟨(R Z1415 u32 32),Z5112,Z7708,(R Z1415 u32 32)⟩,⟨Z2276,Z5573,Z2276,Z2276⟩,⟨(R u57 Z2955 57),Z6642,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4325 u103 103),Z7232,(R u15 Z725 15)⟩,⟨Z1715,(R (R Z5224 u87 87) u103 103),Z1715,Z1715⟩,⟨(R u64 Z2474 64),(R Z5748 u103 103),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨(R u64 Z3276 64),Z6782,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3593,Z6928,(R u4 Z150 4)⟩,⟨(R u117 Z1056 117),(R Z4544 u103 103),Z7407,(R u117 Z1056 117)⟩,⟨Z1966,(R Z5368 u103 103),Z1966,Z1966⟩,⟨Z2709,Z6058,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z347 4),Z3799,Z7038,(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),Z4710,Z7571,(R u121 Z1279 121)⟩,⟨Z2161,Z5491,Z2161,Z2161⟩,⟨Z2878,Z6334,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z581 68),(R Z4198 u87 87),Z7152,(R u68 Z581 68)⟩,⟨(R Z1470 u30 30),(R Z5146 u103 103),Z7783,(R Z1470 u30 30)⟩,⟨(R u109 Z2334 109),(R Z5661 u103 103),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u127 (R u121 Z3026 121) 127),Z6715,(R u127 (R u121 Z3026 121) 127),(R u127 (R u121 Z3026 121) 127)⟩⟩,⟨⟨(R u65 Z843 65),Z4356,Z7265,(R u65 Z843 65)⟩,⟨Z1765,(R Z5255 u87 87),Z1765,Z1765⟩,⟨(R Z2505 u128 128),(R Z5777 u106 106),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3352,Z6812,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3651,Z6952,(R u68 Z167 68)⟩,⟨(R u94 Z1110 94),(R Z4578 u106 106),Z7437,(R u94 Z1110 94)⟩,⟨Z2001,Z5400,Z2001,Z2001⟩,⟨(R u117 Z2737 117),Z6119,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3854,Z7065,(R u1 Z389 1)⟩,⟨(R u94 Z1331 94),(R Z5069 u87 87),Z7606,(R u94 Z1331 94)⟩,⟨Z2216,Z5526,Z2216,Z2216⟩,⟨(R u57 Z2914 57),Z6422,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4233 u87 87),Z7180,(R u14 Z654 14)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5175,Z7818,(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u14 Z2367 14),Z5690,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R u64 Z3071 64),Z6736,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z903,Z4385,Z7293,Z903⟩,⟨(R u4 Z1828 4),(R Z5281 u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2599,Z5807,Z2599,Z2599⟩,⟨Z3458,Z6857,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,Z6894,(R u65 Z26 65)⟩,⟨(R Z968 u87 87),(R Z4473 u106 106),Z7340,(R Z968 u87 87)⟩,⟨(R u53 Z1887 53),(R Z5317 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2661,Z5860,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z219 65),Z3715,Z6989,(R u65 Z219 65)⟩,⟨Z1182,Z4653,Z7471,Z1182⟩,⟨Z2072,(R Z5443 u103 103),Z2072,Z2072⟩,⟨(R u53 Z2762 53),Z6213,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z3934 u106 106),Z7096,(R Z490 u106 106)⟩,⟨Z1381,Z5096,Z7675,Z1381⟩,⟨Z2245,Z5552,Z2245,Z2245⟩,⟨(R u121 Z2943 121),Z6581,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4286,Z7209,(R u15 Z713 15)⟩,⟨(R u96 Z1649 96),(R Z5208 u87 87),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u64 Z2462 64),(R Z5723 u103 103),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨(R u94 Z3203 94),Z6766,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3574,Z6913,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4520 u103 103),Z7388,(R u68 Z1006 68)⟩,⟨Z1948,Z5337,Z1948,Z1948⟩,⟨Z2693,Z6005,Z2693,Z2693⟩⟩,⟨⟨Z304,Z3775,Z7019,Z304⟩,⟨(R Z1231 u87 87),Z4682,Z7501,(R Z1231 u87 87)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5468 u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u53 Z2810 53),Z6274,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4167,Z7126,(R u4 Z551 4)⟩,⟨Z1424,Z5129,Z7719,Z1424⟩,⟨(R Z2289 u106 106),Z5578,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2976 121),Z6658,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4332 u106 106),Z7241,(R u15 Z731 15)⟩,⟨Z1729,(R Z5229 u87 87),Z1729,Z1729⟩,⟨Z2484,(R Z5756 u106 106),Z2484,Z2484⟩,⟨(R u64 (R (R Z3288 u32 32) u63 63) 64),Z6787,(R u64 (R (R Z3288 u32 32) u63 63) 64),(R u64 (R (R Z3288 u32 32) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3613,Z6934,(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R Z4553 u106 106),Z7419,(R u117 Z1069 117)⟩,⟨Z1972,(R Z5375 u106 106),Z1972,Z1972⟩,⟨Z2715,Z6077,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z361 68),Z3808,Z7048,(R u68 Z361 68)⟩,⟨Z1291,Z4714,Z7576,Z1291⟩,⟨Z2194,Z5496,Z2194,Z2194⟩,⟨Z2892,Z6351,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4209 u87 87) u103 103),Z7159,(R u68 Z589 68)⟩,⟨(R u94 Z1476 94),(R Z5152 u106 106),Z7788,(R u94 Z1476 94)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z5667 u106 106),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R u127 (R u121 Z3036 121) 127),Z6722,(R u127 (R u121 Z3036 121) 127),(R u127 (R u121 Z3036 121) 127)⟩⟩,⟨⟨(R u65 Z854 65),Z4361,Z7273,(R u65 Z854 65)⟩,⟨Z1782,(R (R Z5261 u87 87) u103 103),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5783 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3359,Z6823,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3675,Z6962,(R u68 Z171 68)⟩,⟨(R u94 Z1117 94),Z4596,Z7442,(R u94 Z1117 94)⟩,⟨Z2032,Z5408,Z2032,Z2032⟩,⟨(R u117 Z2742 117),Z6145,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3864,Z7070,(R u65 Z421 65)⟩,⟨Z1343,Z5074,Z7637,Z1343⟩,⟨Z2221,Z5530,Z2221,Z2221⟩,⟨(R u57 Z2920 57),Z6442,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4240 u87 87),Z7184,(R u14 Z661 14)⟩,⟨(R u15 Z1565 15),Z5180,Z7823,(R u15 Z1565 15)⟩,⟨(R u109 Z2382 109),Z5695,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3087,Z6741,Z3087,Z3087⟩⟩,⟨⟨Z914,Z4394,Z7298,Z914⟩,⟨(R u4 Z1836 4),(R Z5293 u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2606,Z5812,Z2606,Z2606⟩,⟨Z3465,Z6866,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3495,Z6876,(R u1 Z12 1)⟩,⟨Z930,Z4402,Z7303,Z930⟩,⟨(R u68 Z1853 68),(R Z5300 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2611,Z5841,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z176 1),Z3683,Z6969,(R u1 Z176 1)⟩,⟨Z1125,Z4605,Z7457,Z1125⟩,⟨Z2044,Z5415,Z2044,Z2044⟩,⟨(R u117 Z2751 117),Z6162,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3875,Z7076,(R u65 Z430 65)⟩,⟨Z1355,Z5081,Z7656,Z1355⟩,⟨Z2228,(R Z5537 u103 103),Z2228,Z2228⟩,⟨(R u57 Z2927 57),Z6474,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4254,Z7191,(R (R u14 Z675 14) u30 30)⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z5193 u87 87),Z7833,(R u127 (R u96 Z1586 96) 127)⟩,⟨(R u15 Z2408 15),Z5702,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3099 u128 128),Z6746,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,Z6899,(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4491,Z7362,(R u4 Z978 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5323,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2667,Z5954,Z2667,Z2667⟩⟩,⟨⟨(R u14 Z248 14),Z3722,Z7004,(R u14 Z248 14)⟩,⟨Z1195,Z4663,Z7477,Z1195⟩,⟨(R Z2079 u103 103),Z5449,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2783 117),Z6222,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u15 Z506 15),Z4134,Z7107,(R u15 Z506 15)⟩,⟨Z1390,(R Z5104 u103 103),Z7699,Z1390⟩,⟨Z2264,Z5557,Z2264,Z2264⟩,⟨(R u57 Z2948 57),Z6614,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4302,Z7220,(R u15 Z718 15)⟩,⟨(R u65 Z1692 65),(R Z5215 u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2467,(R Z5739 u103 103),Z2467,Z2467⟩,⟨(R u127 Z3257 127),Z6773,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3581,Z6920,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4533 u103 103),Z7398,(R u68 Z1015 68)⟩,⟨Z1954,Z5356,Z1954,Z1954⟩,⟨Z2700,Z6030,Z2700,Z2700⟩⟩,⟨⟨Z334,Z3783,Z7027,Z334⟩,⟨(R u121 Z1265 121),Z4696,Z7544,(R u121 Z1265 121)⟩,⟨Z2151,Z5475,Z2151,Z2151⟩,⟨(R u127 (R u117 Z2834 117) 127),Z6302,(R u127 (R u117 Z2834 117) 127),(R u127 (R u117 Z2834 117) 127)⟩⟩,⟨⟨(R u4 Z561 4),Z4178,Z7141,(R u4 Z561 4)⟩,⟨(R u96 Z1433 96),(R (R Z5138 u103 103) u106 106),Z7771,(R u96 Z1433 96)⟩,⟨(R Z2294 u106 106),(R (R Z5653 u103 103) u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z2999,Z6678,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z765 15),Z4345,Z7246,(R u15 Z765 15)⟩,⟨Z1744,(R (R Z5247 u87 87) u103 103),Z1744,Z1744⟩,⟨Z2493,(R Z5769 u106 106),Z2493,Z2493⟩,⟨Z3331,Z6793,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3639,Z6940,(R u68 Z160 68)⟩,⟨(R Z1098 u30 30),(R Z4565 u106 106),Z7426,(R Z1098 u30 30)⟩,⟨Z1982,Z5383,Z1982,Z1982⟩,⟨(R u53 Z2722 53),Z6090,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3830,Z7056,(R u68 Z372 68)⟩,⟨(R Z1311 u30 30),(R Z5061 u87 87),Z7584,(R Z1311 u30 30)⟩,⟨Z2204,Z5503,Z2204,Z2204⟩,⟨Z2904,Z6382,Z2904,Z2904⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4217 u87 87),Z7167,(R u15 (R u14 Z602 14) 15)⟩,⟨(R Z1499 u125 125),Z5160,Z7804,(R Z1499 u125 125)⟩,⟨Z2360,Z5674,Z2360,Z2360⟩,⟨(R u121 Z3041 121),Z6728,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z885,Z4376,Z7280,Z885⟩,⟨Z1815,(R (R Z5270 u87 87) u106 106),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5798,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3380,Z6834,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,Z6884,(R u1 Z18 1)⟩,⟨Z941,Z4409,Z7316,Z941⟩,⟨(R u68 Z1860 68),(R Z5305 u87 87),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2635,Z5847,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z206 65),Z3692,Z6976,(R u65 Z206 65)⟩,⟨Z1135,Z4610,Z7462,Z1135⟩,⟨Z2054,Z5422,Z2054,Z2054⟩,⟨(R u53 Z2755 53),Z6182,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u14 Z446 14),Z3879,Z7080,(R u14 Z446 14)⟩,⟨Z1365,Z5086,Z7661,Z1365⟩,⟨Z2237,(R Z5542 u106 106),Z2237,Z2237⟩,⟨(R u121 Z2932 121),Z6502,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4269 u103 103),Z7196,(R u15 Z706 15)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5199 u87 87),Z7840,(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u127 (R u109 Z2430 109) 127),(R (R Z5712 u103 103) u106 106),(R u127 (R u109 Z2430 109) 127),(R u127 (R u109 Z2430 109) 127)⟩,⟨(R Z3103 u128 128),Z6755,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3563,Z6905,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4499,Z7366,(R u4 Z986 4)⟩,⟨Z1935,(R Z5329 u103 103),Z1935,Z1935⟩,⟨Z2672,Z5970,Z2672,Z2672⟩⟩,⟨⟨(R Z276 u78 78),Z3729,Z7009,(R Z276 u78 78)⟩,⟨(R u96 Z1219 96),Z4668,Z7483,(R u96 Z1219 96)⟩,⟨Z2083,(R Z5457 u103 103),Z2083,Z2083⟩,⟨(R u117 Z2787 117),Z6242,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4146 u103 103),Z7114,(R Z540 u79 79)⟩,⟨Z1394,Z5109,Z7703,Z1394⟩,⟨Z2273,Z5569,Z2273,Z2273⟩,⟨(R u57 Z2952 57),Z6630,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4314,Z7224,(R u15 Z722 15)⟩,⟨Z1706,(R Z5219 u87 87),Z1706,Z1706⟩,⟨(R u64 Z2471 64),(R Z5744 u103 103),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6777,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3586,Z6925,(R u4 Z147 4)⟩,⟨(R u53 Z1027 53),(R Z4540 u103 103),Z7403,(R u53 Z1027 53)⟩,⟨Z1963,Z5360,Z1963,Z1963⟩,⟨Z2705,Z6046,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z341 4),Z3789,Z7032,(R u4 Z341 4)⟩,⟨(R u121 Z1274 121),Z4702,Z7559,(R u121 Z1274 121)⟩,⟨Z2158,Z5488,Z2158,Z2158⟩,⟨(R u64 Z2874 64),Z6322,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4193 u87 87),Z7147,(R u68 Z574 68)⟩,⟨Z1444,(R Z5143 u103 103),Z7779,Z1444⟩,⟨(R u109 Z2328 109),(R Z5658 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u57 Z3013 57),Z6694,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z811,Z4353,Z7261,Z811⟩,⟨(R Z1762 u106 106),(R Z5252 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2502,(R Z5774 u106 106),Z2502,Z2502⟩,⟨Z3339,Z6804,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3645,Z6944,(R u68 Z164 68)⟩,⟨(R Z1102 u30 30),(R Z4573 u106 106),Z7431,(R Z1102 u30 30)⟩,⟨Z1995,Z5397,Z1995,Z1995⟩,⟨(R u53 Z2732 53),Z6110,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3839,Z7062,(R u68 Z379 68)⟩,⟨(R u94 Z1325 94),(R Z5066 u87 87),Z7601,(R u94 Z1325 94)⟩,⟨Z2213,(R Z5522 u106 106),Z2213,Z2213⟩,⟨(R Z2909 u128 128),Z6406,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4228 u87 87),Z7176,(R u109 Z645 109)⟩,⟨(R u94 Z1531 94),Z5172,Z7809,(R u94 Z1531 94)⟩,⟨(R u14 Z2364 14),Z5678,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R u64 Z3065 64),Z6733,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z894,(R Z4381 u106 106),Z7285,Z894⟩,⟨(R u4 Z1822 4),(R (R Z5275 u87 87) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2582,Z5803,Z2582,Z2582⟩,⟨Z3430,Z6851,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3534,Z6888,(R u65 Z23 65)⟩,⟨(R Z964 u87 87),Z4416,Z7334,(R Z964 u87 87)⟩,⟨Z1871,Z5313,Z1871,Z1871⟩,⟨Z2649,Z5855,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z213 65),Z3710,Z6983,(R u65 Z213 65)⟩,⟨Z1152,Z4616,Z7468,Z1152⟩,⟨Z2068,Z5427,Z2068,Z2068⟩,⟨(R u53 Z2759 53),Z6202,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z469,Z3890,Z7090,Z469⟩,⟨Z1375,(R Z5092 u106 106),Z7670,Z1375⟩,⟨Z2241,(R Z5547 u106 106),Z2241,Z2241⟩,⟨(R u121 Z2937 121),Z6518,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4277,Z7200,(R u15 Z710 15)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5204 u87 87),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u64 Z2457 64),(R Z5718 u103 103),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3158,Z6761,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3569,Z6910,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4513 u103 103) u106 106),Z7380,(R u68 Z999 68)⟩,⟨Z1943,Z5334,Z1943,Z1943⟩,⟨Z2678,Z5986,Z2678,Z2678⟩⟩,⟨⟨Z281,Z3761,Z7016,Z281⟩,⟨Z1224,Z4677,Z7492,Z1224⟩,⟨(R u121 Z2123 121),(R Z5464 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2806,Z6266,Z2806,Z2806⟩⟩,⟨⟨(R Z545 u79 79),Z4154,Z7122,(R Z545 u79 79)⟩,⟨(R Z1419 u32 32),Z5113,Z7710,(R Z1419 u32 32)⟩,⟨Z2278,Z5574,Z2278,Z2278⟩,⟨(R u57 Z2956 57),Z6646,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4326 u103 103),Z7235,(R u15 Z728 15)⟩,⟨Z1718,(R (R Z5225 u87 87) u106 106),Z1718,Z1718⟩,⟨Z2476,(R Z5750 u103 103),Z2476,Z2476⟩,⟨(R u64 Z3278 64),Z6784,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3594,Z6929,(R u4 Z151 4)⟩,⟨(R u117 Z1058 117),(R Z4545 u103 103),Z7411,(R u117 Z1058 117)⟩,⟨Z1968,(R Z5369 u103 103),Z1968,Z1968⟩,⟨Z2710,Z6069,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z351 4),Z3801,Z7042,(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),Z4711,Z7572,(R u121 Z1280 121)⟩,⟨Z2162,Z5492,Z2162,Z2162⟩,⟨(R u64 Z2879 64),Z6338,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4200 u87 87),Z7154,(R u68 Z583 68)⟩,⟨(R Z1471 u30 30),(R Z5148 u106 106),Z7784,(R Z1471 u30 30)⟩,⟨(R u109 Z2336 109),(R Z5663 u106 106),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u121 Z3027 121),Z6716,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4357,Z7266,(R u65 Z845 65)⟩,⟨Z1770,(R Z5256 u87 87),Z1770,Z1770⟩,⟨(R Z2506 u128 128),(R Z5779 u106 106),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3353,Z6814,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3671,Z6953,(R u68 Z168 68)⟩,⟨(R u94 Z1113 94),(R Z4581 u106 106),Z7439,(R u94 Z1113 94)⟩,⟨Z2002,Z5401,Z2002,Z2002⟩,⟨(R u117 Z2738 117),Z6122,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3858,Z7066,(R u1 Z398 1)⟩,⟨Z1334,(R Z5070 u87 87),Z7621,Z1334⟩,⟨Z2217,Z5527,Z2217,Z2217⟩,⟨(R u57 Z2916 57),Z6430,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4234 u87 87),Z7181,(R u14 Z656 14)⟩,⟨(R u94 (R Z1551 u78 78) 94),Z5176,Z7819,(R u94 (R Z1551 u78 78) 94)⟩,⟨(R u14 Z2368 14),Z5691,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3072,Z6737,Z3072,Z3072⟩⟩,⟨⟨Z908,Z4386,Z7294,Z908⟩,⟨(R u4 Z1831 4),(R Z5282 u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2600,Z5808,Z2600,Z2600⟩,⟨Z3462,Z6859,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,Z6895,(R u65 Z27 65)⟩,⟨(R Z969 u87 87),(R Z4474 u106 106),Z7341,(R Z969 u87 87)⟩,⟨(R u117 Z1903 117),Z5318,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2662,Z5863,Z2662,Z2662⟩⟩,⟨⟨Z225,Z3716,Z6990,Z225⟩,⟨Z1185,Z4656,Z7472,Z1185⟩,⟨Z2073,(R Z5444 u106 106),Z2073,Z2073⟩,⟨(R u53 Z2763 53),Z6214,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3954,Z7098,(R (R Z491 u78 78) u106 106)⟩,⟨Z1384,Z5097,Z7676,Z1384⟩,⟨Z2247,Z5553,Z2247,Z2247⟩,⟨(R u121 Z2944 121),Z6593,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4289,Z7212,(R u15 Z714 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5210 u87 87),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2463,(R Z5733 u103 103),Z2463,Z2463⟩,⟨(R u94 Z3204 94),Z6767,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3575,Z6914,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4526 u103 103),Z7390,(R u68 Z1008 68)⟩,⟨Z1949,Z5338,Z1949,Z1949⟩,⟨Z2694,Z6006,Z2694,Z2694⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3776,Z7020,(R (R Z328 u79 79) u87 87)⟩,⟨Z1235,Z4685,Z7510,Z1235⟩,⟨Z2140,(R Z5469 u106 106),Z2140,Z2140⟩,⟨(R u53 Z2818 53),Z6278,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4169,Z7137,(R u4 Z554 4)⟩,⟨(R u96 Z1425 96),Z5131,Z7721,(R u96 Z1425 96)⟩,⟨(R Z2290 u106 106),Z5579,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2977 121),Z6662,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z758,Z4333,Z7242,Z758⟩,⟨Z1734,(R Z5230 u87 87),Z1734,Z1734⟩,⟨Z2485,(R Z5757 u106 106),Z2485,Z2485⟩,⟨(R u64 (R (R Z3289 u32 32) u63 63) 64),Z6788,(R u64 (R (R Z3289 u32 32) u63 63) 64),(R u64 (R (R Z3289 u32 32) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3620,Z6935,(R u4 Z156 4)⟩,⟨(R Z1070 u87 87),(R Z4561 u106 106),Z7420,(R Z1070 u87 87)⟩,⟨Z1973,(R Z5376 u106 106),Z1973,Z1973⟩,⟨Z2716,Z6078,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z365 68),Z3809,Z7049,(R u68 Z365 68)⟩,⟨Z1296,Z4721,Z7579,Z1296⟩,⟨Z2196,Z5497,Z2196,Z2196⟩,⟨Z2895,Z6354,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4210 u87 87) u103 103),Z7160,(R u68 Z590 68)⟩,⟨(R u94 Z1479 94),(R Z5153 u106 106),Z7789,(R u94 Z1479 94)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5668 u106 106),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u127 (R u121 Z3037 121) 127),Z6724,(R u127 (R u121 Z3037 121) 127),(R u127 (R u121 Z3037 121) 127)⟩⟩,⟨⟨Z859,Z4362,Z7274,Z859⟩,⟨Z1787,(R (R Z5264 u87 87) u103 103),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5784 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3372,Z6825,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3677,Z6964,(R u68 Z172 68)⟩,⟨(R u94 Z1119 94),Z4597,Z7453,(R u94 Z1119 94)⟩,⟨Z2033,Z5409,Z2033,Z2033⟩,⟨(R u117 Z2744 117),Z6146,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3866,Z7071,(R u65 Z422 65)⟩,⟨Z1346,Z5076,Z7638,Z1346⟩,⟨Z2222,(R (R Z5532 u103 103) u106 106),Z2222,Z2222⟩,⟨(R u57 Z2921 57),Z6450,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4241 u87 87),Z7185,(R u14 Z663 14)⟩,⟨(R u15 Z1567 15),Z5181,Z7824,(R u15 Z1567 15)⟩,⟨Z2388,Z5696,Z2388,Z2388⟩,⟨Z3092,Z6742,Z3092,Z3092⟩⟩,⟨⟨Z915,Z4396,Z7299,Z915⟩,⟨(R u4 Z1837 4),(R Z5294 u87 87),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2607,Z5814,Z2607,Z2607⟩,⟨Z3467,Z6867,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39305 ok39305)
