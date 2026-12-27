import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s37736 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 846773493613166640) (lf 90117)) (node (lf 1026913085091496068) (lf 1135019264605519877) (lf 999920073622405142) (lf 1026913085091496068)) (node (lf 52232104501263) (lf 138546787287086) (lf 52232104501263) (lf 52232104501263)) (node (lf 9224444023323630321834) (lf 1008919572671791182) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1384601) (lf 3424633) (lf 7969633027961332547596) (lf 1384601)) (node (lf 1450129) (lf 1135026961187028997) (lf 990910676015448096) (lf 1450129)) (node (lf 119311441748119) (lf 963869282075836468) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131061) (lf 8486511197877514797142) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013756563) (lf 8455946247) (lf 990899679556829196) (lf 12013756563)) (node (lf 1116994424494424216) (lf 1116991671687872540) (lf 990899682778054716) (lf 1116994424494424216)) (node (lf 138553499295962) (lf 119852807913526) (lf 138553499295962) (lf 138553499295962)) (node (lf 9335178535360133824700) (lf 1022435872064864268) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537051025421) (lf 119852807667717) (lf 6789122476433113088020) (lf 33537051025421)) (node (lf 127008023044291) (lf 1026943867054456860) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229092) (lf 1117010363385823290) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309861) (lf 1022439171270885398) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3277145) (lf 138003474743352) (lf 1335435)) (node (lf 126455045701766) (lf 1135020364117164037) (lf 990888685379911706) (lf 126455045701766)) (node (lf 1695949) (lf 125352782102574) (lf 1695949) (lf 1695949)) (node (lf 7449927759) (lf 9298140911126400680014) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476885643) (lf 3441023) (lf 5903633720499123699724) (lf 11476885643)) (node (lf 33538661720085) (lf 1117018059967332357) (lf 8191183121224739258404) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 8486484157588052852788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147495) (lf 1008926171754922074) (lf 8121147495) (lf 8121147495))) (node (node (lf 98966046916740) (lf 119855827861550) (lf 6124994650483552600078) (lf 98966046916740)) (node (lf 8389107741) (lf 113254932627484) (lf 999920078051590232) (lf 8389107741)) (node (lf 12913288357932669026390) (lf 1135026961187029046) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3293443) (lf 1022413881966198798) (lf 3293443) (lf 3293443))) (node (node (lf 14966595727) (lf 8926511158) (lf 6789194534027151147028) (lf 14966595727)) (node (lf 14564270279) (lf 98959939239982) (lf 14564270279) (lf 14564270279)) (node (lf 9076843046387410583718) (lf 1135032458745249850) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506479) (lf 1130494776672829472) (lf 3506479) (lf 3506479)))) (node (node (node (lf 188423) (lf 3391845) (lf 999902478013808700) (lf 188423)) (node (lf 11879653541) (lf 136347495596037) (lf 6789140497428692369440) (lf 11879653541)) (node (lf 5704933443) (lf 1116991671687888948) (lf 5704933443) (lf 5704933443)) (node (lf 974965) (lf 1008923970718318676) (lf 974965) (lf 974965))) (node (node (lf 927820697673220230) (lf 8925921308) (lf 6789122472035066576908) (lf 927820697673220230)) (node (lf 103915996881045) (lf 1135043454599921784) (lf 8191183122324250886182) (lf 103915996881045)) (node (lf 136903762043033) (lf 9298276004821570879540) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131065) (lf 9298276029010826690656) (lf 8121131065) (lf 8121131065))) (node (node (lf 2214797333) (lf 98964972453940) (lf 7305649321597894688782) (lf 2214797333)) (node (lf 13624713411) (lf 1135019264605519900) (lf 13624713411) (lf 13624713411)) (node (lf 6510288929) (lf 138546921832502) (lf 6510288929) (lf 6510288929)) (node (lf 3260685) (lf 1044959917650018318) (lf 3260685) (lf 3260685))) (node (node (lf 1297054836503805968) (lf 123151745236997) (lf 990910675210141716) (lf 1297054836503805968)) (node (lf 99739700883462732043010058) (lf 125351036895278) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638241481) (lf 1008918473160163404) (lf 15638241481) (lf 15638241481)) (node (lf 3424567) (lf 1022408385884373028) (lf 3424567) (lf 3424567)))) (node (node (node (lf 335897) (lf 3359083) (lf 138003475005528) (lf 335897)) (node (lf 4093943821) (lf 1026938371845161046) (lf 6936804522011184791584) (lf 4093943821)) (node (lf 12544308434414017740820) (lf 7896125296833490157620) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007219) (lf 1035953265466703956) (lf 2007219) (lf 2007219))) (node (node (lf 1319057) (lf 119855693643804) (lf 7969741114352389636108) (lf 1319057)) (node (lf 31339772813337) (lf 123151745138716) (lf 7969876242132420296752) (lf 31339772813337)) (node (lf 122610379350219) (lf 963882476215304246) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056315) (lf 1130481581190922252) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161576596) (lf 1026919680147488820) (lf 6789077440436839301140) (lf 7969822190145161576596)) (node (lf 8412634141899923931268) (lf 136347495596060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811043) (lf 1035941170838618170) (lf 811043) (lf 811043)) (node (lf 3293463) (lf 1044959918052671508) (lf 3293463) (lf 3293463))) (node (node (lf 11476983971) (lf 927853682350473292) (lf 7305658333195195957270) (lf 11476983971)) (node (lf 1495254455082893324) (lf 1117004865827602478) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 614443) (lf 8486511192379956658252) (lf 614443) (lf 614443)) (node (lf 3350935) (lf 1022418281623388198) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3490127) (lf 1130512369932877872) (lf 548875)) (node (lf 1368103) (lf 112159112544332) (lf 6789122479731647971354) (lf 1368103)) (node (lf 14966972619) (lf 1117010363385823278) (lf 14966972619) (lf 14966972619)) (node (lf 893029) (lf 1135020364117213262) (lf 893029) (lf 893029))) (node (node (lf 1138699) (lf 3187075) (lf 5903624713299868942348) (lf 1138699)) (node (lf 3557187619) (lf 119855828156506) (lf 1044956070567280672) (lf 3557187619)) (node (lf 135804250415303) (lf 1035926877187506228) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564565) (lf 9150611998930776129622) (lf 7852564565) (lf 7852564565))) (node (node (lf 29139004465171) (lf 3624255493) (lf 8191327223218675843084) (lf 29139004465171)) (node (lf 94905178115550791936065562) (lf 112155286749212) (lf 8191327249606954909756) (lf 94905178115550791936065562)) (node (lf 1826911) (lf 136347495596086) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 1022439170599796748) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 33537050976269) (lf 123154362794038) (lf 8191075026037589147668) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 123153758814236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1026940568519524410) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 1022407285701640218) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3391835) (lf 1022424880169648188) (lf 1597603)) (node (lf 3825541159) (lf 113258758389838) (lf 8191183115727181119514) (lf 3825541159)) (node (lf 1843407) (lf 1135043453861691438) (lf 1843407) (lf 1843407)) (node (lf 7449731119) (lf 9298167932724164952142) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946263563) (lf 3178881) (lf 8191029985643268849676) (lf 1946263563)) (node (lf 93091568025196665124454420) (lf 1135032459483644004) (lf 7969876235535350530084) (lf 93091568025196665124454420)) (node (lf 53332287348809) (lf 8412724202890844700724) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800663) (lf 1026940570264436826) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777027746147745798) (lf 126450682675205) (lf 5903651735997144842254) (lf 10256777027746147745798)) (node (lf 1548465) (lf 123151745237020) (lf 1548465) (lf 1548465)) (node (lf 123710025162959) (lf 1117015860944044086) (lf 123710025162959) (lf 123710025162959)) (node (lf 3482023) (lf 846754801915494414) (lf 3482023) (lf 3482023))) (node (node (lf 14966546583) (lf 112159246352442) (lf 8191147083631627206676) (lf 14966546583)) (node (lf 15638012101) (lf 981883680853491758) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738633) (lf 126452293746746) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244337) (lf 846764697520144416) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3539301) (lf 1022425980218163268) (lf 1237127)) (node (lf 15637815465) (lf 138547391594580) (lf 6494001599448057430048) (lf 15637815465)) (node (lf 14430134467) (lf 927840484519788596) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 117656200593492) (lf 974947) (lf 974947))) (node (node (lf 3288473615) (lf 9060171804) (lf 7969714092754625363980) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 138546921832453) (lf 8191237165519779430438) (lf 9002839869819446395028)) (node (lf 1008925627905540248) (lf 113254932627510) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66527500640313) (lf 9298194966416557129828) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972959257) (lf 918833289090400308) (lf 990895281644470286) (lf 5972959257)) (node (lf 8338874188302428700867) (lf 981897974504865820) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212065) (lf 981896874993221690) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260687) (lf 1022407285298987028) (lf 3260687) (lf 3260687))) (node (node (lf 1297089471455625232) (lf 125353386082362) (lf 8560289130689348747284) (lf 1297089471455625232)) (node (lf 13758980235) (lf 113254932627502) (lf 13758980235) (lf 13758980235)) (node (lf 16712016073) (lf 112158642438220) (lf 16712016073) (lf 16712016073)) (node (lf 3178809) (lf 846766896543399972) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1106053) (lf 3506539) (lf 1044953867785887832) (lf 1106053)) (node (lf 11068532865973654683660) (lf 1135024762163740677) (lf 7231970441589584003104) (lf 11068532865973654683660)) (node (lf 52232775721031) (lf 8486421107193269551156) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 1117019159478976596) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 125353251864604) (lf 7969786150348663422988) (lf 1812111379)) (node (lf 66524279119913) (lf 138546786975772) (lf 8191327243009885143088) (lf 66524279119913)) (node (lf 122610245066955) (lf 1117004865827602486) (lf 122610245066955) (lf 122610245066955)) (node (lf 1007675) (lf 1022401787203895308) (lf 1007675) (lf 1007675))) (node (node (lf 50031738724379) (lf 1135006071070359604) (lf 5903651739295679725588) (lf 50031738724379)) (node (lf 1630279) (lf 1008923970718318620) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 117653516222522) (lf 1859747) (lf 1859747)) (node (lf 3375389) (lf 1130494776001740822) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 981896874993221637) (lf 7969822184643240591382) (lf 1351717)) (node (lf 13758980237) (lf 963883575726948398) (lf 13758980237) (lf 13758980237)) (node (lf 2056429) (lf 8486529206778466173004) (lf 2056429) (lf 2056429)) (node (lf 3293509) (lf 1130506871703568422) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 846777891659677752) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 113258623828046) (lf 8191075029336124031002) (lf 88858040197222780681601030)) (node (lf 13893165199) (lf 1117012562409111598) (lf 13893165199) (lf 13893165199)) (node (lf 1941733) (lf 8412679181188222074958) (lf 1941733) (lf 1941733))) (node (node (lf 5033287691) (lf 3416479) (lf 6789068428839538032652) (lf 5033287691)) (node (lf 3959840787) (lf 1035951066443415557) (lf 7231871364596804927524) (lf 3959840787)) (node (lf 135804653068487) (lf 8043744285419708792884) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712114405) (lf 9298194958719975735382) (lf 16712114405) (lf 16712114405))) (node (node (lf 46732801187861) (lf 8925954094) (lf 8560289126291302236172) (lf 46732801187861)) (node (lf 33539064504349) (lf 119852807667740) (lf 8191246189211708604484) (lf 33539064504349)) (node (lf 53332690001999) (lf 1008923970718318646) (lf 53332690001999) (lf 53332690001999)) (node (lf 8389599329) (lf 1130484879860072462) (lf 8389599329) (lf 8389599329))) (node (node (lf 10478020867438799912972) (lf 126450682740741) (lf 7969732111551181389844) (lf 10478020867438799912972)) (node (lf 4899528773) (lf 125352782102556) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 119855223881786) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440941) (lf 1022424877887946778) (lf 3440941) (lf 3440941)))) (node (node (node (lf 172037) (lf 3539291) (lf 1130512370738184252) (lf 172037)) (node (lf 7046766629) (lf 119852807913479) (lf 8191246166121964421146) (lf 7046766629)) (node (lf 1843405) (lf 918833285130797108) (lf 1843405) (lf 1843405)) (node (lf 1958121) (lf 9298185947122674466894) (lf 1958121) (lf 1958121))) (node (node (lf 79174300680324) (lf 8925921287) (lf 6789095450437302304780) (lf 79174300680324)) (node (lf 101716973740181) (lf 1135033558256893957) (lf 990910676283883556) (lf 101716973740181)) (node (lf 66526426865689) (lf 1008905281033994292) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986667575) (lf 1117012562812010586) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429659287) (lf 138547391594542) (lf 6493974567954688507918) (lf 14429659287)) (node (lf 1450145) (lf 138546787074076) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 1117018059967332406) (lf 14967070935) (lf 14967070935)) (node (lf 3178761) (lf 1130511268139532302) (lf 3178761) (lf 3178761))) (node (node (lf 1237135) (lf 5637619717) (lf 8191183112428646236180) (lf 1237135)) (node (lf 1663051) (lf 98964502642734) (lf 1663051) (lf 1663051)) (node (lf 13282196222757233557544) (lf 927853679062138956) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3375413) (lf 1022425977802244128) (lf 3375413) (lf 3375413)))) (node (node (node (lf 204807) (lf 3457383) (lf 1022439174357893188) (lf 204807)) (node (lf 483371) (lf 8456404999) (lf 990883188224344096) (lf 483371)) (node (lf 48933972369477) (lf 1008905279020417076) (lf 48933972369477) (lf 48933972369477)) (node (lf 811091) (lf 1117012562409111636) (lf 811091) (lf 811091))) (node (node (lf 10035244966473436872716) (lf 113254932381701) (lf 6125057699778824273932) (lf 10035244966473436872716)) (node (lf 31339772796951) (lf 98959536537628) (lf 999920074696146982) (lf 31339772796951)) (node (lf 1117015867454455960) (lf 123151745237046) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641107641) (lf 1135032458879664228) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416393367) (lf 98961684070407) (lf 7969885230639977381902) (lf 12416393367)) (node (lf 55531042054213) (lf 1117005965339246620) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961569) (lf 1117004865827602490) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195157) (lf 1022420479438716948) (lf 3195157) (lf 3195157))) (node (node (lf 1843361) (lf 136348368306234) (lf 6493974572352735019030) (lf 1843361)) (node (lf 14698504387) (lf 123151745237038) (lf 14698504387) (lf 14698504387)) (node (lf 1007725) (lf 9150548943038434689100) (lf 1007725) (lf 1007725)) (node (lf 3309881) (lf 1130511269615927332) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646727) (lf 3359091) (lf 127558584336488) (lf 1646727)) (node (lf 11142328842871013457958) (lf 1008926169741606917) (lf 8560136014899087638560) (lf 11142328842871013457958)) (node (lf 52232641470487) (lf 927840484922605620) (lf 52232641470487) (lf 52232641470487)) (node (lf 1859795) (lf 136347898544212) (lf 1859795) (lf 1859795))) (node (node (lf 5570224147) (lf 136347495137285) (lf 7969822179145682452492) (lf 5570224147)) (node (lf 11511308765289616048152) (lf 918833285130780700) (lf 990899682509619256) (lf 11511308765289616048152)) (node (lf 9224362949183415074970) (lf 963883575726948406) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020088513050675347516) (lf 1130494775330652172) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698111123) (lf 98964502642695) (lf 6936669407425293664276) (lf 14698111123)) (node (lf 56630687948871) (lf 1135024762163740700) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 126450682986554) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178785) (lf 1022420479572934678) (lf 3178785) (lf 3178785))) (node (node (lf 6778331173) (lf 1008918475777507404) (lf 990895282181341206) (lf 6778331173)) (node (lf 13758931085) (lf 1135020364117164078) (lf 13758931085) (lf 13758931085)) (node (lf 2056431) (lf 9150621000632472748108) (lf 2056431) (lf 2056431)) (node (lf 3227975) (lf 1022435873809694758) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1130512370469748792) (lf 1204359)) (node (lf 92370185240710) (lf 1008919575289135182) (lf 7969741122048971030554) (lf 92370185240710)) (node (lf 122609439662223) (lf 1135030259721961518) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906676941) (lf 8265123242996786741326) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624254603) (lf 3539325) (lf 990873291277369356) (lf 13624254603)) (node (lf 1482805) (lf 123154228822112) (lf 8560036937906308562980) (lf 1482805)) (node (lf 8191327264458147414166) (lf 9298122882434240004148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547829) (lf 1135024762298269782) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980840616371656237060) (lf 117653515911173) (lf 7969660050658608447502) (lf 83418980840616371656237060)) (node (lf 68723570860061) (lf 136347495350300) (lf 990910678565584966) (lf 68723570860061)) (node (lf 69825364451415) (lf 1135024762163740726) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 1130491476929937422) (lf 3162371) (lf 3162371))) (node (node (lf 10805764239) (lf 136348502523958) (lf 7231871355800711905300) (lf 10805764239)) (node (lf 7047028805) (lf 1135043453861691420) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 1135030259721961530) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359023) (lf 1130525562596212762) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1220741) (lf 3375457) (lf 120958896332860) (lf 1220741)) (node (lf 11342766245) (lf 125353251864660) (lf 999920073890840602) (lf 11342766245)) (node (lf 1008919579920498832) (lf 981883680853508148) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 15906709681) (lf 9298276019115222040654) (lf 15906709681) (lf 15906709681))) (node (node (lf 43433863553039) (lf 98959536390149) (lf 8191048000041778364428) (lf 43433863553039)) (node (lf 103916265447573) (lf 126452763705446) (lf 7969786164642314584102) (lf 103916265447573)) (node (lf 123709622509769) (lf 1026919679543509044) (lf 123709622509769) (lf 123709622509769)) (node (lf 136356019618006) (lf 9298185957018279116896) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1677910037) (lf 9060728878) (lf 8191075022739054264334) (lf 1677910037)) (node (lf 12416589985) (lf 1008918473160097820) (lf 12416589985) (lf 12416589985)) (node (lf 1843297) (lf 1135033558256894006) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 124809334865934) (lf 3293449) (lf 3293449))) (node (node (lf 999887088542466190) (lf 117656804573242) (lf 8191201126827155750932) (lf 999887088542466190)) (node (lf 5167996939) (lf 5637586990) (lf 5167996939) (lf 5167996939)) (node (lf 15638257865) (lf 9298086866831360507980) (lf 15638257865) (lf 15638257865)) (node (lf 3506485) (lf 138003474546720) (lf 3506485) (lf 3506485)))) (node (node (node (lf 598021) (lf 3228009) (lf 1022439174492110918) (lf 598021)) (node (lf 2885984269) (lf 1008923970718318597) (lf 7231916398394055458848) (lf 2885984269)) (node (lf 12544308436063486623812) (lf 1135006070465839156) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023669) (lf 1035951066443415636) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 8926167068) (lf 990882087370522636) (lf 10805715085)) (node (lf 11437512781245968695318) (lf 113254932529180) (lf 8560118009296671146032) (lf 11437512781245968695318)) (node (lf 12765696389844702937114) (lf 138546787074102) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1121531563521802424) (lf 1135043453995942008) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563877013) (lf 981883683873701940) (lf 999920073085534222) (lf 14563877013)) (node (lf 97926681115941660810297348) (lf 119852807913500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 963883575726948410) (lf 1859683) (lf 1859683)) (node (lf 3162391) (lf 1022435872601735188) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 138547525812282) (lf 990879889018322966) (lf 2617548835)) (node (lf 42336231399437) (lf 138546787074094) (lf 42336231399437) (lf 42336231399437)) (node (lf 909387) (lf 9150566957436944203852) (lf 909387) (lf 909387)) (node (lf 3440955) (lf 124809335046180) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646725) (lf 3506547) (lf 6051171644292049518604) (lf 1646725)) (node (lf 3288719401) (lf 1026940570868416602) (lf 8560172043696106668064) (lf 3288719401)) (node (lf 103367511432038939215151126) (lf 8412643138097551884340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 9150566962934502342742) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 138547391594524) (lf 7969840193544191967244) (lf 14161191059)) (node (lf 136901614280873) (lf 981883680853491740) (lf 8191327247407931654200) (lf 136901614280873)) (node (lf 139103053766861) (lf 1117005965339246646) (lf 139103053766861) (lf 139103053766861)) (node (lf 1139548161054703836) (lf 1022420478901846028) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18143888236557) (lf 112159112134710) (lf 8559982885914686996500) (lf 18143888236557)) (node (lf 98531217821735768226848774) (lf 1035947767908483100) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307766132933) (lf 981902372551442490) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293473) (lf 1130512368188047382) (lf 3293473) (lf 3293473))) (node (node (lf 99517145063587) (lf 1035940073407561804) (lf 990900779739562006) (lf 99517145063587)) (node (lf 8707854107422429315212) (lf 123151745450030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859755) (lf 1117004866230616140) (lf 1859755) (lf 1859755)) (node (lf 3244363) (lf 1130525563401519142) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155655) (lf 3359055) (lf 1130506872374657072) (lf 155655)) (node (lf 8412526037914533249156) (lf 1135019265209892940) (lf 1044956069896192022) (lf 8412526037914533249156)) (node (lf 12322920488879339946054) (lf 8456405038) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1941613) (lf 1026933971449708622) (lf 1941613) (lf 1941613))) (node (node (lf 1646745) (lf 3449251) (lf 990869992742436876) (lf 1646745)) (node (lf 1466419) (lf 1135026961791287386) (lf 8191327234213792120864) (lf 1466419)) (node (lf 122610110881991) (lf 981883680853753908) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566565) (lf 9298167937122211463254) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 9060728860) (lf 8191237151226128269324) (lf 14161240211)) (node (lf 11585104750433446281258) (lf 1135006070465789980) (lf 7969885255928744820796) (lf 11585104750433446281258)) (node (lf 1135030266232520908) (lf 123151745450038) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8523800687) (lf 120955675107340) (lf 8523800687) (lf 8523800687))) (node (node (lf 18143888187405) (lf 119855827861558) (lf 6936696429023057936404) (lf 18143888187405)) (node (lf 127008023109831) (lf 1035951066443415580) (lf 127008023109831) (lf 127008023109831)) (node (lf 8707908163813707907236) (lf 1135024762163740730) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326245) (lf 1130525562327777302) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3293529) (lf 1130525564609478712) (lf 1597579)) (node (lf 1384489) (lf 1135020364721520718) (lf 6936804518712649908250) (lf 1384489)) (node (lf 13893214353) (lf 1117019159478976558) (lf 13893214353) (lf 13893214353)) (node (lf 7449927727) (lf 981897976920883278) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624369291) (lf 3473791) (lf 6051207673089068548108) (lf 13624369291)) (node (lf 93091568025198314593337380) (lf 1117018059967332359) (lf 7231970443788607258660) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 9150566944242804670516) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 8486529214475047567450) (lf 8121147479) (lf 8121147479))) (node (node (lf 98966248267908) (lf 123154362794030) (lf 7305586271203111387150) (lf 98966248267908)) (node (lf 16980091061) (lf 5637619740) (lf 8560289168072744091736) (lf 16980091061)) (node (lf 123710025195735) (lf 119855223881782) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326211) (lf 1130500273023090702) (lf 3326211) (lf 3326211))) (node (node (lf 1826977) (lf 9060728886) (lf 6936768486617095995412) (lf 1826977)) (node (lf 15638012103) (lf 927840484519739438) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 125352782102586) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522863) (lf 1022413883174158368) (lf 3522863) (lf 3522863)))) (node (node (node (lf 319495) (lf 3424613) (lf 1130525564877914172) (lf 319495)) (node (lf 12416524453) (lf 136348368306260) (lf 6936714450018637217824) (lf 12416524453)) (node (lf 5704933395) (lf 1135006070465806388) (lf 5704933395) (lf 5704933395)) (node (lf 958563) (lf 1026938369496236116) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 9060139036) (lf 6936696424625011425292) (lf 1187857)) (node (lf 6936804533563976614036) (lf 136347898544133) (lf 8560118003799113007142) (lf 6936804533563976614036)) (node (lf 136904298930377) (lf 1116991672091082804) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121032793) (lf 1117015861346893920) (lf 8121032793) (lf 8121032793))) (node (node (lf 3825410069) (lf 98965106671668) (lf 7969786151448175050766) (lf 3825410069)) (node (lf 14161584323) (lf 112158642372636) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 927853678659469370) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162383) (lf 1022399588717477908) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164750401552) (lf 123154228576314) (lf 8191327227616722354196) (lf 10625756950164750401552)) (node (lf 13893214411) (lf 136347495350318) (lf 13893214411) (lf 13893214411)) (node (lf 15638241449) (lf 1026932871938080844) (lf 15638241449) (lf 15638241449)) (node (lf 3473719) (lf 747687706351681572) (lf 3473719) (lf 3473719)))) (node (node (node (lf 598041) (lf 3391851) (lf 999917871176597592) (lf 598041)) (node (lf 7315169293) (lf 1035945571099918422) (lf 7969822190140798730272) (lf 7315169293)) (node (lf 12544308436063486509076) (lf 8043699249423435006004) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056439) (lf 1117018059967332436) (lf 2056439) (lf 2056439))) (node (node (lf 1450129) (lf 123151744991237) (lf 990883186882166796) (lf 1450129)) (node (lf 66524279136309) (lf 125351036829724) (lf 8560172052492199690288) (lf 66524279136309)) (node (lf 122610379350171) (lf 981896874993221686) (lf 122610379350171) (lf 122610379350171)) (node (lf 1024123) (lf 666609717308719116) (lf 1024123) (lf 1024123))) (node (node (lf 1269787) (lf 1035926879268028468) (lf 7969669061156398088212) (lf 1269787)) (node (lf 1026930679425286276) (lf 138546787287068) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876195) (lf 1117005965339246650) (lf 1876195) (lf 1876195)) (node (lf 3326231) (lf 1022405086409916438) (lf 3326231) (lf 3326231))) (node (node (lf 12013854883) (lf 112155823800325) (lf 8191102048734865047574) (lf 12013854883)) (node (lf 12249124496039062568972) (lf 1135019264605519918) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 109412288176133264657432618) (lf 9150593979034708475980) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3547567) (lf 1130504672680280102) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 124809335144496) (lf 286739)) (node (lf 30239724216359) (lf 112158642372615) (lf 6936696432321592819738) (lf 30239724216359)) (node (lf 13893197967) (lf 1135024762163740718) (lf 13893197967) (lf 13893197967)) (node (lf 8389501005) (lf 113258154065998) (lf 8389501005) (lf 8389501005))) (node (node (lf 1006739467) (lf 3219847) (lf 6051198665889813790732) (lf 1006739467)) (node (lf 3959873587) (lf 1026943867054456837) (lf 8560289137286418513952) (lf 3959873587)) (node (lf 119311441649815) (lf 1116991671688134708) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 9298185951520720978006) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190509587) (lf 8925921326) (lf 8560262104693537964044) (lf 46731190509587)) (node (lf 11585104749883086422042) (lf 113254932594716) (lf 999920076172542012) (lf 11585104749883086422042)) (node (lf 53332690034775) (lf 138546787287094) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523849849) (lf 1130525561656688652) (lf 8523849849) (lf 8523849849))) (node (node (lf 10478020867438799962132) (lf 125351036895237) (lf 8560009907512451268628) (lf 10478020867438799962132)) (node (lf 8486466157489772093574) (lf 1035953265466703900) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 1035947767908483130) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260711) (lf 1022413882771505178) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 1130511271226540092) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 117653516222469) (lf 7969840201240773361690) (lf 7046766631)) (node (lf 15101190289) (lf 136347898544174) (lf 15101190289) (lf 15101190289)) (node (lf 1958119) (lf 1008919574685155406) (lf 1958119) (lf 1958119))) (node (node (lf 1946296333) (lf 3244417) (lf 5903651734897633214476) (lf 1946296333)) (node (lf 93091568025198314593222676) (lf 125353252077668) (lf 990899681167441956) (lf 93091568025198314593222676)) (node (lf 66526963769431) (lf 8486511179185817124916) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800631) (lf 9298194960918998990938) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546404981246148614) (lf 136347495284741) (lf 6789095451536813932558) (lf 84023517546404981246148614)) (node (lf 1548449) (lf 125351036928028) (lf 1548449) (lf 1548449)) (node (lf 15101321431) (lf 1135030259721961526) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 1022420479036063758) (lf 3514795) (lf 3514795))) (node (node (lf 1269903) (lf 113254932627461) (lf 6936804515414115024916) (lf 1269903)) (node (lf 1777865) (lf 1008905279020367918) (lf 1777865) (lf 1777865)) (node (lf 13282128667113555558440) (lf 1135043453861691450) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260721) (lf 1022420480244023328) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1368199) (lf 3359079) (lf 1022435875822960708) (lf 1368199)) (node (lf 15637881001) (lf 138547525812308) (lf 6789149504627947126816) (lf 15637881001)) (node (lf 14430134419) (lf 98961684119604) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 1008926169741606996) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 112155286536197) (lf 990879888347234316) (lf 2214731789)) (node (lf 9002857884217955877012) (lf 138547391611004) (lf 8191246172719034187814) (lf 9002857884217955877012)) (node (lf 1117015867454570648) (lf 5637619766) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 113643491687329514818043960) (lf 1035953267077333092) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5973155865) (lf 927840488210939956) (lf 8191201123528620867598) (lf 5973155865)) (node (lf 1613893) (lf 1008919572671741980) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 1008918473160097850) (lf 15101321433) (lf 15101321433)) (node (lf 3293455) (lf 1022408384810631188) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164750401552) (lf 126452763508794) (lf 5903651740395191353366) (lf 10625756950164750401552)) (node (lf 13893198019) (lf 5637619758) (lf 13893198019) (lf 13893198019)) (node (lf 16712016041) (lf 8043744298613848326220) (lf 16712016041) (lf 16712016041)) (node (lf 3211577) (lf 1022420480512458788) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1187975) (lf 3539307) (lf 1044959922616074328) (lf 1187975)) (node (lf 26941189349391) (lf 1135024762768031830) (lf 7969840204539308245024) (lf 26941189349391)) (node (lf 52232775720983) (lf 9150503893848021368884) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056419) (lf 1135033558256894036) (lf 2056419) (lf 2056419))) (node (node (lf 3422724115) (lf 125353386082332) (lf 990888684440387596) (lf 3422724115)) (node (lf 66524279119897) (lf 8456093724) (lf 999920075367235632) (lf 66524279119897)) (node (lf 9224371956933029675210) (lf 1135019264605519926) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072827) (lf 1022405085738827788) (lf 2072827) (lf 2072827))) (node (node (lf 50031738707987) (lf 1135006071204577332) (lf 6125012668180596998164) (lf 50031738707987)) (node (lf 47834058006599) (lf 1026938369496236060) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 119852807913530) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 1130500273559961622) (lf 3391773) (lf 3391773))) (node (node (lf 3557072931) (lf 981896877879017548) (lf 8191183113528157863958) (lf 3557072931)) (node (lf 121509793849485) (lf 981897974504865838) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941707) (lf 9150611993433217990732) (lf 1941707) (lf 1941707)) (node (lf 3342661) (lf 1022424878693253158) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1022420481854636088) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 963883575726948357) (lf 8560009910810986151962) (lf 88859811084653856798556166)) (node (lf 14966972559) (lf 1135026961187029038) (lf 14966972559) (lf 14966972559)) (node (lf 2072813) (lf 9150548944137946316878) (lf 2072813) (lf 2072813))) (node (node (lf 9597722763) (lf 3441021) (lf 6936642381429482881036) (lf 9597722763)) (node (lf 12148170915) (lf 1035951068658057312) (lf 7305658340891777351716) (lf 12148170915)) (node (lf 122609976533143) (lf 8265105214304626065460) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 1035945570495938646) (lf 16712114357) (lf 16712114357))) (node (node (lf 83417800140907063963435012) (lf 112159112134702) (lf 5903624714399380570126) (lf 83417800140907063963435012)) (node (lf 68723570860085) (lf 123151745204252) (lf 990910678431367236) (lf 68723570860085)) (node (lf 69825498701911) (lf 1026938369496236086) (lf 69825498701911) (lf 69825498701911)) (node (lf 211114689265784) (lf 1022399588314824718) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 10805797015) (lf 126452763508790) (lf 990882087907393556) (lf 10805797015)) (node (lf 5973286983) (lf 1117019159478976540) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777095) (lf 1026943867054456890) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457325) (lf 1022435873004388378) (lf 3457325) (lf 3457325)))) (node (node (node (lf 303109) (lf 3162463) (lf 972880880249536572) (lf 303109)) (node (lf 3825606697) (lf 123151745449989) (lf 990910675612794906) (lf 3825606697)) (node (lf 1679505) (lf 927840484519755828) (lf 1679505) (lf 1679505)) (node (lf 16040927409) (lf 1026933973194670158) (lf 16040927409) (lf 16040927409))) (node (node (lf 918813498284261508) (lf 138547525812229) (lf 6936669403027247153164) (lf 918813498284261508)) (node (lf 103915996995749) (lf 1135033558861054054) (lf 8191327236412815376420) (lf 103915996995749)) (node (lf 103971162662587912732344344) (lf 8486529193584326639668) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130791) (lf 1135026961321525338) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 138547525812270) (lf 6789122473134578204686) (lf 14429642899)) (node (lf 12685090993) (lf 8456192028) (lf 12685090993) (lf 12685090993)) (node (lf 14967070927) (lf 1135032458745249846) (lf 14967070927) (lf 14967070927)) (node (lf 3211529) (lf 1022425976594284558) (lf 3211529) (lf 3211529))) (node (node (lf 14966513807) (lf 8926167098) (lf 7231970434992514236436) (lf 14966513807)) (node (lf 5302231115) (lf 3892756526) (lf 5302231115) (lf 5302231115)) (node (lf 15638257893) (lf 7896134317226884448332) (lf 15638257893) (lf 15638257893)) (node (lf 3391797) (lf 1022435873407041568) (lf 3391797) (lf 3391797)))) (node (node (node (lf 139269) (lf 3539303) (lf 1044959921273897028) (lf 139269)) (node (lf 3959808043) (lf 9060728916) (lf 8191102054232423186464) (lf 3959808043)) (node (lf 48933972369429) (lf 1026919677798334516) (lf 48933972369429) (lf 48933972369429)) (node (lf 811059) (lf 1135026961187029076) (lf 811059) (lf 811059))) (node (node (lf 9731956877) (lf 113258623778844) (lf 7231862344203410636812) (lf 9731956877)) (node (lf 31339772698647) (lf 3624255516) (lf 1044956070969933862) (lf 31339772698647)) (node (lf 1794139) (lf 125351036928054) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 9298276032309361573990) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563877015) (lf 98965106884660) (lf 8560181040999756775438) (lf 14563877015)) (node (lf 55531042086981) (lf 1135020364117164060) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304993) (lf 1135019264605519930) (lf 15101304993) (lf 15101304993)) (node (lf 3277077) (lf 1130506870495608852) (lf 3277077) (lf 3277077))) (node (node (lf 15100813465) (lf 136348502523962) (lf 6789122477532624715798) (lf 15100813465)) (node (lf 14698504331) (lf 125351036928046) (lf 14698504331) (lf 14698504331)) (node (lf 893003) (lf 9298122895628379537484) (lf 893003) (lf 893003)) (node (lf 3326265) (lf 1022425978070679588) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1187973) (lf 3391859) (lf 1044957166320771166) (lf 1187973)) (node (lf 11142328842871013457934) (lf 1008926172358901850) (lf 7305793446681575456800) (lf 11142328842871013457934)) (node (lf 47834326425623) (lf 7896134304032744914996) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859763) (lf 138546921832532) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 136347495137287) (lf 990893082486964236) (lf 10134659219)) (node (lf 12416622761) (lf 927840484519739420) (lf 8191237175415384080440) (lf 12416622761)) (node (lf 9224371956382669815962) (lf 981897974504865846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527037) (lf 1022413881831981068) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111115) (lf 98965107228724) (lf 7969687075554907602964) (lf 14698111115)) (node (lf 98530627489893313900199942) (lf 117656200593436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 136347495596090) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211553) (lf 1130506870629826582) (lf 3211553) (lf 3211553))) (node (node (lf 55528894308389) (lf 1026932871938015237) (lf 8191201127926667378710) (lf 55528894308389)) (node (lf 14832738445) (lf 113258154016814) (lf 14832738445) (lf 14832738445)) (node (lf 1958091) (lf 9298194953222417596492) (lf 1958091) (lf 1958091)) (node (lf 3260743) (lf 124809335062566) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 972878681226281016) (lf 1335431)) (node (lf 1035920284480454790) (lf 1026933971449659397) (lf 990883187821690906) (lf 1035920284480454790)) (node (lf 8781650092016033906830) (lf 123153758814254) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484301) (lf 8412697195586731589710) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403045515) (lf 3359103) (lf 8191020978444014092300) (lf 10403045515)) (node (lf 33538930286629) (lf 123154363039840) (lf 7231916400593078714404) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 963869284760207412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982748852) (lf 8412724223781565628506) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 810731505810817156) (lf 117656804573230) (lf 990873291411587086) (lf 810731505810817156)) (node (lf 4094074909) (lf 138546787041308) (lf 8560262136579375169606) (lf 4094074909)) (node (lf 69825364451407) (lf 117656200593462) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195139) (lf 1022407284896333838) (lf 3195139) (lf 3195139))) (node (node (lf 1319063) (lf 138546787041285) (lf 990883187419037716) (lf 1319063)) (node (lf 7047159881) (lf 136347898544156) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394310) (lf 123153758814266) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408175) (lf 1022407286104293408) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1351813) (lf 3490145) (lf 124809335242812) (lf 1351813)) (node (lf 11879653543) (lf 125353386082388) (lf 1044956070164627482) (lf 11879653543)) (node (lf 1728595) (lf 1008905279020384308) (lf 1728595) (lf 1728595)) (node (lf 1941681) (lf 1117005965742243918) (lf 1941681) (lf 1941681))) (node (node (lf 9961448974183116652550) (lf 98964972404764) (lf 8559982881516640485388) (lf 9961448974183116652550)) (node (lf 134702859493557) (lf 126452897923174) (lf 8191147093527231856678) (lf 134702859493557)) (node (lf 136904298930391) (lf 9150620987438333214772) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 1026943868799320160) (lf 2039929) (lf 2039929))) (node (node (lf 2214797335) (lf 98964972421172) (lf 8560009904213916385294) (lf 2214797335)) (node (lf 103366442483872) (lf 1026932871938015260) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510338137) (lf 126452293746742) (lf 6510338137) (lf 6510338137)) (node (lf 3326217) (lf 138003474399246) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 119852807700485) (lf 990899680093700116) (lf 1318945)) (node (lf 6107553867) (lf 117653515976750) (lf 6107553867) (lf 6107553867)) (node (lf 15638257833) (lf 927853681880711244) (lf 15638257833) (lf 15638257833)) (node (lf 3522869) (lf 1022439171941974048) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204817) (lf 3260777) (lf 1044959921408114758) (lf 204817)) (node (lf 4094042149) (lf 1008923973335646294) (lf 7969786161343779700768) (lf 4094042149)) (node (lf 12544182333624451366932) (lf 98964502691892) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056437) (lf 1117015860944044116) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 9060384796) (lf 8191093036038052151308) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 5637521436) (lf 990895283926171696) (lf 11437512780695877238806)) (node (lf 12765696388194831515674) (lf 8456192054) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9187586568371679461560) (lf 138001326563388) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12416458905) (lf 1008905281503756340) (lf 1044956069359321102) (lf 12416458905)) (node (lf 97926681115943860034904068) (lf 123151745450012) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 827491) (lf 981897974504865850) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 124809334915092) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 8456192005) (lf 8191075027137100775446) (lf 11208532131)) (node (lf 1495254455082893380) (lf 8456192046) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 909355) (lf 9298140910026889052236) (lf 909355) (lf 909355)) (node (lf 3473723) (lf 1130525563267301412) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253521) (lf 3539315) (lf 6493893502061884063756) (lf 1253521)) (node (lf 3288719377) (lf 1035947767908483077) (lf 990900780410650656) (lf 3288719377)) (node (lf 103367511405016791359471638) (lf 9150512901047276126260) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389599349) (lf 9298140915524447191126) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 138547525812252) (lf 990895281510252556) (lf 10403111059)) (node (lf 136901614280857) (lf 1008905279020367900) (lf 999920075904106552) (lf 136901614280857)) (node (lf 139103322218701) (lf 1135020364117164086) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548161054703804) (lf 1022424876948422668) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537319477275) (lf 113254932594693) (lf 6051252713483388846100) (lf 33537319477275)) (node (lf 98531217821735768159698950) (lf 1117012562409111580) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134705812644005) (lf 1008923970718318650) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326241) (lf 1022435872735952918) (lf 3326241) (lf 3326241))) (node (node (lf 125906229436579) (lf 1117004865827602437) (lf 8191246163922941165590) (lf 125906229436579)) (node (lf 1695823) (lf 125351037141038) (lf 1695823) (lf 1695823)) (node (lf 2056395) (lf 1135019264740130892) (lf 2056395) (lf 2056395)) (node (lf 3375437) (lf 1044959919260631078) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155659) (lf 3440975) (lf 1022424879364341808) (lf 155659)) (node (lf 1026919682161262724) (lf 1135019265344110668) (lf 6125039693076896153626) (lf 1026919682161262724)) (node (lf 12322920488879339945998) (lf 981902372551442478) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389501029) (lf 1035941170838667342) (lf 8389501029) (lf 8389501029))) (node (node (lf 1646761) (lf 3506553) (lf 5534689831825006821388) (lf 1646761)) (node (lf 3691421747) (lf 1135026961925505114) (lf 8560262115688654241824) (lf 3691421747)) (node (lf 135804653084887) (lf 1008905279020630068) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566549) (lf 1008923972731666518) (lf 8389566549) (lf 8389566549))) (node (node (lf 7748434236364146507923) (lf 98964972404782) (lf 990900779068473356) (lf 7748434236364146507923)) (node (lf 11585104750433446281242) (lf 98964502642716) (lf 8191246184813662093372) (lf 11585104750433446281242)) (node (lf 138553297944780) (lf 125351037141046) (lf 138553297944780) (lf 138553297944780)) (node (lf 8523735135) (lf 124809334849548) (lf 8523735135) (lf 8523735135))) (node (node (lf 33537319477269) (lf 123151745204229) (lf 7969714097152671875092) (lf 33537319477269)) (node (lf 7896134315035445444742) (lf 1117015860944044060) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003056068993060733092) (lf 117656200593466) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162407) (lf 1044959918186889238) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3342681) (lf 1044959920468590648) (lf 1335443)) (node (lf 2751782949) (lf 1135020364855738446) (lf 7969822186842263846938) (lf 2751782949)) (node (lf 15101190345) (lf 1135033558256893998) (lf 15101190345) (lf 15101190345)) (node (lf 8523735119) (lf 8412724217184495861838) (lf 8523735119) (lf 8523735119))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7969669056758351577100) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 1135032458745249797) (lf 990895283120865316) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 9298140896832749518900) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 9150612001129799385178) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 125353251864622) (lf 990874390923231246) (lf 1237015)) (node (lf 16912982196) (lf 117653516009500) (lf 1044957174105440350) (lf 16912982196)) (node (lf 123710025195727) (lf 1026943867054456886) (lf 123710025195727) (lf 123710025195727)) (node (lf 3416479) (lf 1022418280012775438) (lf 3416479) (lf 3416479))) (node (node (lf 10403111055) (lf 112155286781957) (lf 7969786154746709934100) (lf 10403111055)) (node (lf 1646789) (lf 98961684070446) (lf 1646789) (lf 1646789)) (node (lf 1908841) (lf 1117019159478976570) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 1130500274231050272) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3457381) (lf 1044938474623098940) (lf 581639)) (node (lf 15637749925) (lf 136348502523988) (lf 990882088712699936) (lf 15637749925)) (node (lf 6107619411) (lf 98964502659124) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 1117010363385823316) (lf 958547) (lf 958547))) (node (node (lf 1140973581) (lf 3892543493) (lf 7231844329804901122060) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 136348368355448) (lf 990895283255083046) (lf 9002857885867424759972)) (node (lf 136904298930329) (lf 1135006070600597556) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121032761) (lf 1135030259856408672) (lf 8121032761) (lf 8121032761))) (node (node (lf 5972893717) (lf 918833285130780677) (lf 990888684574605326) (lf 5972893717)) (node (lf 13624729795) (lf 113255335444508) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212121) (lf 112155823800378) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211535) (lf 1022401787740766228) (lf 3211535) (lf 3211535))) (node (node (lf 1297089471455658008) (lf 123154362794042) (lf 999920073488187412) (lf 1297089471455658008)) (node (lf 13758980291) (lf 138546787041326) (lf 13758980291) (lf 13758980291)) (node (lf 136904835899593) (lf 1117004865827668044) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506487) (lf 1022413883442593828) (lf 3506487) (lf 3506487)))) (node (node (node (lf 598057) (lf 3441003) (lf 1022439175700070488) (lf 598057)) (node (lf 11068532865974057386020) (lf 1117010363385823237) (lf 990893083829141536) (lf 11068532865974057386020)) (node (lf 1761367) (lf 8265060178308352278580) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 1135032458745249876) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 123151744991239) (lf 6789194529629104635916) (lf 1204243)) (node (lf 66524279136297) (lf 126450682675228) (lf 8560181059691454447664) (lf 66524279136297)) (node (lf 121510733439131) (lf 1008918473160097846) (lf 121510733439131) (lf 121510733439131)) (node (lf 1040507) (lf 1022398488668962828) (lf 1040507) (lf 1040507))) (node (node (lf 32437539397651) (lf 1116991671687872517) (lf 990874391325884436) (lf 32437539397651)) (node (lf 1026932878448541828) (lf 8456405020) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892579) (lf 1135020364117164090) (lf 1892579) (lf 1892579)) (node (lf 3162395) (lf 1022407285433204758) (lf 3162395) (lf 3162395))) (node (node (lf 12013887651) (lf 112159112200268) (lf 7969786155846221561878) (lf 12013887651)) (node (lf 1495254455082844172) (lf 112158642372654) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1958125) (lf 9298167931624653324364) (lf 1958125) (lf 1958125)) (node (lf 3178821) (lf 846767996055027750) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 138003474677808) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 112159246762060) (lf 7969714100451206758426) (lf 56628540153895)) (node (lf 14966972615) (lf 117656200593454) (lf 14966972615) (lf 14966972615)) (node (lf 1024109) (lf 8043744299713359953998) (lf 1024109) (lf 1024109))) (node (node (lf 1812045835) (lf 3375485) (lf 6124985642184786214924) (lf 1812045835)) (node (lf 3691405347) (lf 1026943869269082208) (lf 6789149506826970382372) (lf 3691405347)) (node (lf 135804250415255) (lf 1135006070466052148) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 1026938371241181270) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 9060139054) (lf 999920072951316492) (lf 46731190542357)) (node (lf 1548349) (lf 5637586972) (lf 1044956072446328892) (lf 1548349)) (node (lf 53332690034767) (lf 8456405046) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523849825) (lf 1044959917515800588) (lf 8523849825) (lf 8523849825))) (node (node (lf 10478020867438799962124) (lf 125353251864630) (lf 6125057704176870785044) (lf 10478020867438799962124)) (node (lf 8486466157489704943750) (lf 1117018059967332380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 1117012562409111610) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309863) (lf 846761398985261082) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3473755) (lf 891816086956720188) (lf 1089541)) (node (lf 3288670245) (lf 119852807913477) (lf 990895282449776666) (lf 3288670245)) (node (lf 1695889) (lf 138546921832494) (lf 1695889) (lf 1695889)) (node (lf 1958095) (lf 8486529207877977800782) (lf 1958095) (lf 1958095))) (node (node (lf 5167620109) (lf 3309953) (lf 6125012663782550487052) (lf 5167620109)) (node (lf 103916265447603) (lf 125353386295396) (lf 8191237164420267802660) (lf 103916265447603)) (node (lf 66526963769429) (lf 9150593965840568942644) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 1035947769519194202) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044238889312262) (lf 136348368306222) (lf 7969687072256372719630) (lf 10256777044238889312262)) (node (lf 1515697) (lf 126450682773532) (lf 1515697) (lf 1515697)) (node (lf 15101321423) (lf 123153758814262) (lf 15101321423) (lf 15101321423)) (node (lf 3547567) (lf 1130506870092955662) (lf 3547567) (lf 3547567))) (node (node (lf 14966546575) (lf 113258623778874) (lf 7969822183543728963604) (lf 14966546575)) (node (lf 1908937) (lf 1116991671687872558) (lf 1908937) (lf 1908937)) (node (lf 108807751456828358694338600) (lf 136347898544186) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309873) (lf 1130506871300915232) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3408231) (lf 124809335308356) (lf 1630343)) (node (lf 1400875) (lf 8456404997) (lf 6936723457217891975200) (lf 1400875)) (node (lf 14698569923) (lf 963869282075623476) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 1026940568519524436) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 112159112134684) (lf 8191075021639542636556) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 138546921832455) (lf 990910676418101286) (lf 9002857885867424645268)) (node (lf 1117012018962432152) (lf 117653516009526) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905775456473) (lf 9298276031209849946212) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10268893333) (lf 98961684070405) (lf 7305793436785970806798) (lf 10268893333)) (node (lf 55531042021443) (lf 1026933971449659420) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321377) (lf 1026932871938015290) (lf 15101321377) (lf 15101321377)) (node (lf 3326223) (lf 1022418280415428628) (lf 3326223) (lf 3326223))) (node (node (lf 1319065) (lf 126452897726522) (lf 990876590483390486) (lf 1319065)) (node (lf 14698537163) (lf 117653516009518) (lf 14698537163) (lf 14698537163)) (node (lf 9150634525732254580904) (lf 8265105227498765598796) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227961) (lf 1130506871569350692) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253511) (lf 3285391) (lf 124809469722718) (lf 1253511)) (node (lf 26941189316623) (lf 1135024762902249558) (lf 990895282852429856) (lf 26941189316623)) (node (lf 48934106488855) (lf 9298077846437966217268) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 126452293746772) (lf 2056403) (lf 2056403))) (node (node (lf 5570207763) (lf 126450682527749) (lf 8191147079233580695564) (lf 5570207763)) (node (lf 11511025036863824265240) (lf 98959670804508) (lf 1044956071641022512) (lf 11511025036863824265240)) (node (lf 9224371956933029675162) (lf 112158642372662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056411) (lf 1022407284762116108) (lf 2056411) (lf 2056411))) (node (node (lf 50031738707979) (lf 98964502642693) (lf 6493947549655459119124) (lf 50031738707979)) (node (lf 56630687899719) (lf 1035945568885194780) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 123151745450042) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440925) (lf 1022418280549646358) (lf 3440925) (lf 3440925))) (node (node (lf 6778298403) (lf 1008918473160097797) (lf 7305757412386998288406) (lf 6778298403)) (node (lf 14832738501) (lf 1008919572671741998) (lf 14832738501) (lf 14832738501)) (node (lf 1941675) (lf 9298185946023162839116) (lf 1941675) (lf 1941675)) (node (lf 3162439) (lf 1022425978204897318) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1022424879901212728) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 963883579015348302) (lf 990882088310046746) (lf 88859811120682653817520134)) (node (lf 16040714383) (lf 119855223881774) (lf 16040714383) (lf 16040714383)) (node (lf 1941709) (lf 9298122896727891165262) (lf 1941709) (lf 1941709))) (node (node (lf 10403029131) (lf 3473789) (lf 7231790286609372577804) (lf 10403029131)) (node (lf 12148170899) (lf 1135030260326170720) (lf 7969741127546529169444) (lf 12148170899)) (node (lf 135804116066455) (lf 8412679166894570913844) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 9298276023513268551766) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980732527781374738436) (lf 113258757996590) (lf 6051198666989325418510) (lf 83418980732527781374738436)) (node (lf 4094124061) (lf 125351036895260) (lf 999920076709412932) (lf 4094124061)) (node (lf 69825498701903) (lf 1035945568885194806) (lf 69825498701903) (lf 69825498701903)) (node (lf 211114689265760) (lf 1130485979371716622) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 1319067) (lf 126452897726518) (lf 8191093040436098662420) (lf 1319067)) (node (lf 7047028807) (lf 1135033558256893980) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288167) (lf 1035951066443415610) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506477) (lf 124809334964250) (lf 3506477) (lf 3506477)))) (node (node (node (lf 565253) (lf 3277151) (lf 1022435875286089788) (lf 565253)) (node (lf 7046832169) (lf 123154362794068) (lf 8191327230915257237530) (lf 7046832169)) (node (lf 1843401) (lf 98961684086836) (lf 1843401) (lf 1843401)) (node (lf 1958065) (lf 9298194954321929224270) (lf 1958065) (lf 1958065))) (node (node (lf 112159649513604) (lf 8925855772) (lf 7969687071156861091852) (lf 112159649513604)) (node (lf 103915996995733) (lf 1135033558995271782) (lf 8560289139485441769508) (lf 103915996995733)) (node (lf 103972048137830297584074776) (lf 9150611980239078457396) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130775) (lf 8486529217773582450784) (lf 16712130775) (lf 16712130775))) (node (node (lf 963853893275631750) (lf 8456093701) (lf 7969714093854136991758) (lf 963853893275631750)) (node (lf 12685090977) (lf 112155823800348) (lf 12685090977) (lf 12685090977)) (node (lf 14967038159) (lf 125352782102582) (lf 14967038159) (lf 14967038159)) (node (lf 3227913) (lf 1130512367651176462) (lf 3227913) (lf 3227913))) (node (node (lf 1826967) (lf 9060384826) (lf 7969840197942238478356) (lf 1826967)) (node (lf 5167996995) (lf 112155286749230) (lf 5167996995) (lf 5167996995)) (node (lf 136904835916005) (lf 8043708269816829296716) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424565) (lf 120957017284640) (lf 3424565) (lf 3424565)))) (node (node (node (lf 204805) (lf 3178857) (lf 1022435875957178438) (lf 204805)) (node (lf 11476942986) (lf 981902372551442437) (lf 6789194540624220913696) (lf 11476942986)) (node (lf 46734814781461) (lf 1035926877187293236) (lf 46734814781461) (lf 46734814781461)) (node (lf 679987) (lf 119855223881812) (lf 679987) (lf 679987))) (node (node (lf 10805715087) (lf 113258757996572) (lf 7305649320498383061004) (lf 10805715087)) (node (lf 30239992635415) (lf 3892690972) (lf 8560289140584953397286) (lf 30239992635415)) (node (lf 12765696389844703002698) (lf 126450682773558) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1121531563521933528) (lf 1117019159881777254) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805780629) (lf 981883680853491717) (lf 990910674807488526) (lf 10805780629)) (node (lf 97926090784102505085681668) (lf 113258154016796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101272225) (lf 112158642372666) (lf 15101272225) (lf 15101272225)) (node (lf 3293461) (lf 1022424877485293588) (lf 3293461) (lf 3293461))) (node (node (lf 15100813457) (lf 138546787074053) (lf 6936696430122569564182) (lf 15100813457)) (node (lf 8043708269824413548682) (lf 126450682773550) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 892971) (lf 963882478899740748) (lf 892971) (lf 892971)) (node (lf 3359035) (lf 1022435873675477028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253509) (lf 3424627) (lf 1044959923018727518) (lf 1253509)) (node (lf 11142328842320922066958) (lf 1026940568519524357) (lf 7969876233336327274528) (lf 11142328842320922066958)) (node (lf 52232641372183) (lf 8043708256622689763380) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 8265123247394833252438) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 136348502523932) (lf 8191183108030599725068) (lf 10403094675)) (node (lf 12416622745) (lf 98961684070428) (lf 8191246182614638837816) (lf 12416622745)) (node (lf 123709890977997) (lf 1008919572671742006) (lf 123709890977997) (lf 123709890977997)) (node (lf 139104664395965) (lf 1022418279878557708) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 119857170497674) (lf 3892756485) (lf 990876590349172756) (lf 119857170497674)) (node (lf 98531217785703672605851654) (lf 1008926169741606940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598382910851810972958756) (lf 138546787287098) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244321) (lf 1022424877619511318) (lf 3244321) (lf 3244321))) (node (node (lf 6778429477) (lf 1026932874152804428) (lf 990899680227917846) (lf 6778429477)) (node (lf 15906480269) (lf 117653516222510) (lf 15906480269) (lf 15906480269)) (node (lf 1958059) (lf 1035940072937799756) (lf 1958059) (lf 1958059)) (node (lf 3293511) (lf 138003474595878) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3178841) (lf 1022435875017654328) (lf 1597575)) (node (lf 1035920284480454790) (lf 1026933973664432206) (lf 6789194537325686030362) (lf 1035920284480454790)) (node (lf 13893214409) (lf 1117018059967332398) (lf 13893214409) (lf 13893214409)) (node (lf 1957999) (lf 8486484171881704013902) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3383707) (lf 8559955859918876213260) (lf 11476787339)) (node (lf 33538930286613) (lf 1035953267547095140) (lf 8191147092427720228900) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 8265123228703135580212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 9150593986731289870426) (lf 2023543) (lf 2023543))) (node (node (lf 83572884127876) (lf 119852807602181) (lf 8191020979543525720078) (lf 83572884127876)) (node (lf 8389107765) (lf 8456159260) (lf 999920076843630662) (lf 8389107765)) (node (lf 69825364418639) (lf 1008926169741606966) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227907) (lf 1022408384407977998) (lf 3227907) (lf 3227907))) (node (node (lf 14966595735) (lf 138547391594550) (lf 8191102047635353419796) (lf 14966595735)) (node (lf 13490512069) (lf 138546921832476) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394278) (lf 1035953265466703930) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440943) (lf 1130493677161185312) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1613957) (lf 3514795) (lf 120958896529468) (lf 1613957)) (node (lf 12416524455) (lf 126450682986501) (lf 6125057710773940551712) (lf 12416524455)) (node (lf 5839167571) (lf 1026919677798301748) (lf 5839167571) (lf 5839167571)) (node (lf 1908913) (lf 1135020364251758670) (lf 1908913) (lf 1908913))) (node (node (lf 9961593089371192508422) (lf 98959536390151) (lf 6125039685380314759180) (lf 9961593089371192508422)) (node (lf 101716973625493) (lf 1135043453861691397) (lf 8560081975002093977638) (lf 101716973625493)) (node (lf 123709622509721) (lf 9298194940028278063156) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528440295481) (lf 9298194964217533874272) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3825410071) (lf 98965106638900) (lf 6125057700878335901710) (lf 3825410071)) (node (lf 4765294659) (lf 1035940071326973980) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 1135043453861691446) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 1022439170734014478) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777241) (lf 119855693643834) (lf 8191237155624174780436) (lf 53328528777241)) (node (lf 5302214667) (lf 119852807667758) (lf 5302214667) (lf 5302214667)) (node (lf 136904835915945) (lf 963882476215369804) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359031) (lf 1130525562998865952) (lf 3359031) (lf 3359031)))) (node (node (node (lf 335889) (lf 3309929) (lf 120960775381080) (lf 335889)) (node (lf 3288637453) (lf 1026938369496236037) (lf 990888685782564896) (lf 3288637453)) (node (lf 12544308436063486623764) (lf 7600977391653600460852) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007267) (lf 1135030259721961556) (lf 2007267) (lf 2007267))) (node (node (lf 1187981) (lf 117656804573212) (lf 6936723446222775697420) (lf 1187981)) (node (lf 1515577) (lf 117653515911196) (lf 8191201142220318539824) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 927853678659469366) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1121531562716496056) (lf 124807724097604) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14563942553) (lf 1026919677798285317) (lf 5682272796012252938260) (lf 14563942553)) (node (lf 125907840311491) (lf 125351037141020) (lf 125907840311491) (lf 125907840311491)) (node (lf 843875) (lf 1008919572671742010) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 1022439171136667668) (lf 3227927) (lf 3227927))) (node (node (lf 11476967587) (lf 8926511162) (lf 8560009908611962896406) (lf 11476967587)) (node (lf 1495237412451287052) (lf 927853678659469358) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811083) (lf 981896877409255500) (lf 811083) (lf 811083)) (node (lf 3506491) (lf 1044959919126413348) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384593) (lf 3252619) (lf 6789041407241773760524) (lf 1384593)) (node (lf 1369121227842846736) (lf 1035947770123173978) (lf 8191246169420499304480) (lf 1369121227842846736)) (node (lf 122610110882003) (lf 9298086853637220974644) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131109) (lf 981902374967394390) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013723795) (lf 8455946245) (lf 8191201122429109239820) (lf 12013723795)) (node (lf 16711622825) (lf 1026919677798285340) (lf 1044956072177893432) (lf 16711622825)) (node (lf 1135030266232520908) (lf 113258154016822) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1139548161054572732) (lf 1130511268005314572) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15944730714125) (lf 8926167094) (lf 6125039689778361270292) (lf 15944730714125)) (node (lf 127008023060679) (lf 1135026961187029020) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474179749) (lf 1026938369496236090) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178789) (lf 124809334931478) (lf 3178789) (lf 3178789))) (node (node (lf 125906229469349) (lf 1117004866700378188) (lf 990910675344359446) (lf 125906229469349)) (node (lf 43435743043599) (lf 126450682986542) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056363) (lf 963883575726997582) (lf 2056363) (lf 2056363)) (node (lf 3440973) (lf 1022418282294476848) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 286731) (lf 3457359) (lf 1130511270421233712) (lf 286731)) (node (lf 1026919682362613892) (lf 112158642372613) (lf 6493974574551758274586) (lf 1026919682362613892)) (node (lf 13893198023) (lf 1008923970718318638) (lf 13893198023) (lf 13893198023)) (node (lf 7315693645) (lf 1117005965339295822) (lf 7315693645) (lf 7315693645))) (node (node (lf 7379454317793767374980) (lf 3539321) (lf 5682263784414951669772) (lf 7379454317793767374980)) (node (lf 3959857203) (lf 119855693938778) (lf 999920074293493792) (lf 3959857203)) (node (lf 122610110881943) (lf 1026919677798547508) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566517) (lf 8486529212276024311894) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 98965106622510) (lf 990910674673270796) (lf 1220629)) (node (lf 11585104750433446215706) (lf 3892756508) (lf 990910677894496316) (lf 11585104750433446215706)) (node (lf 138553499295948) (lf 126450682986550) (lf 138553499295948) (lf 138553499295948)) (node (lf 69826975227999) (lf 138003474382860) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 33537319477261) (lf 123151745204231) (lf 990879888884105236) (lf 33537319477261)) (node (lf 8486430125394151096454) (lf 1135030259721961500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074083391570215076) (lf 1008926169741606970) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211559) (lf 1022405086678351898) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3359067) (lf 882808887701962812) (lf 1597587)) (node (lf 3288670247) (lf 113258154016773) (lf 990893083426488346) (lf 3288670247)) (node (lf 1695945) (lf 126452293746734) (lf 1695945) (lf 1695945)) (node (lf 8523735087) (lf 9150593980134220103758) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 3539327) (lf 990874390789013516) (lf 1155085)) (node (lf 93091568007182266614972436) (lf 1135032459349426276) (lf 8560136017098110894116) (lf 93091568007182266614972436)) (node (lf 66526426882133) (lf 981883683269722164) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800679) (lf 9298185953719744233562) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632912558071889926) (lf 125353386082350) (lf 8191029986742780477454) (lf 10256632912558071889926)) (node (lf 1548473) (lf 119852807700508) (lf 1548473) (lf 1548473)) (node (lf 15101321435) (lf 1035951066443415606) (lf 15101321435) (lf 15101321435)) (node (lf 3449251) (lf 1130504671069667342) (lf 3449251) (lf 3449251))) (node (node (lf 1269911) (lf 112159112134714) (lf 990888684977258516) (lf 1269911)) (node (lf 14564270277) (lf 963869282075574318) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755045) (lf 1135033558256894010) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211569) (lf 1022418281220735008) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1171591) (lf 3506533) (lf 1044959920737026108) (lf 1171591)) (node (lf 12416589993) (lf 138546787287045) (lf 8191093047033168429088) (lf 12416589993)) (node (lf 14698602707) (lf 918833285130829876) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 1135024762163740756) (lf 958515) (lf 958515))) (node (node (lf 2214731791) (lf 8925954076) (lf 7305631306099873546252) (lf 2214731791)) (node (lf 9002857885867424759956) (lf 136348502573176) (lf 8191201136722760400934) (lf 9002857885867424759956)) (node (lf 1117015867454570696) (lf 112155286782006) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8120901689) (lf 9150621013826612281444) (lf 8120901689) (lf 8120901689))) (node (node (lf 3825475609) (lf 918833288956182580) (lf 7305739393590442262542) (lf 3825475609)) (node (lf 14161600707) (lf 963883575726948380) (lf 14161600707) (lf 14161600707)) (node (lf 15101321437) (lf 963882476215304250) (lf 15101321437) (lf 15101321437)) (node (lf 3244303) (lf 1022405086275698708) (lf 3244303) (lf 3244303))) (node (node (lf 1297089471455658000) (lf 125353251864634) (lf 1044956069761974292) (lf 1297089471455658000)) (node (lf 14698520779) (lf 8456159278) (lf 14698520779) (lf 14698520779)) (node (lf 136904835899561) (lf 1135019264605585484) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522871) (lf 1022418281489170468) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 999917872787210328) (lf 79791760605869320014184452)) (node (lf 11068532865974057385996) (lf 1117010364392734806) (lf 8191183119025716002848) (lf 11068532865974057385996)) (node (lf 48934106587159) (lf 8412634130898297126964) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023635) (lf 125352782102612) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 123154362794012) (lf 6936768482219049484300) (lf 1543675923)) (node (lf 66524279136281) (lf 136347495284764) (lf 990910677089189936) (lf 66524279136281)) (node (lf 121510733373595) (lf 1035940071326974006) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007707) (lf 1022399588180606988) (lf 1007707) (lf 1007707))) (node (node (lf 32437539397643) (lf 1135006070465789957) (lf 8191029990041315360788) (lf 32437539397643)) (node (lf 1026932878649892996) (lf 981902372551442460) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859779) (lf 113258154016826) (lf 1859779) (lf 1859779)) (node (lf 3244315) (lf 1022408384944848918) (lf 3244315) (lf 3244315))) (node (node (lf 8338730055520019054755) (lf 963882476215304197) (lf 8191147084731138834454) (lf 8338730055520019054755)) (node (lf 14832738507) (lf 113255335444526) (lf 14832738507) (lf 14832738507)) (node (lf 1941731) (lf 1008918475173527628) (lf 1941731) (lf 1941731)) (node (lf 3195205) (lf 1022420480646676518) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1130525564072607792) (lf 1138821)) (node (lf 56628540203047) (lf 113255335444485) (lf 990879889286758426) (lf 56628540203047)) (node (lf 16040714439) (lf 1008926169741606958) (lf 16040714439) (lf 16040714439)) (node (lf 893005) (lf 8265105228598277226574) (lf 893005) (lf 893005))) (node (node (lf 1812062219) (lf 3391869) (lf 6493920523659648335884) (lf 1812062219)) (node (lf 3959840803) (lf 1026943869403299936) (lf 6936723459416915230756) (lf 3959840803)) (node (lf 118211661586583) (lf 98964502904884) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 9150621006130030886998) (lf 16980582645) (lf 16980582645))) (node (node (lf 46732801155093) (lf 3892690949) (lf 1044956069225103372) (lf 46732801155093)) (node (lf 4094124085) (lf 117653515976732) (lf 990900782826569796) (lf 4094124085)) (node (lf 69825498701915) (lf 981902372551442486) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523817057) (lf 1022398488803180558) (lf 8523817057) (lf 8523817057))) (node (node (lf 10478020865789331144716) (lf 125353386082358) (lf 7231862348601457147924) (lf 10478020865789331144716)) (node (lf 1646665) (lf 1135032458745249820) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 1135026961187029050) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 1022420479841370138) (lf 3375405) (lf 3375405)))) (node (node (node (lf 106501) (lf 3490139) (lf 1022425979681292348) (lf 106501)) (node (lf 3825541157) (lf 119855693643860) (lf 8191237158922709663770) (lf 3825541157)) (node (lf 1679561) (lf 98959939256372) (lf 1679561) (lf 1679561)) (node (lf 16040911055) (lf 9150611994532729618510) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000833945388945089052676) (lf 3342721) (lf 6493947545257412608012) (lf 81000833945388945089052676)) (node (lf 101716973740197) (lf 1117019159478976517) (lf 8191246171619522560036) (lf 101716973740197)) (node (lf 66526426865737) (lf 9298167918430513791028) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986798647) (lf 9298276025712291807322) (lf 7986798647) (lf 7986798647))) (node (node (lf 118207768879251) (lf 138546786975749) (lf 990876589946519566) (lf 118207768879251)) (node (lf 1515681) (lf 136347495383068) (lf 1515681) (lf 1515681)) (node (lf 122610245099727) (lf 1035953265466703926) (lf 122610245099727) (lf 122610245099727)) (node (lf 3383707) (lf 1022424877082640398) (lf 3383707) (lf 3383707))) (node (node (lf 1826971) (lf 113258757996602) (lf 990893083023835156) (lf 1826971)) (node (lf 15638143177) (lf 1135006070465789998) (lf 15638143177) (lf 15638143177)) (node (lf 13282196222757367775272) (lf 138546921832506) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3326257) (lf 1022424878290599968) (lf 3326257) (lf 3326257)))) (node (node (node (lf 139271) (lf 3424615) (lf 138003474841668) (lf 139271)) (node (lf 385067) (lf 8926511188) (lf 7969741125347505913888) (lf 385067)) (node (lf 14698569875) (lf 981883680853540916) (lf 14698569875) (lf 14698569875)) (node (lf 1007699) (lf 1035947767908483156) (lf 1007699) (lf 1007699))) (node (node (lf 3288604689) (lf 112159246352412) (lf 8560009903114404757516) (lf 3288604689)) (node (lf 31339772796967) (lf 138547525828732) (lf 8191327237512327004198) (lf 31339772796967)) (node (lf 9150593986187843141784) (lf 119852807700534) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238745) (lf 1117018060370149476) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805780631) (lf 98964972666932) (lf 8560172033800502018062) (lf 10805780631)) (node (lf 46734412161093) (lf 1035941170838618140) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305049) (lf 1035940071326974010) (lf 15101305049) (lf 15101305049)) (node (lf 3522833) (lf 846758100450377748) (lf 3522833) (lf 3522833))) (node (node (lf 1319057) (lf 136347495383045) (lf 6125039690877872898070) (lf 1319057)) (node (lf 13893197963) (lf 119852807700526) (lf 13893197963) (lf 13893197963)) (node (lf 893027) (lf 8486466156383682871372) (lf 893027) (lf 893027)) (node (lf 3277113) (lf 1022424878559035428) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384583) (lf 3482023) (lf 138003609256030) (lf 1384583)) (node (lf 61026184060943) (lf 117656804900950) (lf 8191201133424225517600) (lf 61026184060943)) (node (lf 52232641470535) (lf 918833288486420532) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056371) (lf 1135043453861691476) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 126452897726492) (lf 6936804511016068513804) (lf 1812127763)) (node (lf 11511308765289750265880) (lf 98959939239964) (lf 990895284463042616) (lf 11511308765289750265880)) (node (lf 9224371956933029609626) (lf 113255335444534) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 1022408384273760268) (lf 2072701) (lf 2072701))) (node (node (lf 10404368996933625331722) (lf 98964973010996) (lf 6789095454835348815892) (lf 10404368996933625331722)) (node (lf 47834057990211) (lf 1117010363385823260) (lf 47834057990211) (lf 47834057990211)) (node (lf 59930162274341) (lf 125351037141050) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490077) (lf 846759199962005526) (lf 3490077) (lf 3490077))) (node (node (lf 3557105701) (lf 1008918475643289676) (lf 7969840199041750106134) (lf 3557105701)) (node (lf 15906480325) (lf 1117005965339246638) (lf 15906480325) (lf 15906480325)) (node (lf 1958115) (lf 1026932873683042380) (lf 1958115) (lf 1958115)) (node (lf 3211591) (lf 1130512369261789222) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1022425979412856888) (lf 1138823)) (node (lf 127004935774371) (lf 981897977390645326) (lf 8191093043734633545754) (lf 127004935774371)) (node (lf 122609439695047) (lf 1026943867054456878) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980484325) (lf 963883578411368526) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476770955) (lf 3506557) (lf 7969660049559096819724) (lf 11476770955)) (node (lf 98968060313746) (lf 1135030260460388448) (lf 8191102056431446442020) (lf 98968060313746)) (node (lf 9076798002144061571270) (lf 9150548929844295155764) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 1117010363788755030) (lf 16980549813) (lf 16980549813))) (node (node (lf 83418980840614172431630340) (lf 8926167086) (lf 6789068429939049660430) (lf 83418980840614172431630340)) (node (lf 8389107771) (lf 126450682740764) (lf 1044956072983199812) (lf 8389107771)) (node (lf 52232909938767) (lf 1117010363385823286) (lf 52232909938767) (lf 52232909938767)) (node (lf 211114555015264) (lf 1022405085873045518) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 14966595739) (lf 136348368306230) (lf 6936723450620822208532) (lf 14966595739)) (node (lf 5973286981) (lf 126452293746716) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 1117015860944044090) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522861) (lf 138003474497562) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1155205) (lf 3318163) (lf 1130522266342981692) (lf 1155205)) (node (lf 7046897705) (lf 125351037140997) (lf 8560262112390119358490) (lf 7046897705)) (node (lf 1843345) (lf 963869282075590708) (lf 1843345) (lf 1843345)) (node (lf 1941737) (lf 1035941172449427534) (lf 1941737) (lf 1941737))) (node (node (lf 112159850864772) (lf 9060073500) (lf 990876589812301836) (lf 112159850864772)) (node (lf 99517816152213) (lf 126452293746693) (lf 6789194543922755797030) (lf 99517816152213)) (node (lf 103972048137830297449857048) (lf 9298185932829023305780) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16577781975) (lf 9150612004428334268512) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 8926511150) (lf 990879888481452046) (lf 1253401)) (node (lf 12685025441) (lf 963882476215304220) (lf 12685025441) (lf 12685025441)) (node (lf 1008928926708973774) (lf 1117019159478976566) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260681) (lf 1022435872199081998) (lf 3260681) (lf 3260681))) (node (node (lf 1826959) (lf 117653516009477) (lf 990895282047123476) (lf 1826959)) (node (lf 6107537483) (lf 113254932594734) (lf 6107537483) (lf 6107537483)) (node (lf 16712016103) (lf 9150512914241415659596) (lf 16712016103) (lf 16712016103)) (node (lf 3473717) (lf 124809335013408) (lf 3473717) (lf 3473717)))) (node (node (node (lf 335877) (lf 3211625) (lf 124809335324742) (lf 335877)) (node (lf 3288686605) (lf 981902375571374166) (lf 6936768493214165762080) (lf 3288686605)) (node (lf 48933972254741) (lf 1116991671687921716) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395718072385586) (lf 1026943867054456916) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187983) (lf 5637373957) (lf 7969732107153134878732) (lf 1187983)) (node (lf 11437512781245968695334) (lf 112155286683676) (lf 8191183127821809025072) (lf 11437512781245968695334)) (node (lf 12765696389844703002650) (lf 136347495383094) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1121531563521933496) (lf 1135033558391292006) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416393365) (lf 981883683739484212) (lf 8191327224318187470862) (lf 12416393365)) (node (lf 97926681079912863791333380) (lf 117653516222492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764448) (lf 113255335444538) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326229) (lf 1022425976996937748) (lf 3326229) (lf 3326229))) (node (node (lf 1335331) (lf 138547391594554) (lf 7969714098252183502870) (lf 1335331)) (node (lf 1679437) (lf 136347495383086) (lf 1679437) (lf 1679437)) (node (lf 909411) (lf 8412697194487219961932) (lf 909411) (lf 909411)) (node (lf 3391803) (lf 1130522264732368932) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384581) (lf 3473779) (lf 5903597691702104670220) (lf 1384581)) (node (lf 1450033) (lf 1026940570734198874) (lf 8191237162221244547104) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 8265069185507607035956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056518695862450) (lf 8412697199984778100822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 138546786828293) (lf 7231970430594467725324) (lf 12013707411)) (node (lf 16711622837) (lf 963869282075574300) (lf 990910677626060856) (lf 16711622837)) (node (lf 139103322218715) (lf 1026933971449659446) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 846753702403866636) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18143888236565) (lf 8925954102) (lf 8191048004439824875540) (lf 18143888236565)) (node (lf 98531217821732469624815622) (lf 1026940568519524380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 8456405050) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277089) (lf 1022425977131155478) (lf 3277089) (lf 3277089))) (node (node (lf 88255274414891845003001860) (lf 1035940071326973957) (lf 8191237156723686408214) (lf 88255274414891845003001860)) (node (lf 121509793800333) (lf 119852807913518) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 9298276018015710412876) (lf 1859787) (lf 1859787)) (node (lf 3342663) (lf 1022439172344627238) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3227993) (lf 124809335210040) (lf 1204363)) (node (lf 126455112851590) (lf 1117005965339246597) (lf 7969786158045244817434) (lf 126455112851590)) (node (lf 15101190349) (lf 1135032458745249838) (lf 15101190349) (lf 15101190349)) (node (lf 8523735143) (lf 9150566958536455831630) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624270987) (lf 3408255) (lf 5682272791614206427148) (lf 13624270987)) (node (lf 31339638464533) (lf 1035953267681312868) (lf 6936804524210208047140) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 8412697181293080428596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523817079) (lf 9298167939321234718810) (lf 8523817079) (lf 8523817079))) (node (node (lf 810731505810817156) (lf 119855693643822) (lf 5903633721598635327502) (lf 810731505810817156)) (node (lf 68723570810909) (lf 112155286781980) (lf 8560289158177139441734) (lf 68723570810909)) (node (lf 12913153249393756520526) (lf 1117012562409111606) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3260675) (lf 1130494775464869902) (lf 3260675) (lf 3260675))) (node (node (lf 1319055) (lf 138547525812278) (lf 8560036929110215540756) (lf 1319055)) (node (lf 1646791) (lf 98959670804526) (lf 1646791) (lf 1646791)) (node (lf 8781695141208057757862) (lf 1117018059967332410) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457327) (lf 1022408385615937568) (lf 3457327) (lf 3457327)))) (node (node (node (lf 122887) (lf 3375461) (lf 138003474776124) (lf 122887)) (node (lf 15637749927) (lf 126452763508820) (lf 6493992592248802672672) (lf 15637749927)) (node (lf 6107603027) (lf 1035926877187260468) (lf 6107603027) (lf 6107603027)) (node (lf 130857723297968) (lf 981902372551442516) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 13892706443) (lf 98965106622492) (lf 6493974566855176880140) (lf 13892706443)) (node (lf 134702591025301) (lf 1135043454465704056) (lf 6936804525309719674918) (lf 134702591025301)) (node (lf 136903762043081) (lf 1035926878798266420) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440164409) (lf 1035951068054077536) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 5972893719) (lf 98959939239941) (lf 6936714440123032567822) (lf 5972893719)) (node (lf 13356277955) (lf 1117004865827602460) (lf 13356277955) (lf 13356277955)) (node (lf 6510338081) (lf 136347898544182) (lf 6510338081) (lf 6510338081)) (node (lf 3244301) (lf 1130525561790906382) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777233) (lf 119855827861562) (lf 990900779605344276) (lf 53328528777233)) (node (lf 6107521035) (lf 123151745204270) (lf 6107521035) (lf 6107521035)) (node (lf 16712016101) (lf 981896874993287244) (lf 16712016101) (lf 16712016101)) (node (lf 3408183) (lf 1044959918857977888) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598033) (lf 3342697) (lf 124809335472216) (lf 598033)) (node (lf 4094042125) (lf 1026938371710943318) (lf 8191147090228696973344) (lf 4094042125)) (node (lf 102762974708232082422267924) (lf 918833285667848244) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007251) (lf 123153758814292) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 119852807454725) (lf 7231871351402665394188) (lf 11879587985)) (node (lf 31339772813353) (lf 119852807602204) (lf 7305793455477668479024) (lf 31339772813353)) (node (lf 122610379350227) (lf 112155823800374) (lf 122610379350227) (lf 122610379350227)) (node (lf 1121530463204868280) (lf 1022395190134030348) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14564139161) (lf 1026919680013271092) (lf 5903633724897170210836) (lf 14564139161)) (node (lf 918844288368394372) (lf 126450682986524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811075) (lf 1026933971449659450) (lf 811075) (lf 811075)) (node (lf 3277079) (lf 1130525562193559572) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 9060728890) (lf 8191093041535610290198) (lf 12013838499)) (node (lf 12249124496039062568972) (lf 112155823800366) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811051) (lf 8412724216084984234060) (lf 811051) (lf 811051)) (node (lf 3522875) (lf 1130500274633703462) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646737) (lf 3408249) (lf 6936615359831718608908) (lf 1646737)) (node (lf 1450153) (lf 1117012562409111557) (lf 8560181050895361425440) (lf 1450153)) (node (lf 119311441748167) (lf 927840487741177908) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131093) (lf 8412724221582542372950) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161207443) (lf 8926511132) (lf 7969876222341210996748) (lf 14161207443)) (node (lf 16711622809) (lf 1035926877187244060) (lf 8560289150480558047288) (lf 16711622809)) (node (lf 123160135155916) (lf 117653516222518) (lf 123160135155916) (lf 123160135155916)) (node (lf 1139548160517701820) (lf 1022425976460066828) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537051025429) (lf 117653515976709) (lf 6493974571253223391252) (lf 33537051025429)) (node (lf 118211393151171) (lf 119855223881756) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229124) (lf 1035945568885194810) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195173) (lf 138003474464790) (lf 3195173) (lf 3195173))) (node (node (lf 810740302977712260) (lf 1117004866834595916) (lf 8191327228716233981974) (lf 810740302977712260)) (node (lf 52232104534031) (lf 136347495596078) (lf 52232104534031) (lf 52232104534031)) (node (lf 1663147) (lf 981897974504915022) (lf 1663147) (lf 1663147)) (node (lf 3457357) (lf 1130504673351368752) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p37736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c36c85b71516384426284c102ba4ecc3868e9b1cfe14647de8fb90a6e108427e53b38cc6196c36c93b31d9538465458327286a4cb453cc65b0cc61b5c2e485cb0db21bb453c80e1086e10cc27e8fb8951b1c345464a798dda2ab453c870d287e12ec2aa854b1f7a10a47084a8b8cb6198c19386d70b6e17242e586d9286a4cb418686e11516368c76593b3155a10b42198e331bde18843058c211a6a094c14586af041e1ca418153b39b460c3437084c11d1a399c21e86ad0d0a4df41458d349517196c33186d70b6e17242e586d9061a1bb43868a8b151a12ec2a584290a9e10dc53c8e1120dd29e653c8a77010d384628c851b1c212a3637686e11b263ad45468a8f1d36187c3538087085a10cc7128ddf0a360eec3058709113e22449fc8253182d2a2e25186ed0dc213142608d931d6a2a2c74d8e7f1cae187c3538519087a1a14384937d105e226c143816927662274a20c80b08b950fe5468a8f010d50f653c8a77285150ee4e489c7285150e69a287bea86f0ccc31f4aad95562ab404354358cc617c432d85bf0c7e50ce19986d6a863035c043542d82be021a996cda10dda3a9c768830d0dc22e3c0b4932d105e3a2a996d42d265a1bb47538da1171e05a4a18852b0a0150c63768ea71da23e64287851b1d7210a4718542da65a1bb47538da1171e05a4768830d0dc206bc0d3882f1d1650b4280482f8d52146422284d7105e20f43ee88a5060e176c384542d8cda198ca16542f8dda1402a16c4bb09354cb65c7932d1d721bb47538da102d23e5c768850f035e41ba996c431265950ae28d8e14a65b1bb47538da1171e05a46f68f97154e02b49968f06a8530a0413f8086a84f094418b8306a84b0c1ca1084dca847111c1a38384a7930f349e454218fbe1f8c418481b9106206a9b1d36327f1507e0af8247283b038c043538b8dd205a49c5541b8fc61f7aa0cc7c3282f21bc42853d18bc64f443ed53cf8dd24f3aa0ac3830b35504e9b2888ca823111428584d49007227440153d58aba4f52a07c5f70ce213c2a06c3710b19502e30793dea81302b41a983e2a80f0ea404353f99052218c9fc476591121d92a02c7770e6f1cdc03354038eea1f3643e87cca803208c3e8c8370fa11cbe397878e911f219c2f1483b89ee1bf432f84ea8e4b1c944474827913a209a395c72b10754ee603393b905e1132e3098600898f184c37d449f898e020c2654499893e199c24c43cf8c5a18021e5c3cf079600aa2c8c55d0b214ffe2b2862f07061adc2d153fd847e08e42c053fb8aca15a410d4861904e21849fcc4d50ca2178a9fbc3e1278e1fec32893f58e5e21842f153f38bc609c443188910f354fc637885e3111a227443053ef865218fa9f6c72b105d4fae4488828a7d30f4c1e8802a87930f241e2802aa7cf4d8c41453e5a7ae22829f1c5670ad200aa9f0c4470a6213ca3ffc86f0ffd4d4e27d9352a7bf0ecc05683e0a7bb186430053db8ac61a5430b85808f4715742f188630e4a1e6c426889f04ea164420087088e5315743eb87db0e4a1ca43cd884d10ce09d42c883fd0bc51cb639687a2a7b318242f1479d8f3a4f5e441884ea6774cec2f153d586e216429dfc709277e09c29e9c5e3105a4f464378866a6bf4d7c38453cf85160c0a9e6c25305160c2a9e5c43d08ed4f2622384eaa78f13541f08827113a1fea9e2c8272787227444653c190de1e7a9dfc79f10de228a9dec2ef2777019c9dcc7cf0e6f21b439b53b7867e0e1a166c03b0472076c10142c38586198416653b5809608ec10c53b3828203a408981c50ea24ec64458772a75f111c27653ad8196070207bc0f901ee19da9d5c0390d26048a9d4c47d090a19da9d3c03902ae021a2ccc5650b3218029d2c1db04014e8e12285cca4f301341a283c3070949ce939927f072249e2939c395073249ca20bc417068a0e129d0c1e104a94e7e0af83af009608f4043411b81ea055c08d539d878e18029cdc04d0746021a058c03701614e66448884c8eff222c3bf539580964e529cbc2390096076c10e5395843a004c0435393809608ec10f47ed91121fb29c8c72f271f2234378538d8dc61f543ee872f0e56223441784d709b219142e986f0a7131ba41db816927121cbc3ea882727170c2432a84daa7131fec1f0538783ea0c6c39353858dd6185c34a86faa7070bf417f8086a7030eb4043537f8d0a1b94354843d26fb4dec378888d0e5e1f5443883030bbe195a9bdc5cf0baa4de632b937786064dd643a88830fb14dce07981208e4f0d4c34480ad0ab615dc421872726e31e443fe936fa68617841f1536d80f613229b5c8010bc61cac4345369887a129423b536782e205cc015533d888e1bb499e84f307a20e1a9b2c89d0fa94d8e392889ea6c30ecc1f0532ba65613ca9a1c60f26854d7e9a38306a67f156c3458609267d4d76088845ca6b7186c27f53598ac615fa9abc1e904ee09929aac6ed078e13c29a9c61b0dfd4d4617b82c6a69f0e9c36a534d86ba00aa9a5c6ed088e14bc1e684eaa6931bb4223852f079a13ca9a3c89f268b22443eb5343815a09a29a0c28706054cfe0fa8576a67b0f3422384f2a6772244431533985160c2299bc6e7266b10fc26a5333867e0e743488362a663227444d532f8e562292996c09501694cae226844f00554ca61a2838ca64f14441d983710805) (ReplayFast.packedGroup 6 0x1cf410f85fa8e7b09f43d688370e9602ea2f8c6d30c7a16dc2e585a50be213142a584290976218c9cd8049008e1cf44868f6b1f063c547bc826d08022452486c047121a3cd44b58f3e921b1cf44c4896b20462434807496b88ea25aa4c4d009121a40624b5c6ed142a29bc28d8a568e7b012c02380491e3e3da47f78ff908ea100450a45fba01a3cec1368ff48be318142ad86ed0e7a10e427e856b06ce1aec2f88087026e05740a9896b0e1a413c7bf900d20423ee401a80410466033c10f85fb1a1a0d449de496ba09e087c2fd8ce506a6340a2fdcff51efe0b4c81045f18bf617c4023804d00da106c29a84c88e7b1bb4370866d0cc6108439e8049009a01b426484a10a1225ac539870d15112436169826d121925ae491896b15362a4c50c89c51312189c35383bb04a6083c3d1496b8e1a2aec4d189df1452188c10786af04a60eec2c7939927f1248e49c870d1245226e07381288e7b021c260873d0dda14dc376850120dd1cf639e88299052142c286850f1c2d20a64148e2b0a2e3a12414c5190a36383a39ec6ed0e7a3a843ebce190a3a39d239ec6ed04de0db673e85111c4509be28985151c19024652f85b70b9616944938a8b1ea61f5c331865b0db21b84376896b10c609bc04880d7010e04dc260815d02b20db4a15842109fa1cf429f8fb88e7b1bb47628e9f0a323a0a1b6c6ed06da108420984fd20dd0db606b86ed018210e429b80890126026c1eb900f1f323ef47af8f0b019e05dc01880af03824ec439e426f90c6128c6168c1318323094287861f0d4e1c2444d889f113a2244405882918021a2421f845909aa0d4c1dd8be304d710845f840918cc6196c36c86e10dda25ac10f88630ad61aec0488cb706da021c06180dd01c210b4219826b04da3ffc8078537036a120c7b5836705a609ba135c0430dda1aec78c8f271e7e3b840a382290a6e00bc0da84831e2a0d9c79a82d304d63cc21b6c0430dda1aec09b84c102ba054c0ac8f9d1e323c9c7918f151e7e3c44067822905a614dc20680311a72346479a836d27793e76376826d1ffe3e948078f6b018e14dc20682d308420d9c1374cb78cc6196c36c86ed0bf617c42848cb7285610b420d8087071205740a98023004e3bc60ba81b8996f218c37684c1010e10cc27e8f3b04da4032137c0431ffe3e9480390090452051c01a826b87224ef2048c6630cb61b6437086ed12d6218c35d8fe31fbe3c7c137826b01221c4c45688370ef232dc7fc8fcd010e037407084331de23e846fd8147015a4eb265bcec50dda3acc2868f9d1c790246431855b0dda1b840488e9f1d561a9c2c7884f1106228438485151f3a3882048c8630dda1b8435d80911d7a143c7fc8fcd010e10cc65b4fcd8dda130429b8f9d884232de27e8ff490c713143a1c437010d0246064803f0ab61a9c2c7884d109e2244441886311421c2428d850f0e2e22a44448743017a02449ec496b8ab62a145678ab5196e187c3538933133e2a5c107850f2086163a3ebca5f0da63d4c2db85cb0b4a249c54582f705fe15ac103896b010e03843eb496b93b23f344b547d78ad6081c2ad86e10cda198c04380dd086e10b42198fd707163f6c3eb81251f3a33148158cbc9fb73f6c7cecfcd1f393f6e3768cc5194a146c63e4fd78cda198c7ed81250fae142424b942a8faf0b743048f9d1f9a331465e86a70fad3f3618781f5064e3f327cecc591b3207d47eb85411f39310e35386af1a811f5e62182510dc24d8c16c87bf0f8e22443f187d7114e0c0c1878cc50c3e1c229b1c6ed0dc234846a08ceb0c3e1c241db936298870a1c1458c428f83220c3e04fdb8dda19b43319449093a14dc7ed900f04ba3c2aa24c66d0cc6142424d942aa88f1a2c43ac88310ea195a3d9c8910f65511643e881ea88722243a1543d838650ee40f943590fa1dd2a15c6ed27663acc71e85171d314ece9d9942b1cf54ece28c851d1c4140ae353861f093a40ac24d5043a7ca1c22815c50906d21c249f2858c9f5b505c3ed4f538c7a297a708c88b0e79037e0ae80df010d297e2f88a5f0c7d32de00e856b0862152c214854f140a0d845128a4b06a6146c98a4a8d862e277252fc65b0cc60cb436b4927951619ac33185f10cb6384449385bf0c7e15fc36b8581048e038c01e80870036091c17b81fe924f2a2c2f88a5f124e091c2e5863e9517198c32d898f8b920eac36a492794be0cb452f8e11151617c431f85b70da632dc49382f7131e0c74629498f86264eca493d037151a4e547f48f53153e263c10789269ea740dc9c193a7007a3d4c815845714712a3607084371f5a2a342a08eba996f1bb43708ed11d4e36845538aa91d92021c17b861f086e10b42198cb71d7238c46f682070a1e0eec3078251061e3f349fb825d200529e6070808694bf50ec5458e110cb6198c36b85cb0b921b6453c8a5f154e2aa4a144a5f8dda0a04a1e8aad0e1a50fc25d903f0a8a410c28c8a6114be021a53cca8b1c22196c33186d70b961724a1a8a7903760ceaa1acaa7155250d2a1dca8b1c22196c33186d70b961724a1d944306220c4c5c7543b9392271ca1d9435a86a021aa21c66f0cb64ecc1638039062e2aa40439429286b038419d53b3996e0c6457e4e1195163842996c63d0675384617f86630cb61b5c36c863d02ba0cea545c6ed0cc6196ca1a932d064e)) (q (ReplayFast.packedGroup 6 0x21bc446885112ee1bc4492497792ee263454e88b18aba22c24bbc6e30de31a0c37848b18c461abc7cc479f8c1a1b8c4e3891112ee272c2ad8683041e188c357858f2722212a016c21b11621b8c01e865b00d2004c03b802d04323c2c7a9890512be25044b1855b0c0a094c1458303041e1abc31187db0e5221bc3cf894a9ea701a403b8013043622c401682191e161b8c01e865b0c1a3dac49289c7153a093c78c855d041e1abc31187db0e5221bc50e879f8f3e214431682711ea6163a7b5c21b116200b414286e31f3a3dac4884f9d843622c401680130c1a1a1c034807704321b8c7ce8f1927221f527cec1f51e16086c458803b1396083c192928e9f33083c2c748b1862e0c744a0402d92761834371803d0cb600b435d868712ee2634458890b04a60a1c78c855b03ea1f5444e883f0f1e1ec42b9857704ca0a8c1548235073209ec0a193bc9ed709447b583028e5f1cbc3ea4f6b8faa22747b54f798cbe120436c4f738ab620fc3d885730546169416e86d69ed71a0c30286e3271d3da634186051ebf1b8c3784f0b8aca3c2a7a9c5a51e7f09dc31f4f358f6e1e4e43787929e630eec99b4f2d82fa3e1a793c62d0c7d3c8e903917f02fa42fa78fc6230d5e083c3944f1984a64d0278ad205217a05f48be4f1187ce0f52785c5b70d66256a77ecee1041209dc1384ee18b6e2a2e315863e94af111428c84d6900f21bc403498992d2430c0be920a92d305dc0c190b290e711fc33b4805807200ec4c4421b94ae20142db8ab30b4a00f432d8aa70ab600e40348013007601dc498821b0c462a2c4ce86af041e3f0c948918d0b1e2134448887312d20bdc19582c292d316dc559899d0d5e00f432d8aa70ab625a434582850cae11545244e75852e19da545c8050b6e2a2c5594e198dd2094c1814a9385462116422886f0f6d295e40285b7156600e401b8069002600ec03b893104362a4c4ce820f231a434452b923c9bc3099465bc84311061e42549c8050b6e2acc4988a8b8c46169401e865b154e156c01c803b152625a434982f705860b244ce830d05061abc10789d70b1e093c3748a8a952700f432d81f5154d2a2e7d6830294d74f043ed4a5fa6ea195a3ccc89d0f3121860fa8fca900b00ec40288610aca2acc034801300ee24c410d8fc1041e2672430c805007a196c4308aa694af060c47c48618cba199436b81f505ee25a2427c2251ff520164ce884f0cb201a4009807714ae2a54402886115652016565869312d200f432d8aa700e601dc03a80790b124e540078069002a00ec498842914460e1c060824f0c1207d44024a57909e1a4c4b48a490cf2196401e865b154e01a400980770432256c5598acb1262083c03480770026086414286e50d56189c52f82d70f861f1c43787e30f3e229c52b89f90c7e14543168a2294bf00e401d803d14be4a4414f919894bf156c01c803b14be463414e845513ae195c129937694bf15b414f919e92b718ac2ce484f9596213c511862d0c7e10a454a895b0d3a1acc35a8ab314d6267430f851313f2228c437879f14af187c13b8931041e093c13849f98dca1c224adc03d0cb62a9c4278a23084210a403a807901221b54264895b140600f452483530a6a141c98a495b952a14242878513150629ac28393c8909f213c28a851d152a29ac493c6b509761b52433c6a92795213e01e865b154e01a40098077109e2acc35988618c5608642ce484f8c12003c1fd806900e60304498801300ee162410d884f133a01e400a83fb00d216241c386a7049e189437280370076083c40293bf04b6097486e484f8d4e1824498824f0c4a1b94186899d041e1ca49e789d6900b1a9c31286e5041e44f494983fd0f45196e2b1865a8dc3213c44188048cb71a442df857e8123024452f85b70b4a249c37686e110c210c421088670c0a00e401d866f0cb6256c4c4c2f70591219e5418acb13ae2acc54a8a2304a21a9c30f86090a1e0eec9fc8891113e1c22430c5b70ab61bb437088610c0e26245418acb13ae2acc1db82510c3e178c433886f105a27e42148a231492146c99a49f9876e2a5428793351491262630385a50ab61bb437086831312295a4adc6830ab61b844ad831d03ea1bc448a857293df21bc4224861941227e44d38a0313d6187c12886050d060c5c38689ef0852278428d83bb272221824adc96f0e1a256a52bc9b313ca293c51f8a2f062e094430f83b727e126263418605006e00ec01e855b0dc20d4c2b88efd1fa2210c441889304c21bc24b5c61f0b191cd643e873500cd245642188831125207e0a880868eb305242a08397039250ec25a4663903a17c64448758898b13140434451912221cc32b4091924e024452f8a8b0cc6196c31e85f10db2114448a82f7064e207c18b831d1285207e33680490cc6013424e804b008e40dc7968fe9200640c440f8f72922b198c32d93830db124360e194350eb9207e136846d12351d4644587508e7b195c37893c310e11146331865b1516249c52f80910be21b6434185b70ad61bb437086bb0186038421b843306ce13f4830904f1f72150439e845106a637846f38d4b0d4e0bdc632828706264df239ec1490e7a207c43e88638eea072239ec397096d17ee3ba81ca8be318f42db85cb0dda1b4c2f8806b0186037421b80d7086613f480690211e763c1c119803f0116) (q (ReplayFast.packedGroup 6 0x1be22bfc5c50afd4ebe4fc93a588a2227a9ccd3ed10c94cf630b933ca72b0d4c89e5391876648129c7c027070d4e2e421882aa70f055c08f537d81ee047a3d6c7330f5a09f29bdc5a720df181c83753778d8e1b0c97f5291a5224be289ed13d14ad4dd644f93eb14ad4dce9e28f5ea6c718347af535f846e08a43845225a44a1b1491b53538e361d129a7c12b268317c4391533d8d2a4d6299cc61b0df14cde2f586f890e31ab445188a1282e206c43884770b4a4cd625186dca6670edc42d532f8ae21164995c813108d4ca630d84f90df14c8e1299322a64f0f3427b84eaa6470c647af9413060d4a4e30d86faa5231b14991523d8c361bfa905c445076e1352903c4f509d54816371825306324fc28e5c241040d467e34786d6a3330eec26a513d88b244a6407882aa1a316942b850b38a46428622384eaa0df0d4c2b84fbd84a60c2a7ccc24f10d53de619f83889ee720ac26b4f198e321c8a52bc3b7266d25ae3458f728f4718a43d147298c521ca24b4c6e727ed22be3749424915b1b9c9e3489d8dc64df244dc06d1f3122461db938a905f1ba4417488f8dda4caa2e8c5d126f515fe2b1857e91171ab4a06483b8dda20ea444c04d26791c9e30787269107188499347098aba1c22440c6e51f7921f63338f7890f706144b448798dd23c6243bc041113521c62ae896a90df1b9452b486d8dd2509a42dc6e728210c1e37483068ae3156c2b841138062044a2c6c55d0b1907de01981f686af00d41ab4355806a0d521acc03506b102be01780ae825701040954129808204a2096c0410259049e0208126822f00c408b40bb807e02ea05ec03f0179084e0218212842b010c10a42118086084208cc03102310d6e01a835a822b00c408a48598dd24ce21bac04506e90dde022837686e701141b9437b808a0dea1bcc04506f1163e2ae858e8ed722443b5480d91222032420c89110811d3e44e874e909722744254817913a205a3dec89d0f791c7e436871e8f1721b43c5474190da1d0241ec86d10b51eae43687aa8e9321b43a447f390da1fca38ec87d0e391fc643e88588f1321f43c4475d90fa1d723f1c87d0fe103463f180d08f8f1f8c3e347bb8fc61eea3cbc7e30f2d204e41e8812900320f4400476f907a1dba435c86f111d210e44188808f6b220c3da480f9106203a3f5c88310851f863f087ea90bf1f8442f48258fc2209242ec7e1115d1fde3f087f6906f20dc42e47ad906e1eb23c6c8370f191e0641b878090d320dc456471b91161c6a3f3c88b0fcd1c66444871890672224419478591121e1232bc87b0cad219643c86568ff321dc32b474f90e2195a2f1c86b0bc51cee43485e28e7321942f143c18ff20f02068c74f01a1019e39d80668e671ce403347318e66019a391c73100cd0036391800c8e3f1c7c00647218e42003238ec71d00191c6e38d800ca0c3189c372816904a64d7a3efc7df0fc6413e45389f886071ba4181430b8dd20c2a182c6e906090c26374830889b31b9c26c44dd8dce137226ac6e709a9135e37384d689b71b9c26d45738ab615ca2bac55b0ae915de2ad8576a087183c9c34345809a0d12203c04d080d25de2b38976900b1a4c402495b8aca256a048c6eb012140de0269422898f1bac263503181b602c2815c56327f9408e02693b6a0331bac9a9500f8dda4f82804c6ed275d105e0268416a00f08e49d2500381424e8208dc03902353ffe04a80b08433012c10c421d80960872110c04b04410e260268388871b01341c64387809a0e1a1c2c04d07090e2e026838a9ff30134994421f8096087a100c03b040113be37684ee89db1bb427644f38dda13ca275c6ed09d513c637684f08dfb1bac37e40b5806e02d20f3c56903cd0d262b38348824300e4090411d80720472060c0470181168e2b285a29fdf00e49b94135809204d2059c037016502de01b80b6823f00e408f41238072048a2c0c5630b0116162b185848b4315942d0459f8aca167a2cec5650b39166e2b2859a83ff00ec0ff42078076081a101c03b0405081601d820486c300f41b0435f807a0d7a1b2c03d06c90d8e01e836286cf00f41b345838ac6160a2c3c5630b0d1c0637587008dff1bac37f46fb8dd61bea37cc6eb0df13f463718fd08f3f00ec3cf465b8c22196a7f4c6ed281d3f8e02593fa901300f499947198e3200321a3c3890ace0d1c33b45f9a142457c0be91ca820b19dc08280a488971124225802a814b17e42fb80a527c50f56013801f07a91c2630f858e880b1b9431284050e124cbc4044407880e0d161a283869fbf197433286d49fb71a442df86d49faf18240fa82649fa31b9c3728eb29f9b1ad431685650b6e50527b5cf6b1f87013424c4fbd8c461a9c3844ec98ab615747644fa58d4e1aa47484f539ea614542898e149ea738a428e8e828aff1a449a7857e8dbf3d4c36f4fa18d6a126c32f86d89f3304c42608f989f3b189c30f8c249ed71ad424c8f6b09353e6635a849909360e7c7b5c347070d3d4e28a850f1c411b7e714851b1d3d1b7636e86590dbd25de1d083a70691131626184c490a305dc0c190b68fab47140c1910c8f3f01bc00d82028de344a483b817d2225086e17b82c2805b086c01e865b007201a4009803b00ee00b434982f7100a0b0c141866904320c3436b8f0b0b4a1b8c306879f04a20c0c3ea87db113a) (ReplayFast.packedGroup 6 0x80aa2cd459241554f621b854b086a4e0c36e488b8aba222aa9bc68f098d54b6425888ca27b111c24b50d187061adc24b45fb8e6a17ea571c3b308052b7e1e3900e95b7148c8044ad98a46481a56bcae90de72b548688ad90d2e2b4414386e90d2a2b8c56d86f320322b5c3478ae72a5a13dc56f843f076e5502868c6f320e7184c37f46f395b21a54571855b0d1e2b9c34b8ad115b6197ca8c830d0dea1bcca96913d15aa182412881f520e620fc3c7857304ca16942d3827715162b92839c6e92a324d943a78309087e10f40b18adf15ba148c2764ad9a1a22b9ca8c933915ae54b430986f90df62b6c27b830d15be1b9c21f83b715b21694191913d15a255048398ae326b20d2ca9b860f2a795506a8c953f8ab6181c1a987f92a7b1ffc1ed507383d207d42c08ae295b3184c37c854721a22b9c99c8ad70c262b6c37c86fb09ee2b7ca9e8ae3076e10fc373952d2a322b6426a93ed06462b4456a828710ca157483985b315c954f61db95192a77181c1a99530aa731b0c22c55378f6e204415186c908b154b634f8aeaaa3f21ac3fc513d864654b456850d1a6722b5c56d90d106960d4c32d8ae2a1a34ce456b860f0c261beca8f84f715be2b6c99c8ad721a22b66575851b08522b62868c3b7087e1b9ca8c84d5227a20b441584a313de43443598ae515a6513c142832315a14346a8c8fdb0daa4344571553590020f6aa99c9ef105954c62b8952f87b654a64008846aa3f4ce437c86fd0c06185c1918adb15ae2b8c1a9855b2a322b440fa8577107e27bca94951f09762b7421e8aeb0d521b943fc952d850a2b4aa95c245040d547e36a951f07520d9aa94d5190d3a1ad45758add15a61b9421e82850e9d547e36a86d90496081c9555519aa32547aa91c3230df95466a918ae90c2e5462a93c5b50db554964038402aa471a1456d55218b7e543aa8fcae30d122b6aa8cd51928f22b42a8ec2510605546e30d9478aa331a3456d551783b60862a8ac34b07f1544e33482c4aa23148c24b550f85ee1b72a86c15909911f1e458820f10a61f1c16d550b8b9600b404355098b6e0e2aa73d4e706bd541e36786cd0ced04be012801f025e52ba07fc0f70af103f609a80ff01fa19da3a6c3730fee1d32a82c0e7022d15e60aa811c87df15e41f78360aa070094010817509f20c92a03c15b01aa501a31bc6370c621802a80c183022953fe0748177022950f6032806100ba50f425954fd857a047aa7dc6990b0d53e63fb8762a9ef041c14f84570592321aa7ac045008247eaa79c12700160842a78c7e10ead53be0ae84ce8e031a5c38043e987d20fd430054ed845e00cc020813d0e6d53ae20880c0a9d3505c3fc54e78992107c1c254e580520802080c1010ced538e0738114a9c3153c264457b8af6080aa6fc0f5023953762be8362a9b70fb41af48358e9220d2249c40d09260e12a6cc0950165535e3c08754a9ab0b4c0ec8214a9a7022c05e80af1c221d12a68c0ef02de04a43ae8766a99f0f3429984f2a99b090c10054cb827652e407787470eba04a2a03c03d280d53262be8366a98f111c24d54c58a324182a61c50f18095306344868b0cfa322aa5fc445087a394aa5ec6e70dca3ac2a5dc0ef024d52e604780bca31f00c401a8033231d52de82a8ff10b1641aaa5ac733106e16c2a59c445087a3952a58d4b119861a3473854b18cfe1a0464754af8896126a139c25304e53de61ce8f78a95b056409154ab8f264d0aa54c55b27490a26056819083d70a240f582a8a94f129408894a5887a1172a51c0d9016d52862c3949f83d24d0aa4ec0d3016d526e31389f8a93304441525497a816220c40187faa92b08c439b54618d0a5182a49c32126c71a149b154738c0e51ca3a0c7410ea552461db83e2a91f0444230548d904e1da2a45c68f0da9522618681e90555521e0f4834b0b0d521603d811ca90718bc35b83830b3552060fa868b0ae551fe2f0830aa8fb19344fc547b8d4221d2a3cc69706461beaa3bc5d51ebd51d621f84d6a8e70d4c2bb43cb87961802a38c31902d24e32a37c4bb28c551b635b8676a8d71a649ac45a18d221682a34c5dd09a95146343860d28a120662d288b0901b203440c5467812600aa9ecc69127b120be0b4882ea8cb1acca2b54638d6a515a9dbc687276d51863058f5ea8bf129c23c545d894e1162a2dc60d06420992a2cc60b26e5515e34982f70db1515635b859ca8a71abc10788b12833506416b5451863a3d7aa27c55d0d5e21d27ccc6291f315016a0281c0a89b021404084d0a897177c9cc53518d264d42a24c28b06094e369c68304a8770a8ca1ac7bb0cad50ae11e821ea84f16942c0531d88da4c729d8c43d276150963a88730a8470a1c184541584a20c1aa08c43d08b1503e04b80b0a81b056c0435207878e481a2d0c6b30b414ff63b7818ca7f719dc9fcc34306bd4fde3468874a7e327bc2b8481780420a5a23bc3530c0e1a2421e84591022202c4f788170ae211dc2d283690b3516862da85a0a7934fb426b45a18b3616842f2902b27914f860ef81fea7b31acc2da86d50dae128c17e847706d2166c2d085e5279308640ed8580a78f0cfc1c253c58c0e1294344843d06a611641ed87ff10214f0e33e8445094e4e5299cc4fb26714efe11f8218a76f0c7c7af435586aa1f8403353b1894e11da2e2c6170d2a)))) (q (q (ReplayFast.packedGroup 6 0x9142bd55fd82ba57f2157c243055d57ae2a595eaac47092cb1155e9875257a2b10c23f2c41578e1e695e2a9fb055ca7e488b8c42222a249c39f09254d7e1208200a64f1a9c9af45258a4a4c9a384c6a70e1121de09c8876ad2708ec10e53cd8dd24f32acec0c904fa56743d2441581261052a8bc2392a2d5a460aa94deaab70e74aad55b181a656c29e3c39d278d101e1cf8406812317a40485023873a408a803c03b200d596e14a965aad1f060c8d5568d82d21362b45d6190b355a2628d84d8ad0f16cc1f69358ad0b174c30185d50c12395c306860f1cba370434a84c7265251e41868e4b190a35b45ad828702d20c243ee93ed09b2397c28d968388423802b40d421061159fe9f389f8acfb0ebc268542d848e50b2b3dc361004602cab3cc24103fd12362468134acef11443df82d6a10f055c843563186be58c41b1567581ba02dab39c3ab099959c61cf840d0715421e84395f4a8d707fca358200acdf1a442c0566d8b2e0e1aa64c3a9299159ae2be8202acd3036c7ff4119853e0462b33c0dd07e65362b32cea10e163a7aa84c40d0906542426756638da60ceab16c1592c5a0472a6ec20100525372b30c7810ef1597e35a84a0acbb0fc4b0c538181ae03022c9c2492701028605180a10c01103e2c9840f070d580606e9600acb70a4c0155659867e536ab2bc0d708710f0e31683c30c2a1802b2ad59b0549594e30583b707b529e60a78a78a8730a2c16d9439060559461d983daac9f1a3c99c564d8cbe199c36c487d89321ad443e8496ac97159c2b286710cca125cb24c39f070d218e0638862ac8f1bb41fa80951fd2025ab22c5b70db9590e18b8b28ac83055408e94df01f213c2b1fcf531d8958f6315859aac77199c32f86d4ac7313c40cb84eaa14314c48505637832a068c27754e38272538ab1ac7372c67208425a4103810a0204264410182060402b18c6190b0158be1f480b2ac5b006400881590756021ab15c6b526d956ee1cf8411070954063fb80669c230374add434f8116060c02f8e110ea202bc1a79500ac5353e41bb562789c61402b12c01f0161588e0af86d3060158862cb821cac3f057c36983af0999587606c80b0ac37044c3a887730381586619f839d06bd585e1f88438ac2b0e9c2645613811a02ba486c13b121a04a2b08c24b010d583e177960d8fa21d82b05c5eb083558260459607818a02f2b02c5bf0c2218fab01c3a1070958061f880b2abff09149cd55fd8756155426755fb81ea575aafcc0110032021aafbc00f002e021a9d5d3ab023957d607b811cabe701ec03f84d0a7574eac07b4355808a0cf41aa42af855e080aaf8c24b0b990afe08f82b1057e19daaf7c33f06be12247bc83850d66107c24f55ed85724e1aa7fc14129fd025e04b80990c0157ae1d58153090e1322a00c03103961dcc3ba87510e6a000c08a44b7896e500417855e98afa0d82a6ec3a929b9555611c9554abcf01f404280b300460d7a3a9c0310ea50dd619e858b06e9105606980b08817102c20a8600abcb0d0c1b255e38a6613aaaf0c46d0251577e074829f0225577603d80830c2a10e2aedc3a30b2e0d12a4ac033027e01041cd9494abb3008c06055d782b204729b6c07f26d9575611281d903ed574e12582430b0155be067956eaba310e4ae7c61507f14e060719380ab9b00d41cb8736a9b70e94a6d55cb811e02ea843c2bf2aed21ee43d908702f6424aae2d5c5030e05ec77455c988da3e12ae3c841109941d6835853d20e9532e06394ca9e9b3f2c7e3901305423d32adccf47028a3eca7eec13901ce049a427d5b9109e3f727acc14902823d623a9c7370ea60452ae2cf8f02f23be2ae1c7370d921f3c17855c182b21342adfc3a706c556f60a680f302393f2e7e58f5105363d227e5c29d053e3f2aaddc3f3016556e6118822b1f8156deadb818502f63d12adbcf5102ee3e3aad7d5af1df2060c7a855af830a56baadac01700d602caad9c2bd2ad156c604980c0ab5f061c77255ad8ebe04a27abcfaf02ee3e427a1cf5708da3d0aad5c86b0fb60c22ad4c7ff07c1569e5b08e5102d235caad2c1550245568e3b787dcab4303d4090559f818a1cdaaced443017555a62b185692ad1566e9b287b0ab3315b47d75597827604a2acac04500823ddaac9c6650ce215942b3849d093610341c35591ab221b0c362901cab234094363906aab1f0ebc2e6558d8612562e2f084daab13158c2b482450405561e894845ca65f181c1a9932eab0b3ebc22b8fb2ab073d1c2a08f58ab0305a4abfc50b088a135aabec5630ace0d8a45fc8370e6522ee45d88bf010d22d645a88b7010d55ee2879060aaf30b4c7b14f619fba3d8414f9024aaef055c091435b80ce1f841ad5575a0b22bd2ab9cf0503063d6aab8cfc70ada4052ab7c73510c555b606e8438931f199432e898eaad705cc0b893e2aad3090c10150658d1615b415147d790521f5a82ccfa71f360a7c7a34f81a0b241942368f80aacf197437c55659062506c182556387761362ab0c4f11d39557e28c850f1af555766bc85131b0d2a8e364856d1545556e19f8362aab3123c24a8676aaaf08f410e555583b607faaa9c155023d55462d193bf0b35553e2c3824526b1553631d86350c01552e1e384f509dd55262d99358aa8f111426e5545a706021c2e586dcaa870f1c2755541804a) (ReplayFast.packedGroup 6 0x5f3634b8323098d5f2e14382a8af930c8c9c2484583ea520442282a8af8f410c6a557c582c613caacdc28704a207d4184959b05515f0e05683530c125f063ff83e4af1b184ca3c856b20e613e4bc655a3ab46063abdfd769113e27e2bdec6a32f715eee9a1948708b15ee633f843d094e51063a79440aeb7181c1db855b0dca19fc31382532eb64fd4361883f20dd5ede30497b2af6b117489484d4af670a1c187951d03ea557aa9cc3532a7241ba9bcc28704a21a7c372855b26f15ec69b2883eaf5f16cc31f57ad8c520ecc9fa5791862e5e449b1573387765ccabd5cf5f0ba65aca35fc43f022219fc143816906221afc26d85e10bba297c18443c18e3a0f02bd4c61126b15e9eb5b835d86ba0d22b4ed69b2d3a13aab87c55d2e1d5e962d39480af47187c2c857a19f32225235fc2870cfe20ac41893ed101e1ed4a0d845d054a0c2435f85df10c95e7e33f843d094e1a8c8198874af3b51ec415579b8d2a1602bcac3cd2f295e6659c835317015e5e30986f8af2b14cc27757938a624022bc8d41310d95aeebaa96baaf1f4cc43c7578d9bce3aec5c4904319615d3681a974d21f15e2e0b19348af131954181568b8c565a2a9f9c55d0c46083c9f9578786965242baec55f0ac25d72b45c5b32d164d62bc2cd4b0b8a5e0c6c9835325e15e0e1d28366af034fb452b577f8ab6297a91ec4f924795df61078590aef7146c7985469a7d651a2bb4c6e9268a5da2bbcc6272ef14f9e9f39198aef318945f64c778a3631dabbbc3a709a15dd61d18498aee7197c2505771893612642248386aedf15741dd970eaedb044459448af82d222babb5c65d0df55da6ba18450aecf182c6ef542783d21a54a135765a68204a2855c189215554560539514aec720b4ba95761874e0d9abafd36b2ca15d76b908128aeb70edc21f855b0c0e0d4cba78738aeb31a5430b8586aeaf4ea424f56f3887e5bcabaac03d0076161ab5dd6bb2dc95d4e2868f30a6ef10fc9bb575187665c62b76c43d2dd9517e21e945eae9f203c22c547b8aba51ea9abd3570b015d3604b80b4ade3223441396c9087e224c40788950ffe5bc4a48574bac324d62ba4c5f70ced5cc614586852e615c1627a9704a7d30a4c9f45747acb619daba2c6850dc610f4b7757438bbe194c1815731887a5cc2a63c4bb0d6a531aba0c17d21955cfe1a99650ae7b04444b7573b887a2dcab9cc3972c695cde359859aae4b128cb925735876621aa9c8c60b0c524e42b99c62910d55cc6358889c8f171e2c3bb572f82d25b9ab96d365104e10fc0b4970a8b47012c02685a2842308443c5875eacc359840fb572b810a0872b73c43f2dcd5ca6018803508c15bbe2ae96ee81ef03dc0904e75804e00a473a572790261ee2995d32b0aed5c96083845cae4718242b857218e3e1d7ab8fd52929215c7622c971b90262192b8cc55d0c4221aab8bc16924d25c56a108306ae27111c33b57118a4644f2b87c62127e95c3664d8ad9194d5c2e26d85e1060d517621e945cae134d94405526982d25b228d9d269030646caac6c82726ca5632b83c5272d355c16293954b2d364d9aa46d6c9291a063ab81d2ef2aee46dab80d6812d915bfe0bb9226adfb5bacb7dc7d92df3136cb7bc5dd10e95bd621f81692de75bacb6456f182fa1182b77c6ad10e91e76138879d0b1d1c863c08720addb129c22e56eb8dd220ac41888752836177c18556e9874e0d7ab73c3bb09b54f4e1db93d2adcb53ecb728580a8bf1a8ca2f56e587520d7a9cec61527395b8eb0c8582adc31adc4ad56cb8aba5b2ab6fc0ad0c1e099ab6ec3b307c55b6e06d80b2a7a74f4cb6456d9a36e43ec0c1926cadaf183c43556d5831249b2b69c15729bd5b461078cbcad9f0eec26e534d8d324d32b66c55d0d5e5b2e1079676ad9310fcb6256c7a44e49940bc90f2ad8b0edc26d56c3812e02cab60c185030e4242b5fc74f107d5af606d80b686830d041b2534d8c324d649a68580ad7707ec01545858d2216d42d085810b0a0e7419f861906bd5ae692e91a702ee4882b5bc04d070200aab5ac0dd1ffd5ace21f84daad633ac471d85171d2d5abe0139630ad5b1b9c21f8450ad57020411e811d05914d360fd934caa9f161caa781fead531a7c3548e448bc70edc2f1886b283620b44485513812a02d23e1c2530516083c16b827127821f0a81bc6592a25105e81b841709e15a9e5b080ad1b895a9634f86ab1a115a8e30286830ae55a861e384eea7d319d414a93e909e55a7e27684ef089e5a761e9802aad3711341e884eaab571ba4ad556998c0e156c0fa824f06364fd43c79342a833083ca0c96978b4e22c277ecefd1e152b662238ad890771bfc2f5883aad0f1e5c44c4743886a1d0aa8ec287061e5472aafc68b0fb61f644f787b50ae61b1415147a38dca1e8aa00c141280112de0a584b6aa171724a854969876e25a2a84c54b2a110d3e0a0834e86ab0e441aa42bf82ae0afaa73c39f29cd0d1e0268346915b0edc456555d8c325a1aa08c68528212436077890ca72b557caae412f80ea04ba3e3c6af0f8d4dde3449394a5234ddc94856958516547208cc143023129e60248a78abbf050caef564787e6591a1bac39906e957be1d595eeabc304fcaf054d3818a534aa03c24b280d12360a9848cacdb0e8cb36566b848a59aa1f7c3ad07dd103e1d1840e8af7)) (q (ReplayFast.packedGroup 6 0x5c762c095172e9553a62ae94e911615bd60e88a8515065bd429596fb086212f42828556adf709fc3a156f5950a2a0c19d96eb85ea0bcc3a145b98b721adc315837d0b355b8e2ad83532e39261ead881b888975ff4a8e8b02851b1584146874e8793112c1e497a70055261622386ed0d6e1c7cc018496895f0bd40ac82c685d7053409a42e98cfe0ffc4c389852dd60c34b71832319a22c4c61d82512a3a044414387db0fb21f743c9880f0f6a1dbc15282a905d60ba40f481f51a4a1a5430b85870696118c23084af087e34749948ce5015a5b7cab78190add70ffcb758d1d2dc62c4c37e8c3b1a5a1b9c1ff869f0d7e3342b75d6e307fe4e1491e8d2519ca184ca3c8b13208630eab71c3ff2fc15aee30886992d7546ae1718111062246aab2ad7fd04a202b430787db0ffe1e4c9a181e90b0e0d2c1f247b3affa5f0c3ed43ff8f660ffc352867f2dc51bf619186fca6b70444188965510f11bf634b947926b61bf2b71cd9b17123a84374828b087e05a46f3d6eb2df6562a3d9c3ff1b360a2c1ff8b891bce1ecc30b867f28f24e141868cb105c60444b2a951ca6f319fcc024de79bce184c9bc5665a0de10f4b5f53af84a660426f3d37907fe19fc9d78d9b18363aec374855b2b8e3a14bed8de70c0e0d4ca9c97e31d7e20fc2b885a52f1a18ac9f753af87fe2e229bcc67f07fe366c5c48c1b1d763b1414583191b0f094c5d5c60530211ece1ff8d9b17123b1418c97312fe63a1238fc56528d90ffe1ff86e50d4a19fc30994790e3e1ecc1458d8717560b8c1888111054a1ec49b28879289205a46074bab851632745d5843f02d25bf49e64d8787fe184ca3c86a50cfe2dd457d843f2eda4de45a58b39884213fa3d9c3ff0c2651e438f8bd118a2361c31382e3087e1ecc6ae842109fe41cc19397848e3f19fc59c871f05164ebc171831102220a943d893652ff94ebe14583ff0c264ebca3c8c651756094cb7187c127ae5994bfa97fd19561f6c31587930c7e09dc18a96deadc71f64bfe56658b4a19fc3f587c127ae41bcbfa8ca90b6632aa38fcb3907fe184c9d7947917a2314438f8d950c56599431f83292f8e4e146c956658b665f1c6c94b3987fe184c9d7867f16522b8459c828b2cca1f6c3ec89ef282e1f04b7197f50b4a2e0c83785b31701599630994792cc95b8e309947915f60b8c35287c127ae0b5cbfa8209170618ac4ad863f0cb20ca42635665aa3a2bea9d7d329078e13e432f901b035e13c280dd7ff0df10ffe1ff86a50cfe406cbef870b05162e1cb7a8de4a0370ffc28386e50d7659943858d991bca0a2c60c82530c4e406c85097eb0bd60ec42f993cd0fb61f64a0b87c12fea3af4b718eb90ab6181c43543ff87fe10fc352867f2fbe1c2c1458b8702d25bacbbd84211c510ffe372867f07fe59943858d9918322e1c75c828b20365fac9d793cd0d32605a80dcb870d76127c74184a72036571a9d7c28b078e5fac85093cd2aba1f6c3ec8ebd282e1f04bfa43ff8dca19fc2ad980b2cca1c2c1e38d9918322e1c145825307fe571c74197eb201e0c2c9d798178fb232bc3da981585c6604e08883110549571e129828b0d4a19fc21e88750fb24f34181817f2f714ebe129828b152a1bb42ad86a50cfe1aec0b1817102e655ac18587db0fb2505c43a9697087a3af4741862b2ff251b414996b687ff30643138d9905160f1c2ad86e50d4a19fc32f83ff201e533c7418f53087a4eba1ffcd991832094c1458b870ab61b94352867f02c60c2c3ed87d9282e21d4b4b843d1d7a3a0c18a83feaa735a5cae3937aaa3f19fca9c50698dd20c3c307951f0abe15840e38fa8a037156c75c855d1d7a18acbd785b3065a41a4362901aadc71adcbfc85b32dc56046181980fa8263d7ac06c62b2f5d602e54d870b152d60263da82a2addb19fcb765807848e4e9ac02c2e3050a0c7ca4c437f86fe0d22af8c3ad2be15b8eb71895aae9718442d9974aadc7545cb7157c587625f12bf1d36518365f8cbc593ccb0070a4c9f4838126cd51b6223946cb003044442257ff8cbe13aabfec3152d295fee10787d90f820b5abf4c1112b355f66aae84feae975d2c2cf576d8a365f623d9ccd10d4a146c9f389f88e3f3344309947918a20a1417186a50cfe083ca0c82d71b261efc9c287b3061a5db415241c78e3e1ddc0e2c1c500b6071aa96d52d11615f7ebef8d98a013111c27997e920115fe635b8531088e128424b859b2cfb04c4b3e57e1afc234aabfac6a52fe90ffe76284211c52189476283c70dda1594315939d049a1854182941b114e1f743b787db278227bc3ec86b7088e1ba44fc8509084213cc71480a1183209540f0895b0b4a16cc75c855b0c1215c42b9887510d611541ff818f04ba09cabfbc7df06155fce145870b17120c64bf597f306095fd610788b10d8a0b5abf9d41b1132524abf8d3450e4a51dc18157efa79a5fb67d688b0afd7058c80797932fd30f1c28357e786325cc2bd7c6112f5d5f961d68438afc71ba47158c1b04a65eb2bf0c70b1a595f7e3858d9aab1705a4ac5830a831b02b4b6f818f031a033c08681c8afbb1ba412896d6afb70f1c27c90a0adaf0eccb6b57d98c4a27e444f93eb2ef54dee33f937aafaf08fc10f425984b2098c43557d590261172be9c6090e754de683985c5061a4de45c057d18bba136abe7c697098d) (q (ReplayFast.packedGroup 6 0x19fc38586a505161ba45bc8b7d235610fcb4a889f0fb221d42eb89f90a3610a45a94b7988a6101418686a50cfe1c2cb4a842905161ba43ec87dd27da2de43ed8e210c4a10c4b3a85051bb65f740568f029c6b189428d89f896f310fc56dc1692df1114e21486130646101433f830d0d4a0a2c3748adb1c6a5a543ec87dd0f6a1f0442193ed290e0b8c15282a305b207a40fa81252cda1a5499c85870b0258642d285b30d96128c229849928f6142459e8a5716f159b65a6976d16ed521e579976d15f138d618684050646184c71a86f509f63254b4a86a50fb61f643ee87ff0f261ed49f68eab290e5db49348c5ca90f31d46318251015a183c9a183b3290e0f8a64acc950fb25a5264ac67f0d4a1ed47558c949c6b5a542e2867f0d4a1f643da8eab0862325614586e9192a21d421f8c9f0f66318a64ac55b0bbe327cb8b8c6695b719fc352828b0dd22b6c64a843d2ed2227cb4a87d910ea175c4fc85190a3a2d2264acb672eda2d1a56dc6130d4a5a543ec8c950f6a1a54755933915b620bcb2a8c62992b19fc352828b0dd21f64a0d87b5114e3aac71a8adb98e65db464844058e162b6c20244ef89da13bc32f933695b70a2c18684f70646325456d8163060a1f6442187db13de42cc1e985f30bfe2b6429186130df2197c29286610cb25c1c2e281d102e2155c25184b92cda59dc2d293eeacef19fc35286cb05c62bc48378afcacdb0a2c1868163060a1f643da8eab0652069c31f84a12cda54ac1c381e72d6e251c3d9895e992b13dc30986f90cbe149433085c50cfe1a9435d828b0dd2149c0e8901b240e13b4a7285ff02c605c4040807500da0c14b4e82070fb2506c0f387c1114e082416b82e31c6a2bdc63087b3192938d621e88750ab6175c71a8c78a523189471ac51d13f11016202830d2cee10c421486a50cfe46ac44f884d0f7e0a2c225929113f238d428e968a9c6b0a2c6dc8bf10f665fd4718980d1c695a2e70a8dd32d2a02b430783b32b521f6ab3bc6a5061a19fc2028277086210a4bf091ab113e0a2c225929113f214743e18db8a5232dc45a9843d0a3a5efa8d5d3452d293aae33f828b3029101620283248f870944b7d97fc880b2b6418686e9065210a4225840515d22d045a982532d2a1f6cb6b855b0aba4a445c7444b8c4e5e32202c42915b2148c223828b0dd210145f182512ffa1f6c3ec94170f825fd46f986b70c565ebc6f6855b0c1221ac1d890b3201e069c2a7849a880b0a2cbfe80ad0c1e1ecc3ed87d90ffe505c3e0936117e238c4bfa86110d3238d435b968a870b1c2c75582e9070a1f0c0e8840504ee10c4b5e9677065a0b8c352867f089646ac18895a1244743bc93081792445112e14586e516e210f4225830f0fb2404443a5677af3e2c0a202c1d105161b94352867f0d760cec16e95770a4e4fcc27a84290a9e1014b3b83110222604c7a787b12f724d9443c8c0aacef1b945d78c9918fa571c253851d20c5101614586e50d4a19fc5b88ae916a62d0421e84a70a3a0ecc20292e920c609b4b3b53f3a9ca057c2ab47c3870a3aac17493f304fe148c22386a50cfe1aecb8e82dd06025b443e1571d84ee2b6429184470d4a19fc3e1971d2f3f31b430780ad04a25f8c22547c384ee1a9458197f315d20b8c25e81310c4e1f0c24d86b717295c7617191ab2da2048a9f9c3851d560ba435d93f303a65e14180824b0aa642ccb39c5eb0be618fa9fed3fd0fb94fce1748eab15b211941c286a50cfe0cec16e967327e55b4629184470516020c25e81310932126c35b888902c65b443ec93cd060a0c445d756d185161ed43e082d730265b445d756738516112c18a87d90f6a1f0416c82d729325f1c63653f395d22c0c145844b2f6e1f6c3ec8b8f282e1f04bfa9291b01a2e52502c07d00f60c021c2ceab05d228141c296728b3f18ac2d9971c870b1aec0e88527095e09dc13f97e1070a5e9c21e825105161b94352867f2ffa0c543ed87d90ba21e4c407887504ce5bb40c18fa8870b09dc35d852703a212bcbf0843d04a20a2c37286a50cfe0bd41c297fd062a1f6c3ec85d10f265e7c43a826702b23ea40c18f4e870b020c13b97e104a21b945748b410c1e4a440ac82c32a2e153cb8384290c7a18d45a983850766167c9f98b94a52310a431e8b530a3a4a42bf0c25116e25fac6e956fb8e5e5b7a257c4f5240e53942ab865f0cea12bab39c2e92f0a0bd4179852703a20ba435d94e509ea0b7414c828b0dca1a94bd397fd062a1f643e082d905ae5becb39979eadf75f1c6e954e5ace6155a502ceab05d25f8456c8523088e09fc50282f529c9281612882772fe65ff418a87db0f265b7c5028a032df55fce47c88fb2df5539604184bd0262126c24c84290c7a18ec32c86b7206e58649ac94e5070d5fae30780ad2ffa5f8e18a872f04cd5f8617482992f0a0bd417982e92f0a0b7456c846505161a94bd397fd0fb21f0416b82d92f8e28145018742af8f5ff43ee876f0fb61e4c18a8251015a1ecc9a195d50efa1dfc2f8877310ee06340c881652b2d5e9e47c88fb0e855e363128bf0af0b074419d4eab9d565d2e3858d8ea6b74ed419d4eab9d561c2c9ad56f58c56167a9adcca505c60a2c33f8c1326b62df2755c2e90e161b94b7a8b7d1cf6304cae3855b0aba3a9c75586110d3216cc21485810c564d64a8b93c70b3d) (ReplayFast.packedGroup 6 0x51221e4c1d7054a1a9414587c31609075e0eb82e78e2210c417442e5905620c443a941b0bbe0c220ebc4af07fe12b415286bb0dd2546c5ce81d71d32127c61695c70ab6157482e8ed11dae1a64aae41d7854a12bca7283ff2a363acc1e38b9d15922b3456584ad07ae19fc35d828b0dd2403c0b1817102e6552c3ed87d90fba27bca0b87c110865e543b786510886110461682532fea506476b82e705ca1b14210862b2ff20f2471e96b71da218a40eb83150c125c8c435845506a20ef40c58719037e1c8aaa5c28b04a25d7aa72c2a50d4a0a2c26986fd0f862e72257d7550cfe0a9435286bb05161ba45ce8acb159e0744bcf8eb315b2149cb82954b240e13d425794e50aae4fcc14981630cbe10ec1868159059207ec1288ed12efe2162bcfc6a505161f0abcec20f0e515b8612282c2a8332b3c56586a50d960b5c2d28209269a5b847688c2d28323b5abcac2a50d4a0a2c3748875289e156c76b83c91da15e3621f867f0c5a18ac71e8ed72f3a5d4abafc31506115d6e120833aaeab1a5c99c57358612059c38c571d8a1605a4a3a57078c361c02a91c6972a455bf6022804108f5071e0b4816d02d6240447e81c6adf710fc21e8e7cadf3185cbaa56f3a8262162b68c5b30b055b16309947904a24e14186979b176207a49f3969d8e5e4d0ab45c07b087151b6309947918dd0f262b18acb159e37ec662946d07915a0e29184472696153c86856779bde5fa4637566daa2602d41e9900e8e030c8c380565587665d7aa36c6ed0d320a4ca36555f87a2403aa3fcb0518de05a41289700a8771f6418454258696169499e53e7851638629baccb92dc631ba834c1f528750e0e35b838286c30cfc1b044dda68a4fac26e4e478956391a781c5072f29379e31296d6930b14c44c243cb8c5a0f2a390c0330e4257526dfc04300820b6a26ed47f09b9325630597349677156c3038af98dd2189c129886a95e319f414582e303ea547418798090fb128ee29a90d08f8705a4374867f087e379a2c0d37513f1101671a851b27cd0e1602481310e850a96152870b0e1e0e141ff8e5c870b10c4214870b054a1f0c1c28b7d16821a942c08b53113e146c9f58a5716c50e163e182a50e161c3c20284d3070a2d8a3e1c3150f860a94385870f080a1a941458b630cfe0e1421f84d32ed2227c21485808f871c2c15287c32d2a506c45387dd27da1f643528af11e0605a451d843f2fa12bc6152870b0e1e10141c28e5294770a9438784050d4a0a2c374867f070a10fc43a47c38e160a94387840509a60e143e142a5880a5f3c152870f14760ffc642831116b528ee1528a3b061e0c5457a4a3b880a41cc27b9019054a4e14187831515e22bf457c975b0de50a9620297cf080a4e14387828b2d2a5094b4a87dd27da557c20293850516406451d8453054a370c5ae8dbf1c990a9614586a52d2a1f643e082e305b2010434087b5054a039c01884530fba4fb4128870f080a3aac59d8b77076e5bcc21f8a5702da1c140e8906894775a543ee93ed192a321c57a8c5f1906156c51d4c95ad2a1f6440787db13de325457e8af915e210fca8f555f880a131c34b828b2d2a1014387938528f65096a12845307fe3212a3dc527107550961ff8e56907713dc41d44058e1e10128d5d41b114e1f749f684450a3227e42ec84dc8b032d4c71a8b7c880b1604202830d0d4a1c2c72e96952836229c8d58f039ca638d478151ab861a1014385858116c61f0e35287c31e0710a47044e21a84a045a3e1d6952836229c3ed86252522391c56c8dc72fba1f0c2ad855d04ee3994c068e6a9b7f05a41db8a3b0ca2136a2c0c70f080a0c3419185810cf219f434097970dee321499c8c8715ea595462f4b5989ee321251dc16904a21ba41db860f16b1160618684050e1e0c8c51d8581190a1a9472596852d2a5ecca0d8e57114e171471a968309fd2d662f1870509b11606352840523563884171861308760c8c375830d0d760a2cb4a87d92836114c3da87c11086229c15182d903d204945ac8e351b7e158c34a85810b0e4ce42d285b30b825864365835f0946009c01482970cee1ae424c85090a5227e430f8e049b7f10a47814b598c262d647268695267259546df4e2186460c34b4a941b114e10a471051ab880a1c3c19191ab190a1a94186828b0ba21c3c20286e92d2a5ecc3ec8e5728f61a542e297d91cb1521e0b496c4a35710a4186828b0d4a5da444f8323080a1ba471091ab1c6a2d149f8d69502d25bf28d5c6a5061a0a2c2e884050dd25a54bd987d91c9a51ec194980d1c9d38866388e35190528ee51d843b0ca20c8c3878405061a0a2c3098e21190a2d6cb4a84531cae1a5499496551b8138861918405061a13dc29285c51c423c0c3128405061a1a94145969508a61f6ca0d97dd114e370c9488ad91c8538863748c7104a25a5431287db2dae10c462f4a3b86461c3c202830d05161ba43098a3b190a5a5422987d91cae51ec194980d1cb128ee186828b0d4a5da444f87bf0646101437484f70b8a5c1c37c865f0cc2149471082e305ae0824781862513f21424277901b02c617fc18287d90f6a21d4151855b03d228e451d81e726cd3c0e202830d0516380c22996949c430a2c3748c872efe5a525bcc7f90d864fc21c1c3830941114e0fa86092abd1016202870f07fd10162298405061a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d743c494f2a6eb022c05d53718cee04042728174a6af184c948c68f0df138860a280e91c4146663d783532e3d41be056860f26e141a621f8d90a0bb5f543dc4fb5888a145c8cc4eab8fb61ffc2904d8782d22de6286956295e31844c0685b326ad2b361db886a95271824bd248fd8dce5dba443c1832da921fe376939c825f01b409747d58d524a4238fc6ed0e3d1f0e34494728f7f1a9cbd147b38a46531a3d7c68920dd1cf630494808e2b011ca0342af83be0aba32bc2dd29ed177e17996e08b3f16942d3859b1dad14861db83e089631824a4081f5152509ce30a863e83af603ca24416d838e19fc152828b02da075c30885df0c1609cc18c8f5f1126223440787b526ca3aac9f38c0d1762129cba294110d32309c1a5954884e72dcc18b973083af05b40e382a503ae19fc352828b0dd212c4305827306323d7c449888d101e4d949f38c0d1842129c1a9941084e72dcc1398b9089631ba45a18def1baa0c642ad8605087a1cf20b6c1c7054a075c0b6867f09620c642cf86110bbe182c7af8895112622343c987b526ca3aac9f38bb10d3209449a1852110b1177e0e384b106320a940eb867f05162f94129860d3021167e0e384b106320a940eb871105d205b433f859f0c163d7c44a888d13de1ffc9b293e718420d4c9bd8c272d062fcc1d980ad07c5167e1458def1b0e2f92258c1c7054a075c5a1860b0cfe0a2c575825307ff0c5cc08428d981630941b88bf084e710f413941c782da075c33f82a50d4a1aec14586e9031a0ffc25681c7173a37ec283845309623b4430882510c1e167c74c849f087a4174983828d0d320c922cfc79b26964284bc98ed71c7a0ec40b1855d0c4256aa258c28b0d4a0a940b6818d038e075c6fd85070dd209cc21e8e99269638f42ef85eb2141114e18a8b9c838f0a940eb81c7062a0ffc256867f0d4a114c12884b105c6044475587b90f76204c4438463284a1b2a258c61328f251b4b6285a50b6632fc9e787db282e22c45d84453854a184ca3c816d038e0c5414582510962167c65c8eab08a61edc3d88e8d0ffe4d94a0583092f1638ca2cfc4b10f66071a258c61328f2075c1528def15e231ba0e3c2a50c2651e4582830f05c60ffc256867f0d4a0a2c0e38b9109621f64a8e44b18f6a210c15194270d95071e152861328f22bc4582418d854a071c5ce8251062a06346628eab0f624d949e7418d838e0a9414586a5173a2b3456481d71bf614e438a88a909623b44308831504a221743bd816d0cfe1ba434c818d1d3210f4253828d0aba167c76b418d8d32184418a82511bf614e49e787db0fba1e4c3b79343031a14860f481632abe5b92258c31504a21ba413987272f86110c22081ed0fb65cd2229c1111d565c9cb7641c78a720a9438a88a9106605b427b952320e60c340e385c50a72134c0eb867f054a1a9435d828b0dd2149c0e884ef0cae058cad0951305ce1484232843d27e659dc9ba82e3015a43ca173c7d5250d071e0b684f70b8a0a941458b91160a114c1288527038e0c2216cc28b2ff64f9a146c87510ca1e4440997ba838f058c277416d838e05b40eb867f054a37745bf860b06323d7c2e8888c838f1a9433f816d0516071c18c906916f1071e14586a5054a19fc0eb816d087e1c4417486ef0a0a1ba45a1860b03a20c5c7af8893111a21d4413828d0abe3ed40e396c883df094c9e893e682db075c152816d1bba2dfc7598613062a09440569479194e044475590430f6e1ec43dc8ea90f264d943b785c526865b7c9f3819109fe07bc067853904fa1c5442e87ae82db075c33f82a50d4a0a2c374843f05ce2de48348273120223f45ce8b910c260944b80816d02d651e416c947e85cf10fc0eb82a50d4a0a2c374830d10fe09cc18a87c285b30b8c128867f0d4a0a2c374976905ce0c0c3df84b1094e1f6416c975d10e941a621f86e902d249a4a25970096f310fc0eb867f054a1a9414586e927e22d0a43fc31516851f0e5ce93851721177e6fd867f0c0e5cfc3fe87eb20de4dec2d285df1dad1e6e30885b30bbd195e25184a70aae14ac2938e7c8bbf1adc2ef42738cfe09ca2efc62b290618fc2cd828106fa10e21e4c3ab08710b9e33f97692a3a21fc3ec86cb101e169422c834b267909ce2ad96e306a6181c5bc41d785ce075c152827307922e741888eab0f624d949f38c2c8793075c15283c909f22dfc1888eab0f6217469b293e718290f2630d81d705c619fc15286a505161ba437f830d0792044475587b10f724d9440993e72dda3054bed8c0c87932dfcbed973b079112be293845484e7075c171867f054a1a9414586e9087e1afc25783ff095a09cc1e4830f0ba22e4434a955d172e5b2c57545d1887e19fc2ad96ad10ca1d3c43f88130f621b2c8328458879317141e4907284e70a2c35282a50cfe075c171843f0dd21afc1eb978d0bbe09dc6168253061e5da42e883030f361f6c3ec87dd0f2621d49f682670bae5d4ca6982728bbf1854256867f084218fc71e85a52ea64e2c36544af8dd2075c35286bf087e0b8c33f82a505162e7480c84fb0b8a0f261868b910ab641a20ebc3c90e220ba40eb82a50d4a0a2c58283190f865cc4b864455878e186c27c901a87930f240eb867f054a1a9414586e9198a329c27c923d2fb64ca42e2830d1936197c65c843d26aa156c0b186572836) (ReplayFast.packedGroup 6 0x227aa3bc24f2675512e392818d1d9a181433c944b1ebd51ce1908b60a8973b34349831706422cba880c0ad2201509e0c68ecd0c0a1a4c73886791ebe5096be18894a83f0d4cb2a5407a6e63cc2766c6970d263b6434986971d9a36aa9e2c43d27894e9632f86590a561282766c6970d2634f434b86931cde197c7668e39274a10fc757842108524c529d2c28b0d561a5c3498c290dca06342ad86790cbe21d43ec93cd02c6533c757816917313b3614586ab0dca1a5c3498e6f031a156c33c8ecd1d2a10f49d287d49d9b1aac34b86931852189c76686e51cde06342ad8679280e27e471a85151d5e3b0456c8df728330d4c3039654a80f0a2c355855b1146227c9a296ad279a3abc0b1900f07620f1c59d8df6a78b129422c535d8dca18941d9886b0fb6228ca3e8302a62b141caf14ecd8d2e1a4c1288daa9d4b0d4cb8f87c283af0c640eb4e2f8dca0a2c52f93ce9b530c5c48a4da5894a3a5248ac7af122a3d7a6cac1412c35353ea498b9a831b1a646a786931b3e353c34c8693183a0634767870d1d6e063434c8d4f0d263654752865f171a0c6429392071bd6182c33c8f5f111a4d94ba193232722058ca678e2e9b3b4d143929477060d365634c8d4f0d2606347678e631b2a38bcbbd93ed112e524c5c64d959a9e1a4c34c818d1d9e1c342148eb69a9f353c34c818d0e16399a51dc3c709e50e0ea418a3b2cfa0e0a31cc6390c01362e02280430f7d35fe38882e89a9f063434c870b1a9d063634c86971da21a6434986971d9a39940c68d718e1e0ba20c6c6970d321a4c7668e651b4206346994d618a3259fc4374d4f9a6a05b46d14cd59b424ddc6a94c55a6621f525eac3b327890f6e52b882d0ffe0edc1a9860707b522fe45f85ae965b295ca9987c2939b0e841c4485b8d6a1b6a2bfc6110b7e58147ed857f283e1b5a261d50b0dad0b3e1d69610855736a41558d7f10b6362c28c84c31b2a0b3c4e68d7128f22cb462a811117aa3694b76880b104e295c7da8d4f083e35825eac9cd059e51e462a84c31b2a2cb46b8885b1b16593c6a7860f015a410c52b8d9d105a196c3ff978690b7130c6ca82cf055635fc257852709ee353cb4d85c509de36a46ce8d7106ca0d4c98a851d1ac20f34b1b81ab2036155c2f283ab0712106a261cb2d09862f546a744c38986362c16793290d1e216a5eac2ab1afe27341678d71094a10f45ea947918aa1bec18680ad0c1e410c34681111b3a117440887ff0f260f941f0834b0bc252825eac6950d2e36748218c5489870aac6bf84c3094a35c2456c60f015a22b24e6c613059d130e261885b9b4a1c3c6d444c3855635fc2858445059e27346a78d711b521aa4261880b104e4cc442d85d913f127361558d7f266620b43ff83b7139a367432d834b0c1e0f6a4e6c2ab1afe142c2228607115a02b459649cba6da0f22261c61b28f23154596868d26b90b3e6d3944b1b520b3c2188d4e859f0aac6bf82cf1b1614646b886a917aa189c2c042cf9ae21a141558d7f087a1aa437189cb139a149c3858da503a210c46a784c30a9e10a421a84371ac24e0caa2851d07661b7404085bf1b3a0d9c1a9953f19aa087c97982cf2591130e29384311a9e35c41558d7f2d36155c21484c31ac20d7c28e865b262a0d4c6ce45258a4e481a155cda9284e3674a0c82ab0a4a3694a128d9509761ad4a138fdb1b39149638597cd1b4d0aae6b88c550d1a501c6c58b2d0a4a36a4bbd882b101e10fc088845d08c20d2c3da94271b3a184432d85871b4a07a43858da70d8e1bec18682aaa80f509c6ce94251b2a2b645968d4f28e613dca038d711b4e1a143058cd529023154142831f276e224c3da93792932369416e86b50d2216fc36d5481a84a3654a3984f7290151cea128d95088e531c29584eb0bd61be4a3954c7a84e36746d494198d2a1a44a0c5427a84e531c34b8d71284a36546d485252672184c6a78b2d0df20ecc3038353015a13dc1f18d8b0ff6146c4138a56a98f509ca40cda91b4e1c2ca3986931b4951ce6d38da90e1651cc35a8da4a8e750946ca8da71b52272c4e6870b1b4a12ec36a86d90b960bfc3a154279ae23154a128d95165a10c48218d4ea84b149429c94271b4e36a43878da50c261ad434797cd0df22cb462a94250a62362ca408d9d0d1635c4ba9946d105a128c4f786d50b4a1cf2a12d4271b4e36a43878da50d1e184c37c97cd18aa131c59686b50a4a1454a1294731b165f6c6a78d712816410c34681110ffa3674407865b0696118aa39cb2d0a72134ca398d9d2903196ca3fc3ed09fd51ce62a868b1ae251b6ba98111087e561aa12cc550946150436a86d91fb654ac19a8d9d03ea491a9f9c1f5055114969f98d8b1ac2111ca1285251b2a272c4e693492ad605c41e686ed1b521c3c6d286b50d1e18b430997cd0cee18040f28296a84b369ca12944b9b2a509e3868da8a84b10a46b053f39ae235842148cd51b524fcc6ca850f0d5610fc373858113f2353c44f93eb09aa17743868da70c361144a3c8c5488a30a143468450a83350646d25407897636946d494071a9e13eca0c54079b5212ec6d283d7284a501c6c5542589ee50663858da6a80f35c421f94071b4a1a7ca0c84051ac15066a038da50e1e10a46ca540789a612ec27f53f397aa189c6d453f1804200940ba53d184764e760f08218a717)) (q (ReplayFast.packedGroup 6 0x5b469142bb86fa167c8d9818d06a61a6432c862b0b4a166caad85a312b60b4439586c50d86481c1a092f126260aec11e815f26022a343a1520788521cac1688d6721ff05b467e43418e561b0c1be854f068135fe23b82d11afe10a47054d7f8b3e46cc1d982d1031a0df430286e30ab619e45b283211ebe22547cc8c029a9f18fc07184388ffb0864179935a8d2714ac32f8659097a04c424d464f8d464ec22cfc43108ef0df4168872b1afe1c4472f41c79b5e071c6a0437d8e560b4434b8e730c9e0ba432c818d0b3e0da42d38ed70b4a0df475984771c7a1434ba983bb105a201c2018629185911dea4184211d3237ec28593c286fb0b4434b864f0cbe0df471e838188424c521bec72b05a21a5c739864f05d21a6432c818d0b3e556c2d285a71dae256c315847707020df41fd872b05a21a5c73994a1031a1a64349865d0ffa39cc31f86152bba401c6fd956d09a20d4c87f92e104ba4aa23fec3fb15962b3c071843910fe07846b844778cb2256c31582d10d2e39cc395818d0cba3a6428884772366185443f93d10c7d11de25386a308ed193e0c682d10d2e1cac2188dfb0c0e10a471e8e730ab65cfc3fe87fb0fd6203c3278c2d12ef093cbd6464f8c9e547a2cfc5a71dae18ac2cf4341831a1cac2d385a506a6181c1eb82d10cf2154cb9f87fd0ffe1fac40788950f86118ca088f5f03d2041c6a78341061a0b0c0269275030a23fcb75434185a21a6432f955b06820d941b389771a9f19646a7963d1d2546ce1688dc90e563554684c16d19d91c168d990f685a31cac34b94f30e16210c39594c70e1e0ba4684865f05a2142490387050e161b940c6855b0d2e4dac6a98b3117b2181c1d994e4a6d70b44684865f0a12481ca63872b0dca063434b82a50ab62c6c6758bc50c0e0ecc129936aa6f74dec15554f78a26360aa79c72b298e1c3c21482e8a9cb093c9b5d36b28113426395870b0e56531c16894e50a1e0ba428d8d09054a1a5c2148cfaa9cb1cac68482a50d2e34828ccc607015a4662684c2d10e561a5c684974b0a361c2c2148d64a9a735b41528d0285a31cac38582d0a94b09a406682649ae30f1c9b3900e85a30b4434b94a50e5511e61528d0a85a311e439582d11ae14dee1528d3885a30b4439586970cbe14946d3cd21054a363a23cc47905a21cac34b8421108733ec1528d6488f310fc395869f08090b46395870b0e561a5c1688bc5054a2f62168d4c70e561a7c0c686970cf2189c6d384a7087a0b441528ceb13f20d4cba788a085a3531c6d3843d0e56129c313869f0dca06342ad86970cf2196466c89f9114622849bd881b108621d423c93b105a20da436585a52c7a0aaa6d3c697031a1caca6394d31b061a5c0c6872b298e1a7c31389f911464deca728da6a6f7505c4f7969726f633aaa72d4c70d2e354c395869f0c4e27e445189ef0dca06342ad86970f5e1694a418d65049e379aa69c6270d3e156c1528ceb1a3227e430388a313de2be49bd87af076634e42d2948319f5531e39586970e16529668582a51ae93426a52872b0d2e34243878e5c99ff0a9467f54a59ae21caaa50c4ad05d1520652b9377105a1b0c4f787aea89718247cc542795b22c92766c6250c4e2f226a7c65f0cb25442684c70b0e573b34684870d0e550e0e29a838290db54a4b9f472b9d9a1a4c7388d4f0d26509c6fc8d09111a209c738872b1d625d4c2108e3a8e5721b444b872b1126203c34994271bf2342473886790cbe0f1c2798b9b0a12512ca408543094a14c474b548182ee2b7c74b947d894a5292a25cecd0d2621b4a138df90cbe2e6c19083c709e614249aa944b112e1dbc3958893101e342433c8e710a720fcc0c58adf1d2e127c252843d08ba060c85a418b8316115c2a1486d82c622349b286931d9a21b46d6544b8d2619e47388d091d9a224c40793c51d2e22540c68605111a4d9441394271bf21b8c2ad84211c7630acba98f991d620ec48078d3f02c64f346d654278d2639c40c68ecd17365096a1294929a131a4c6848b9b1d9a1a4c684944b1bf20c84a13544b9a121a4c7618c2b049e108471d8e71031a3b3430286e30ab6197c6a78525112a5ccc7584d098d263424218944b0842389aa25c69328963424218862528fa34a435589f8a8fb1a4c6848431031a3b3430286790cbe142428d8e9d078e13cc5c281631b2e075c69454739b2e0c645c24dd9a5b6452413692c49a13376468486931cb606346f183531d9a181434c86970cf2197c5c285070642524c05690fb26025bc4a8983412ac137663498d091cb606346f183531d9a1814371855b0d2e19e432f94811b2e2e1444a96f104a2379c74e93151c4d34260c68ecd0c0a1a4c33c8dd928e60c346b982511ebe22349b293cf1a1151ce3498dc5031a3b3430286970cf251cc7af8895111a4d94a3e94a102c621b46b954a18d263b34371818d0ab6197c6b982511bce533c703547dad4e141487d95132b4e48b26eccdd9112a51f2a40c30d1ebd51f67669493031a181433c8f5f1d9a0c5c3498b2e9bb33764a3e8693031a5f0c573547d831a0d4c76686050d2651f459780ad2f8151f6313818d1d9a1b8c2ad869304a63254a3e842916a151f6be1818c9bb3063476686050ab61a4c33c8b3f1aa20c647af888d17c251f4b968dd8a8fb149c33c865f26465f1457c544ba896) (q (ReplayFast.packedGroup 6 0x9747744f2d9e5a3d1ab56c3af28255a7e03f807d28255a268058fd99fb2097478256838d064c8ab3fcffd1f8e097477a4fc5845e08cc7e2567d8aca15a4b4956778cca197436c50179fc2162c80b56558aca159c2458388917f162c45f56539f8215b47f5563d8bde179c31f4861863a2182b1bce6d0b4e39c2accd5991f35586e2f3976aac2307d4768560b819e4ef2affc28706260a8aaeec23f1fc511de2b2856708ed571e2b1856926bd3cd6143868b04a207d47eb8f350545569e7ec856d20993bc677887fcab475cf447f558b875a504aac3cb9b198604447385563998632e42d38cbea91712eca45555f8bda17d431f5431819605040c181c0a6ef0eac26853378e1e4c46174870b1cb93bc61748e5e93930eaca1849c5a48a497412e90ca937f0ba43fe49a986fa20b24a1d4170e111bf62e485cb010d17964a189c50bca10a44d745e5a622250c4e286fd0bca295c4d49337137d26a69888943138a1bf42f28a57267226d44e489a894af196432f94e49393146c4ef49a99352134c9888943138a1bf400c8017008e01242519377139217142a88ef08bcb552c9888943138a1bf4026801d008e01c425184bb2c9e17944da89b913520d7c4d7955f2ac226fc52b9377105a2724a0b933d0b4a16d444582aaaac313dc9ab555f8a3a277a2f2c68f0a9e1be42f2960aa6234c444a1843113894c464ec89a91286271437e804d009600740388429135e277c38589d309763c2c4da835f13720aac32d851d06e227241a993109287277c4a1870d13b1250e4a1842113be1c3c4e986130d1e1be402386fd009a250c29c862d08360f3427f49438a721bf40358071094626bc4ef870d13b25f344a188c9087211544da89bf2ab71a34a365543888e550aaa4c07100da132237ed55b13921bf44d7842113521bf44d795490a1201b403884a3099226d42979377137d556e37e89af003a01c4aad865b08420d7aaadc9d32a92271438789de8dfb5524036807109a21bf4aa489c52aa2276400d806f0b7e5f340ff93da8dfb1bf44ec9549138a554638689de8dfb2724aa489c500da01c425184c9136a14c434489bf2ea610fc415880f08ba232408886fd1285552e036807109995526aa4852d135d5526295852713be26e44df86a92a7f11142025533ad364d9cb4f551f8b6e5cdaa3bc60d28ed544642693eb1f6953ce01d95fea9cb012402684a0a7e704449f95353a6a602f2a63c8b105554cde27b9337216550561698214a7fb0c5405693fd27630c54a0a51ab8c4629aa760c60d06423d7a75bc11123753a7605690fc9cb71c343fe44dd8a3211148d584dd0616227c6cbc5db13f132b63ed86471c312e1622296ce913b568c18447fda7623b0444e8e9d0ffa4ca444e8e9d0ffa4ec476084f9170a365c32f8679031a1a549aa8cad1d6e396c0b183112fd1378e2d9979a8ffb2e146f180ad1b2e0c5412893b10ffa1dbc72d94c7195a0a1ca8e868d02221f6c3ec81910f261ed4b6f9813019e051c38b81c910ba1deaa63d3b12f9a3b02a39c39f0711512e1438687302136a63568da8a8474d949f35419831a1bb42fb83d32e8d4fde376974909e53b0e35389f885b31abc16c4d29aa3a4d1c3ea489d9a523b0c3558d970516396c21f889d1d82134c37487fd27da2e1437e81692b1632b426d87d90d1a5bda903c43f27ed389e1888169284522767618d970ffa4fb49038d7f1c4e22741db84211bc52276306831704a2136c322865530210f9632886430c92194c44e43dd87ca174c1ee54138aca158c2e653d5a806072a9d8d3d528e64ec43428e5aa7ab09446cb53b18c1a365cc08828b1a514dae18b9694a5e30c5c30682510fba225c0b48f5f0c8e0c22970c55b0dd20944be947fd8fba365c694828b0ff94aa62ad860707661cea903d2071b2d49d61dd873aa40f05a45c24a6ba7ce083c5358270a367091410044d9904e4cc426c84d70bb2192c4fc4da98c424f526bfc3bb2d112a363468111055125de30593b692b70254015486d8dda5c4a3fec2512a3a0c0c656830d062e06342638ec08e57195432587df1f791a66a508ec3094a3a5a34bc18d007600e4164436d90520db2349d413061116a61b88cfa8b3f156ca0c45719a3205b46c142d186a216a42b84217863260420c6c2d1042e35dc5b282d10d2e085c739818d0c0a19e418c825130220a2c68645258c56554223bc3a3070d0df62ad944a8683181c43687ae8577077412a42178e56085c174871105a21a5c6a0869705a21cac0b68dae842f0b4434b82bb1a82085c210865f0a4a063430282bb05a2156c33c8cdb178e348c67e8b1d077618a49024217831a181415d821705a219e46768da919b50aee10b82d10e5606342ad869702da36bc371860517b60aec6aa87af107e10a44bb8d6685771cac0b682d10cbe14946c884211ace0eec34b8daf17b6063430286e30ab62cccbd09492842f0b4433c818d0e560df415d859f068246cc23b87111cbe293c1db86590c5616942d1895b0c0a1b8c2ad81d1180610a47058f99105a22547da8f5f1c920c3434987fd042e1d0a23bc353087e1b0c22c88110ffe594a1a0c6050b4e37d4736843f06a61b0c22c8811101e27bc3ff88930f860d04a4842bb86fa063439585a705a2167c15d8df51cda50945cb434184c23d7a15dc72b05a211dc6bf82bb1b22) (ReplayFast.packedGroup 6 0xcb480247a78f4e577606796c88f4f3fac11395dd0f4e09f2b64c32f1f5d57767f5832d200a09b4aee54cda99a3f3ab4bc225044e3f3cae39004ac2311942b2856708d611d482589cd2091581e0798578a7c74f8c17855dd83623cbaabcc38f2e260e54b2a9048a7c74f8c35d96c9075e1b1c82553e38d8a414a049c0932061411e7c895fb2e45404e0a081129fcf022c2b285672c0e0fec200964920910d1e1a390489ee3031c0678f20957717bc2f3967d2bba18fa48ac23f2b15085e2b1856500f2085c2e648618cca197436b86d902b21bf2101c563040634d455d86650cba3dc443086d70b4a3f9c48a8323188a5b8466d491584063dc44308fe7061a2aec332865d0db21b5c2b28d3b0ac634d42f38d410c0a1a0c48a8ced202621343928f5e922b199432e8abb0dae158c69a8d410d0618142d28914a02716944d18421086633f4a85888b0982346a7f3c6650cba2aec36b86d91346179c37d833b02ba179c070950a90c33dc42b182031a6a2aec2f786730bce19747f386fb1a8218fcac58245058a21846224fe7861a158c1018d351a7e19f42b28d3b0b4e3f9c6a086050e2234b42188ced122b24546864fe78ac6080c69a8323188a5edc66d4f7184060ca44d089a31576199433985630ad219747b886d70db209242e48281010e08040ac82c51e9a31127b8c65d0bce1bec6a085651a76158c69a8abb0ce615a469f85a72e5a09fc100831d058a3112420c8411f4d130e01c85690ace026c07a802a842f179c0164203842e130c6168563184218143418203061a2f6c795c28b184f0944c084a6b8dfa58f2261c2030646085c55d85630ad208145358fc7098607d46104a6b842e130c1718abb0cca158c6108bdb18565b842d2919e8987085c5d84203842e130c6138abb202629ac33286710ce619747f38f7104061a5c16380f3034e066c0d881b527c63e3c9fb8fab1e5602240a380c701762f6c60a944302d240be3b881c08407080c5d84ff78ac615a432e935f05893f9e1018abb2026199433985630aca15a432e82d31fce08749cb823f058a411c36b9562840715942b4820304423f9a101cabb20260b8414c85630ad20b4c7b8902f1fee02040a682031f9540be14c8abb2026158c2b285690ace03cc7e595890406411c042858b205e04cc1c44ff7834e066c0d88f8f1f563cac06395cb28861dc40e0811f2b6d29ae024804b14d53d9e7b3831f062236ba7b3cb9d06262cca613c217184e0c545ed4c27984e2cca76acf671f0a162c7bb4c27862e19742f386fb17392106abc8f9e898715946138217842e15942b48221157619cc2f3865d2e6a130c19486fb1fce36bcae382c52d89130e2b2856904422aecb9a8fe10556158c6d185e709860c344208dad0cfa0b8cb4b8c5b109a51e43928daf1d822cca420c56515760aac2b18da30cca179c32e86d70b4a22c442688410e4a3da46d794790e7a316a261c9df157619942f3865d0df65e1419d8daf1b3607340e78711098636b2535cf7105a63f9a10bd70504a60a2c2b28563042e0c3470c87db282e22c47658a6b1dae2eae3418baa94d7179ca3c973a842f199432e8abb1daa1b5c36c83af04a60a2c2b285690442158c2f386fb14d60cec0ae819f039e068c7fb820f1d963b5c5cb8683042d3fde2f785f72e6e3c747fb803b29e609147f6841b010e10045144a6b8cba179c37d8abb2e0a094c2b28569044219cc2b182772b8e0b14b9d8623041e29acb088fc0ae77158c2b28ecb2dc232fab96d013208e1b1cb6483af20693b562b28ed52e5a05b47a54ed5ae0a15942b4822115763fec7f08ed502da1b0436382e31fe20ebca0982452e765cf6be68c8eae7715942b482212e0a094c14585632e6e0c3470c87db282e22c47658b971dae085e3028216ae6f3f0455d86730ac619747f382c52c213b562b297050bce197476a88b1109a4d149f3830d0df65cdab82c5650ad2088455d86650bde179c32e85a50dae18fcb828fe10d8a0ca437d8fe72e6f0c5c76c57058cca197455d85a50dae1594b96816d2e095cd6155820f17b5071e0e38e72ae5b3b5469f820f18552aee55d85ef0bce0cb431f57238a82412ab8fcfb11f3e162c7df571387320e6c82555578aca15a4aab452f8aca159c1c4852f070d3f4e824856d1fa55c367ea84571e915c162b185652c6e399aac2d5851e8d5bde15c9576ade356647df56b78d125ada7a5ce6d041e343255dd6cb0b925bc436985650ad2092c10e842908ee3d2c2b2804913462aec49c9593041e29bc7f88f6708da3fb27a5d6cb05ee1724b7884370aca15a4125821d274e4e0c4d08ab9126e293c10795a31e955bc6b6586d30b4a0b742b185e70cba0bdc193832f2b121becb8996f11d7634b46588ec5050a1a2c18e84b0ade35b2c17b9589065e1b4c2b28569049608742b1970d2e0a5bdc10796f118415c362b18d352d961b4c17b832f2b125c3462257138ac615947658ebf197e5c360fa96f6ae0b3fc42a08f9eadef3f542a08f9aade307d45d856eb99da37246fc816d1aa9114e2298daf06422cca229c31708a55b963cb8268adc31cf4bd8951cadab57dc05856cf875e5b22796cf2d1e8b060c0bc8f44ad97092cac556c98492504aa1bc5ef0bce50dab08d6c52c223312b62c31d062e316ab5bc60512293e2e7758fa304ba3e6a7c4cf891f16)))) (q (q (ReplayFast.packedGroup 6 0x3f9e1ca87369fc705e4b09475381d21d4a5afcb5716be0dc45a24f959f2a05dc7ad4fcf807e17ea7d7c0cf01963bca7c8c04500863fb2297c52f20ad3e060a3901c9eef088c7f1884e9eeb39642d38e569eaf0ba46424f55a0d6572482d4f2f961e0a945924efb84964e9a707c2c12b1129e602394288faf23d415288c28ecf022cace475d8f1a1d2a297d05f08da3df21a3c3171ebd0b4621e846084df09bc3eb42059f0203ae075846908d63dda075d05508ea3dea052c04901f603aa001c003074a55f2001d04d014a000c2a98fae8007000c7aa82d11f2257ec2618f2f040a02942a3966720a23bec7f38747288a56f41a342d1814a151c0018f552b7a414429782051eea0b443b18825068f41447ba96112096029429c85630aca0d1c25a86bb0d8e1b0c80a95f120a514be2a780a4840b000c1028f54871319943388049009a12720a8c04728cd02961c480031eaa15942b380a509a629e482684e31f2205447d781550a5e14cc0d0819d071a3cbc7ba9049011e03bc0b787670eba5784707904a8a5f0e2429880a482a3000c7aa852f02a120d61d985a52a6114be7ab904b02920e24052904d09c63e4453c84d3106a14bc824846d29a202240468e111df520d64c788349eaf0e2405280031eaa05642988e0f8756132253cd04d106a02941c480031eaa199432e84e31f2229e4aeb8e0f1f5e05ec81495ed0db1383eaeb866528ae554a53cc389014a138c7c8883500063d5401c8019003e384477d817903023ebc81480e1066a218241ace0f1f5e20d43fe80031eaa150453c48359c1e3ebc05283891eae4124298849f2096528482680031eaa56f47ba846d16ae20d47204f57814a0e241cf852e9dbb05641d584ce9c1f068c1c44a79a09629661d595c092b71c3c1748b5a83671c3c3858b86814b413427f904d0712000c7aa81b3085e0294ae0895b0a0106ce1c4904d00063d5421780a5086657042e5962c814b00e42b28567085e10841f98537070e06ccac9804901e606a4052495b8cca467c2f3865d2dee1bea0d9c6650ce214dc0d9849c906b20d477d890d87e659d241ac0031eaa05e482347558162007c2bc45598bce559a1c4d04d20a2000c7aa83890eaa57ec2ac47558ce61974332867127ee0e2482880031eaa1d5429f8fae8ab314ec8254389a0a20e24825890d00063d5433286710ce619742ac84d327ee599c77d84c3106a3cba261c0470985243623284690f4e412241ad0510aca159c41a964b1c1e0e342009048906b41441fd8fe7106a147a3d3c5650ace51ca2acc389209641440018f550cca19c42b185692b7a15647ba834709363bec0209611027e03b452c8b691cfe20840558737044607c4aee438980063d5433286710ce61974afd93f707123ebc3aad5a50a02546c27f438980063d542ac8efb02b20eac26484652bf63e441c480cb121a05422acc3f309fd0e260bc84ff07e63bea168c0ef2c2204a2102c13b02a356f47ba40ed8966528425a4003800603b47ab81512af103b600181951f2205fc07641518006060c0c48faf01db0cac81440eb8ad2159c01b895a8007054407581070ce61974163800306563eba001c0031f2203a40a8901501d60a6408386730cba0b240a181130ea21dccae382d081d7000c7c880e902a240540a180eb02261d443b982051f5e03b4168d005019e0702076c15100063e440749015028603ac08987550fa203b49f14205866208147e7900505a2097477d42d1acea0fcc826420580063e440748151202a050c07581130eaa1f44076958920a6046636282f081d7054480a829f01d63f3a001c003032a3eba001c003019e032c53c90048007054480a814300060702076c23704660e22001c151202a050c0188edd0ab2158c2b287730eea1d443e6800b1f9e571c802823301d60a6408982f100061aec362873520a60e3c9d140eb8ac615a4102400b8eea1f343b9877f0ea2050c018822f053e046408982f105da000c00580ed01d61a9433f873503ee1d3c304883f05a1085e2b18569236505463d39005065e3ebc0a894cd0bce19747f58217064e1bea7f5c7a72c79085e2b2824b2b160eb410b93832aae23bc4618feb041e22dab4bc6072a61533606e94cd1df505460a881832af33becb33904c8f4f05443d38a79acd23bea3d3d6971f9e0984b8241518f4e3ebc0a88efb299a0ce480247a79f22054477d81412e6e5334b9a902882a33e4407497230f4e1d4453c8faf1eae050408982992ad23f3c0a8972d045a08c41c4d0050c7a414a0a8c5650ace0e3c02f81512d92414cabc8395071241243af83870e920fec20894b91e5d054606e803720965c4c1a3839320a60544824824b27355c8e02195571fd529e619c900514f25c8cb9bc0e90f4e1d440bf811305320a84ab48fce94f300dc0a2813920963dd41d58a7904863f3c19a825b20515cb67c880e90f4e1d447d78f570282044c14c95691f9e0a84814972d2e6b0ccc802572d80623ebc0a080cf1eae5012b91c335205153362b1856904ba5332809c0e920255c161999028ad2f091c2b18569040157761008fce8f4f555c7f587a71eea04e4b4b803100861d6c1c48731065a577480243899eea15942b3838f068e5b24829839520920e242328876ad93092c369958a868f0e3c33286730cd6159432e904b0726564c1a347a78f4e) (q (ReplayFast.packedGroup 6 0x4fd234bc69516561a5c304818d15de07d430986ff061a2c8c13b84310de62c7c1278de10f8506b634781ad165d1a5e3478b2f06ea1a5427d84f7164e1a3c5978b2316562c7c2148b331642146ca4044c3876e54ea1bacb29035b1c3c59941518a0e28ec280404f8126013c7b181ad02a20fcca5141519efa013e0d6804f06ea1a5c261854d0aa6155410288410c7a10c4a4e81509083000c32e86710cca1b6424e85632b22391474483530862374234bc1ad2cea0fcc20a8151035a59d41f980c30162007c00b8375009e00dc2b1856926be18f4b3e8841083e15e43d386971276407a420c3ab02ba50a21bac1ad2cea0fcc20a804f0672054680580c91e71013e04989631f0e03bc0d680c32c4a024c7c381ad0ac615a40a88f170192023c7d1935f0c7a3e6cb3e88410006024c7d8833d1f7e013c02e80351f3e5c7c0ec800d0e361fdc3c383750172084a4b1c093035a599c7db4841837212ce2068fae82a300dc2b4856702a106b60d684b3019a03147908093033e3e8a259c4b3083e1e9c0d680c50126000c1a585630aca18f4420967d06723d8c78b8fb31f7e5c7c7d8846d1d0e56640d595b31e5a2db2420c63d0966107c3d381ad018a024c33285650cba1b6cb3e884114f2258c7bd8f851eda3b544ca4a798cca197436d8fa70aca3ecc7df971f132b1b2469b4963acfa199431e865d0db6107c3d385652b2234dc68b94b708da08140d08f32908359f419888409277199432e86db1276000c1a5856305a63fb47fd965308da1b24744441f8cca19c420f849c927740741698ff08d2f000c32e86650db6158c2b289632e1a24eca5b869720d5258e339865d0592158c2b28d051a0e30d47e98f609277000c22b94a11e86345a34bc56d1a5d12ce25981ad019a031406183ab153e057434b8f21008e3fac49d896314d6003c06049638cca19c4a7781a1094124ee34b81ad019a03147908feb153e05741d584b30cca19c420984a109911a5e54f815d075606b4062863d0d2e01347f58f131e820ce4792967d1e3a0b4ca1480030ac600ec6e7898c8d2f0ce44b1863d2cfa3b5434b8a791e823ccc2c58f1c8d2f59f43398563007600e434b893b1fa6405c4af83371f9524ee3398697007200ec7fd8f61204a0b4c49d49638c7a0eac33985630aca59f419c899514f200ec01c8a9d0d2e264c4b18f6100060d2c2b696532ae20b4c7b24a7982ba0eac53c49958006158c2b28f131e823c7479282d3132a34bc4c9856d01be090478d4dcf8ada3c6a54fc3ab035a033406280930186000c1a585630aca3c5c7d180471fd618f4b3e8f9f2e3e2a7ca16803b2de22a7254fcfbf1ec619942b2865d1f4e1b5c16986c51a6d12ce04984b30aaa153c7db44b38cca19c4259849d093614a47d744b3835a024c3d38431153e12cc7b185531ef92a7e7d9855320bd12ce29c80cd018a024c02d805f0006158c2b28a9f1f463ec431e967d067a11b4b8f83771b9e3a1c3f68353103a12ca54fc553033e3ce2261c5550f4e107e1cf9592835b024c77581ad1dbe03241988ef2835b024c0cf8eea8127017c00180cb018e3dc40498edf0c7a59f47868eef1fd63bfc19e858b083e3b9c0d68ee901de130c54f837729f2565a54fcfeb1dfe119423a846d1e123c042a5865787565432261c0930196107c773805f018e3b7c7b8967d1dde18f47868feb1dfe162c32b8003067a011c06186730aca19747728a9f08da3c041d5942d2b8e3bd41648eed053e0b4c61f41ad80063fac77f833d098606b47728f0908ea2a7eb1488768caf000c2b1856500762a742b68eec883f032c04980c703623b7a049cf712cfa031c04986571e6e107c79980031ee218f47a085690ac64d7c78d856d0cca159432e8f1d0b162a7c36a8ec6953f18f43618f408caf031c049841f1e66000c7b8863d1e8215a42b1935f1e3615b401b80c30aca0eac32b8f132cfa3c742c58a9f285a3c941698d2e8caf0eac32b8003018e024c20f8f33067a3dc431e8f410ad2158c9af8f1b0ada00dc02f80c30aca01240a9942d010e3c9411d8f1d0b1638b410a95eb0fea3cf4101851d06ed08560ec805f00ba1e343c08837042a575417185ac8caf031c049841f1ee215a42b1935f1e3600dc2f785f708364014af58037012615a47b8856326be031c78d841f200a01241fd8f33000618f47a0856d00be030c339865d1e6e109c80a8f1d0476555c0438f25029a195c787501580060cf42b683750fde1dfc3f395d506b20a6422b8fef1e1d40161fd80c71e66000c7b8863d1e8215b433286710ac63c4c80283ab084a3cdc24e846d1cfe06fc5b55005818e3c4c0018f710c7a3d042b685630aca401479b959308da3a1c2c5967d1e3940160638f13000615b47b8805d0186158c2b2967d1e3a0dd42c587f5153e1e34a1694d51e49107e0018f710c7a031c0498f410ad2158c9af8f1b0ada030c02687a7073e3ebc2068f3d200a14fc20f5005818e3dc404980030c7a3d042b4856326be3c6c2b6839f1f5e103479e96551e6e14f479b8003200a115cade8f0ea00b158c2148e56883f00dc0dd86650ce2158c789849b285a3c94b3e8f1d05a634940dc841f29b13fae2088fae9fa7000c1a58fd30b16594a7f1c6ab051613727d7c5650ace5922049c0931ee1084610881269ee33ebc20a8f708e83032ca7f87411fc5) (ReplayFast.packedGroup 6 0x7d41078aad125a2ae2457c00f12dd178e0c18177215d086e12991aa806f29e40078aab2f9a25bc10d8ac5006e2a640fa8075007200ec03c8a4f09a212b4ad191908437086c0078a868b07083c6d443cf801e01d4039807700f22ab201bca79001e01d4039807700f22ab401b800f149d00de00788ff2f9a10c44b790431411004637385e2801f00441e788af1406003c009858307620ecc1db8a23150618b43768037154e158c3088904806f0f3c00888af140629242c18353116a280c01b803d11f2141c88048b5879e00444578a03076610a4511458380220f3c4578a030b06181c45a89310c4e1b94127886b0fb626744eb97fd11f1160e00883cf115e280c498824f0c1e00f400883cf154e184401d85830b4a24b455988b51262189c372933b109a22c44ce48b58ab61574553892d156522be1e78615005a10c454a473984a622ba1e7c8b5049e29e400883cf119a1ce44fa8a392f9a3bb4210895f14ee287418d843f0776146c4578d168e7322d41e788cd049e189c372855b0c12234c4f297cd1dda10844a78a2f14220c6c1dd851b2e661ce468288a30fd609dc39e85a504e618ac4408a3e91a722d41e788cd0d121bac01c800f002600ec30997cd11a618b42108f1d128e07d47a489a704aa373c30083cd13d5234ebe6868911a6252c4f081111dda285c6e789ac91a75f3434486e511b223843db882d2ef623a47768f1d128e07d418d88d291d35f34344895703ea0c6c08882a9050e26f2470c00f00e60304be686090ab6093c01c8013007601dc3c9973311c23bb44ab81f50636044488a8fd704da08648c648e180e601e421c48d9af9a184c304855b049e189c3728075007200ec03c88d913de21acb9983b111c24a4421889fd1e3a251c78789eb03ea1b0c85984cd2321238627d84f713d523663db882d11b213ec27b977b13d52366be68689086241cc78e8947061a07d4469c2a9050e269a466c24f14f21b9447488cd11b2156c3048eed084223844699733122320b4bbd43cf916a093c3138a790dd61b9403a8073001e004c03b80790c1e0f3c47488d90c265f342ad83531176000c99f883f27ea5eb41d888d30c5a241612a8600879f183c45a824f0c4e29e437586e5007200dc0078013015a241412a89111472184cbe6895f2a3a04443ed8ee51dc6379c4358a1d07620f3a488c9132f9a2442489c31503ea5a74a8e4911862a02b401c8037007a253c1a997c3212a43dc3ed832b276205dc862490580225f3468b8941208626ca45ac07500e601dc03c97cd120a22d4488891714f2249434581112086373c4898eed123d23061a98eb687ff139c0ba43d987ce353a008c8c10c160f5c1ff83d9002228e4341897d1e1a26ca00ac31d0c16156c00a43d98e16230430583ff0dca00f448b894f1486189c32d8a390ab6093c18e801583ea0f6499f9451112a1e4c00a886a87b31fac034c89328a100561ec8268802301a4008800f002a5aea463c62b2a3d23061ff8a9307fe1bbc016861513c90ffe1ff88c70dde00b430a803d0cb626344bc94251181265e342851b280d24b63088f20918f1c2c4cb43ff8e161c3449686850dde231c14583ff152a10c44fe860b1e190ffe12986850dde00b430183fe918f01dc0098219006e00f44e889c30cb63c2c21889c70556269c1a9820f21be02b4463492d8d0a1bbc496802d0c063c344884f21807600f4b684f1d919a04444a34f1b8d1a1824c004f17831a3c4e17b86d69e1f1cf43d789469e1b0c5c7954eff8516604277ac60f28113bce9f692e0843700e401d821a9ddf1acc2db86d49c5f1aac7174eed8c3600dc01e83c709f20fe2773c0ad0222426276fc041269d2afe832933e952b2afc385870f15292afe3fe870d157d161e308858684370c8c10d4ed58ab6511a763d185219205f490642a1a4820a8493044d7aaca135a6f0d1872e82483a543ca4f2b4623fc53c8aab12de1a3401c803b03ea410c504919309f22a1c4ee8dcf863605a4acd4d37a126460c0bc91709a5f051c8d64d17938e29e44eb4d079342293c562816d13b9309e3068c269a0b156c9fa878f1fad2a7e344932e953b0d4c99f4a938e16290a53cc6952df10e7602191e314f2184480391df073a42a431d825d23cd0e7601f9127293a185453c4361873a0d8253cc03f224e035ca7a804323c63e0c01f9127082228ee06080230042027404f85992e560e1a4dfc0d7073e1044aec8386932b00bc01f959e92c752b40c695f4927702040428123023a0634b5748fd908206cc3868b98908326fc5ad4375854a2c6a0d6c1ad16522ccc1ba8b2f0d1e20d63868b3086eb06b41ba46978d5e53a20d6cb33035a2cbc34b8429164219e40c68aef0d1e2cc4591869116560c7419288350a96153c98548358c0a23244638431086a10dc58f938310691a5e0d68b2f0d222cac3478b310c0a2c8c46488c70cf2197c32c85090d2e2c9425d8497073e10c4214843727062c7c59088358dba0d4c41a46978a3a095e2148b20835b06b43858b30835b1a54595855b0d1e2cbc0c68aef164606b41748b330dca182412b862d0c562c8437982ab049e169c549883f10965eb447e888b163e509c59342578d2a2cac304818d15de07d437286130ab62c8c34b863f085210c421b85a52a562c8458f9783016e1ebc31283b306a620fc869929b04ae))) (q (ReplayFast.packedGroup 6 0x1e5e1f18abd0c0a28fc424879711d924a6019803106265f2a476c3e3157a00bc019889104d20c844784891849e24aa1f1c02f006600d444883e3154223b44fd84fb2e0e40644b2830d267e273c304884904a25b92476c89107c62a844768a7f09ee548c4b28a41208623c2476c3e3154200bc019893714810f8e34a85c52f924ce427b896513f629041f18a7e912300cc01a80312ac223b4494889111be29d49c297c9061a2554516906f13761a343da97ca91235584476892911225f34017803112ba22e44a69385061a52340b4893e91230f8c017803511ae183c18d94910ff626c4413936504a222421f1c3b7005e00d43468a5110221ffc30783e29253593c019803113d227cc9c297c9061a25144f189a5050e2a0a476c60911da55840199537061a0c8c4948727145a00cc01a906f0fd629e42bb8a6b127d24a6017803311be24dc46b48edaac2593c46589e92a6e00c4191894513262692257c8ed095e27da476c929061a23b2494ca3d14f624a45588a8728f62a42257ca3d14f624a45588a87095e2a42543ca3d14f624a45588a8713ee13e430d8ab70e1e4a445574a87956e2a1c3878aae950f24a455888ed061a54da476c8ed005e00cc01a8a87152b4d0c3cac795152720041ee4a8784a20aaa51eca3d11d92a0e21f868d2e525c9c1544a79806600d43458576947b28f418a82aa94ef1db421f880f2e5128f651e82ab14d7191c322802f006205a40c7958d0ed128f601780311492063c3b6880f147a294621f9728949f5e3c4fc4a4982d20aaa521c80f0f6a5ca432a82a89253290c4944991805e00d4b6e49298c1a2644017803304d2093c49449918f1e4d944c8892927ce0aaa521c32111d928fe01980350d0615da51cc21f044202140148386801f003c5354861801e21824e4c00f13911bf600786fc945f003ca0c4a23801e54ca50ec00f1ae115fe007857e8797003c1e54385801e0e124c2c00f1309285e00793669423003c9a64a09801e4fa23a1c00f0e85280e007965a93fb003ca164593801e164a4fac00f2a8927ae007956a93cb003ca9e49e1801e52ba082c00f0209131600784c481bf003c06f49dd801e50a2447c00f111d275e007939e93a3003c9cd402b801e00aa043c00f010d271e3138956938719a436c425f841e26ca12dc25f04b641e24dec4bb0d6a1ecc89e81a7073e22224d9cda927ca1f524d6c21f285608fc36e444d889a111c1c649a7801e0eaca0e49a1827a049a49dc3f12bcd07f649d8081010a0474091802703fa0d8a4cec6e7240d046611b811893271a2c6e7498d8c1a3c32016c287005925f6189944a92f31b8ca3b44dd8d5213724b7c6072e7d0db629c836c92c7051c0e5495f85d2534a4abc6a91ac1253e342940683b3010c0ec4925831a2492336c66d05dd252e1878f34928f1a1caff43478c1a0d1a395c6270e55250633f945c926f181c752490b861e242a089c139022511260bb901286ff11241bf4931818a4dd2162c18d05890b2e0c682ca858f0634163469b831a1a6a1cec041073915ee0c6857a925b055c0ac86dc8f471a24b7147218d4e1e8a0ecc1d90e41249611c96aa923f1b8c64a49178dca379a258c68b0961244e346949892171a2cacd46bf8dce1afa482c3ad2a110d5601a835491ff0cfca734249801e0ebc12480de91f308ccab7411381ce044a004c13901ce11d400495ac91d31a34a5347d78fae2322470c6b5093923660268049088e597a164c18d0591234e0bb95de8fe718544638f0b0aca0244770842f27a249e4aa647498b762a2a1b9c00f27050b3e00782ce8017050c065818300164eb2004c7490fe602f40048372919b15b422b8c86916b090c15e954129f922be01780c50e452116307816904a24f4a370c58d0dc2100a40fc00f0cce1b54b26824b281920160a3853f03911d4e018802f21110bbe0ac8962825b08a416982ef2c1a04b2231ce6703ea1a2c304828704a20c3c231873d108a20fc42493650f2e0c24134817d16c9118e2318e6714a239cca28830f04a20a1c0fa868b0c122254449888d13de1e4c3da9365267e0994a5282692bfe0aa41848399046605f40a1875288c716941878e6708c639c4b1b86130c5618fc13b86c51e69118e1878251050e1ba473381f50c121a3c68684630d3a1ad43598e491cda300c9f38f4b0c461f6c3ec9439282e3b54239859088c70a1c4b594231805116e011802702e90f3e06b94ea860304fc09441df88c6191422d4079a266492c136925480ef003c0718593285a1b5a03ac6110b7e59ba01ec00f0092207a01dc68526e65aca01cc18d065a0b0c163824103be0802009cca72e6631fa007c013001e341a009c00f002624da01bc8b11f5a4f9a009c03b002600e417b82c3061a2014141807504a600dc5d5803c80eb003c4ee403d802600ec01e807529f60f3a03ac00f0c222aaa039c24f062a5b7c39793e6806f00dc0078aca805b1a1c18993ae802700dc1928012802b5a1c9a14013801e0c044b78037001e004c18e8aca802700dc0168615007a196c009807704323c2c039899d121626344bc89930dc6093c311801480e701dc01e865b001e01d40398079155a01dc00982191e16003c01d81f5251e24dc1078ab88603003c56288af006e003c565831d126e01d40398013007601dc03c821913420c04171929f257e) (q (ReplayFast.packedGroup 6 0x27e471a86270e1a14e413544fd97e23f34605426b84d613f20c5c53909a6140437b86130df6063433c953703161dec21f850f0e1e1faa3bdc6f72a6e1c3c66b418b8dee184c37d818d2a6e062c38787dd02d2190237bc6f70a72134c59c47698a72140237bc18b0a1e229438787950a72134c27f85010dea18543ee86e5064613642cc955d0c8205a45eb8d9f1ac63b34127855b07765f4a320cb012a3a2cba26cc2ab02d2547457f418b8316134c287877b061a136437b86f5114a1e54155870f0f7214e427f876917ae2cbc31383232aba27e462b8d9f0c8219349f947698f2a0aac2ccc6b30b6e3b84199919e89b314e427e88a50f2a0aac38787a10e1a36ac29c870d09b1062e3bd870f0f4214e426987970e1a062c6d584fd09b32f64048842f0c56185446385b71e16189c77e842107b209342cc418b8ef6143c38784d91072202c3b4843f270a54dc6cf97cd0d12315c597811108c211742a0831b03151fae45286e50d5627e42eb862710ca0a145d647978ef6143c45282ab0f2b187c761477b8a1e1364405843f114a1f743b6830d0ef6176c313861f0c4a0c2c3238283050e1c343878795184a54dcbe68cba8f2b1c3c21f853909a61e5427e8c290f2e108463e47958e1e1e523cbd4652e4a4d423cac6132a6e1bec0c68bac8ef7143c45287dd13f21934128830a8edb135c183864d1b2d0d861b095e52ec2125a2ead7152dcd00ee1dd803b2dce1754b4044cb8dd618ac26545b18b2a4e5a2c6d5a52946425a2bac1cf039a021a237c60f015a05a4755830888bf183c3c987ff015a4dba05ac6e71599016605a80b7003e5212029c05300b10f7e4fc853f03210166257805907bd0a9e474868d0b610166153830d064a063417b845f13aa0944564846f08421b5c510899b0d6a0164534446f805e00cc01a85a50b7e2a943048575196e09a222fc45f04a2093c487445f8c1a00bc01982690f2622549b18a4d0e1a28ca1efc4af054e0c341ef89ed14021c3450343df805e00cc01a83df13aa0944307879504d10f7e01780330c160f7c4e0825104d21e4c44a936314650f7e305802f00661c341ef826904a2276a1efc02f006a1e52168c68712510a9e1868323054e0f7c186802f006600d44f188d705a226c21efc033006a117c4d288c5127e1a341ef906e88bf00bc01980350062117c346828707be0aa43c887b91026077c23788cb0c1e0944134446f806200bc3b68191006600d4837854113d9117e0178033006a251445c82d184a22a52153c68f26520b444aa894d11720a9c49f42d188de157422f858d11be26ec51682d114aa1ba4143868d0d3a23a42d8c43d2e351636373858d11ae26c4515816914d60a1c28584452dde3dca2c6c033006a00c421f868d08c20f7c40a882b0f765d4c1548287084226aa237c9c111c628cc1538a7088bf1ad422f82d1806600d401889bb145a0a1c34682a90f6e1ee44f78813267e077c1688a7488bf00bc018845f11ae26c41288169050e227222fc035006600c421f868d08c220543dd82a9050e0a144ba43e3805e00cc86a90d708da428a1efc0330062290a1eed68704d10b462518fda854f00bc018816914d629dc0c7405387c6014c56483e300a60a9c52384a3006a00c44cd82d11016077a168d36513aa5ff447b42a785a212bc1f18053054e2a942df899b0dba11bc53483dd00b2109451043dd91660dcc4cd842b1442016612f892e80a7014c257855d0dc600bc01a84290862289c49a8a070c1a093c1d997ad0ff60f7a029c2d1054e014c02c842908be16341ee8a128b1b26ac4bd8a0f2e620c64468445f895e1a9c371855d006a128c25d8a0f14261a1421e941110161d3c4d5828b12f501662148a1a80a70b4415384af00a60164284851d0a3629744de8a7480b3117c4c5861f0d4e27e44508a370d4e1a1402c861f0d4e00cc01887b527ae16342d286dd05ba0bdc495895c88bf262c353855d06d20dc452e84bb28de15dc4ae8a750d0e0a1428d8a370dc610fc9cc8f3080b300d401884a30976297421e93cb101a117a029c2d10b7e014a02bc2dd0db9014e16884af0f2e14741b8846f054e157432d8f7900a6015c12f891d088a1a9c20240578dc6260448483bb0c1a3e644168fb480a714e4029805500b2015c0e88527263e49f42d881c910be1dea3cbc46f0d4e1b8c4bf860d1232083c127872926d626da237c4bb07bb1ad47ed42d1895e0f8c55e82d114ca2b0c1ee8a7f08de10a450f446f8a3629043428a5122523cc21eecac30c3e0f8c55e86e30aba2b644fd860b0852287c1d983dd0ff622449fa42d187c62af4520868505a2203c449949311e10f763058990854f11bc153860707c60f7455e45778d6a5c42153c46f095e0a9c30383dd947e211c400802f006a0f72168c03500620b42153c3e3054e1a9c56442a787c6266c1538689148d0a9e3038033006a15dc4238813054e1e5c52342a7948e181c01a80330aee00bc49b8a811592149c49786e510921eec41f884b266227bc2ae820f11621efc44085a5054e1b7417b89668f2f00d401884a30976117c21e8a6888df0f8c3cb87eb08622802153c369006600c434582850ff20a9c23782dd14d212ec43e47eb88621faa495c285054d1fae3028a3f0fd6224c42388130d06278c01a803105a2279ca3788cb276e2512476c5230aad) (ReplayFast.packedGroup 6 0x16942df83db18a61a3466982851b461b941ef8d9309ee362421f869717a50f7e05a85bf07b654dc6d197cd18a6334c2cc82ab0d5e09c459581110b4a0c3434784511b124ca46a680ad125e187c42693d70ed622841ef43db816a1694138859905564d5cbe6868f07b62bbc62d83fd08ce311c27c8461189d119e3d78353015a2a4c42344618d4e134c21f84050f7213fa1fed33909ee311c8cc8c4e87b70f6c66d83db123a02d21edd5370b320aac14280b50b7e1694138830d0e7a20fc42588b1125102d613895370b320aac2ae830d2f9a24d405a8d910962336c62d8b3308c21b9c21f86af0d1a04446d1874f03ea1ec415440b5926a09c4a9b85990556157418697cd0dca1a9c30f80b507b6119c34487bd050a24fc5938bcf0e4e0444107824f0c12352415484210f6e356c9e0941710d609d41fe87be927f1b9421f899d0e9e22843d889f905460aa428c82dd0222467c35a8b248f7b0c345778c4f0e4e10fc62384050f73108462444678d4e4d5c2338c4f087e10146248421085213fa233c61f0d4e1b942ae9537061a1a3c35d868d050a119c5938bcf1b120444107933d05520d2c3db87b10f72505c99887bd0e9e204c45887bf13f20b6c221843d03be0e5429d85dc88cf1a34372843f133a10143a788a10f6227e415485190222119c59543db84e224d405a859905561a9cbe681e927b60f6c6298d89087e11442028d930852357a1edc271126a02d4a9b859905561a9c30997cd127e467c35a81f51742313c626825f0a320f6c6248421188d24fe199863f0c5a07d4627976d189124de2b68399296924ae31f862d07911e7e309868f12564d649ab84f72f9a1e7c103808500fa020417e89f509921ad48cf4935aa6e0ca4347932926ae13dc30995370c7e18b449a8439064e467cb1586dc926b0eac19386dc92571a3c994935709ee5f3430995370f324f6cbc147998f320cccb3c86dd00525ba23ccc63f074a18b41af8439005201f40ff446791922c84592862d0d6a15fa138d5370b320aac9ab830d0d1e09c403a85bf267a07a41a58d771646332c5e5824f041e119ca3f93291a8a02b454a44678852249c6ab89b31ad109c66bb84670c2654dc2cc82ab061a4d5cbe686e50c3e2c8c6258ccb1ade2f2c304824f041e09c46a284f9084235ac6ab83bb0e4109c612781f52d324d0c1d9878f1aae1e643168f3f04e112c666d828518b5119e23397cd19960a1462544678b4a54dc2cc82ab061a5f34347892b08ce1b6416e893528a630bc2588cd2926b2e842588bd288cf24ac2cc89ad05565f3435a8466925f334c4588bd288cf54ac2d28d771896332c6b78bcb1ad21b9434581f50f8e083c34b8467252924aea9b86cd0b4a1664155830d2f9a1a3c6258ccb1ade2f2c458860903ea212c4b5492995aa3c6c5e949118222264a05ac91d1766093c66585990556187c2ae9357199e24a427f8cc70852183c05a8911199124a6be68c2f0d1a2c1c347964f08423344664946d0946129436a86b5199924765838ccb2f9a30bc9ab85a50b7e334c821873d198e20fc27c8827199e5dec2108cc888c31a3408893572a6e0c3403a85bf267a07a41a582a90f6e1ee422f88131aaa118427c9068923305a44ce943a921f07340e786fc92130a4c10041d58a56155a0e9c55503aa074c21a89f486ff0dfc0b989eb142e4dc40f2860091ef083ca888da891c71a14bd548df84a60c1a46bc3d1145d004e65386e718fe004cbb148d184020bccbad48cb8c465df2462c189218122e610c823d047e1b5a3e1c3b706a654bc3e1489d89ee548a448d24905a64742440d43908ea164243ec235027a1b149de485f848a092c164484983d20b223fcc7111bf11fae3888e968f8b0a1c76a47a186d2231a3b6c5b32f511c0ea608cb50d1a398a1a1c3a906860d8a37fc2c505260862331c3f106bd025e04b962e8c9b04fc1c9846d01d9177609f84b50cc60c020b7c0ef02dd176e0c5850f2791175e0c5850f2f0108462878a4928ea3222003c0310282033c3914005844e4e2c3a380bb000a001c10844d982b2585226ac0ef08d604a2228c6ab03164fb428786e5087e13542ec85dd13f2114444f418b8e1a062a16bc6b30b6a1a4436b418b8316136416b8bd889fb0e7c208965689b30b5c26c818b0a1e22943ca862713f21aac3548d3909fa360c7e68cfa89fb3c2c37284fc8907120c29b44fd8776545c68580752ea626a469942d789b2062c28788a50f2a1e8437282d70c4e094c4fc86490d561aa469c8d191dfa3f34301927519f50b5e0c588a50a1e0b5c4fc86ab17890b5e31285d709b2176c78582090b6e1acc0c587c50dca1c0c27e8bc5088a0a2c16b886505ba19e436b45db8316143c45287950fba34e435589f90bb60c2c5ca44d98e1e062c3868d3d0a1e2294387818b0e1a1aac4fc862718510c2e14581690615062e309818b0df2063433c86ff061a17149ab850f114a1c3c3dc87dd0c8213646b98c571b3e04440fa90430552354432684211d9a27e226cc1690ed909ae0b493b0831709ac0c5850f09b11db645287dd0ed9136645287950fba54dcbe6830d0b320aac26c876d860a19543b64599aa6e184c2cc479798460aac43c8cba8ef71954182418b8316143c452870f17fe189cb5289f88def1c34737426b831609ac3868d0a84d7143c45284d30d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ac0b582db2f9a06442e4838b0ad654ac35d8053000e4a8495692af252e4acc194832b008a0e44114929d248e1504ab74007aa6e0cac2cc953726ae593c0f5816b0b920e2c2d284f9032202d4be686bb000e3fbc1868013034e5b840f8835502d22bdc5828af315a22bb412f8afe86ab45dc914922f242248c491a83910a82115c25b42db8b96087a003d7cd000e5684091812100f6007c148c0c10371001e2cc97cd2a6e02d40c8964f26ae13e40f585c9071615aca9585cb07ae001a0b5d64f26ae07ac2e484c902ba054c09b97cd2a6e52b42cc838b032215aca9585cb09f20f5c05a80078d76014c003401385b65b846534007861a087c1b0800705b609aa003c39d0ab60c340b592c125e646c493392f523d608942b7832901ce0e4496b956f000e033c2f8825103ea0d54a0287ad025220bc009416b861a08bc148816b25964b248ce925306520e4414f92bb05e2033ca7687ce852308bc1ce91fb22ce476c8fb832907220a7c8f382f1019e4eea0b5c2d32c1e0b4c0968127088a0a440b584d686c30e7495092ad248e4abc94b91df06520e4411482d32c164a720f5d35709f2593c0c880b50dd21aeca9b859900a65f340f58361064e467c36e86b5295a14dc41481030ad6081c10f8329065610bc1f984c902a60e741bf92b521b64a849569297253a477c1cc80cd05a621f21bfc55b06fe15b493b91bd25e6002c881437fa516472497f800b22210d86347935709f2593c0c880b52a6e0c34be6859904d60b6c35a919f05ba0bf421983610daa0bfc1b6c3ab010d0d86490898305b229f216dc25905b61e541378e1c85b7227c9a2828984a254749e78c3884df18944fc87d50f2a1aac68a426b8dd230546538ead1a46388c12886091e3e547212cc26f06da3a820f5c3ed26ad06469ab81910b7e4cf41f680b505b60a2c12c85992f9a1aeca9b935700a6064430985bf051207ac13587dd27da1f643da830d267a0d2c03a81e90fb6117c0b4836106fe37246bf8db086ff16fc03a84290f310d86b978a8d09fe10a462e42db816a09642cc97cd0d7654dc9ab8053032216fc14481eb04d61f749f6830d267a0d2c03a81e90fb6117c3c9816904a20b6cb97843f09b6174c13282772c0a0fb43168cdc85b702d412c85992f9a1aeca9b8053032216fc14481eb04d61f749f6830d267a0d2c03a81e90fb6117c66f964f0842340c6c38cee83d701d40f49537061a07ac61c82872a3a1f643da8a8d1a0107ae12885bf267a0d2c03a81e926ae54dc18686bb05160c0c3ed87d9282e117c3da81eb07da318a0f5c28b151a2fdc72a8e4f146207aa144c5bf0f3e01d212cd537016a094418697cd04b20c0ca8e828b15d9096605a86bb2a6e1664029830d2f9a1f6c3ec94170f8209641448aed15a22bfc45e828b0d56083c16c821b11621efc16d932704f60e5409e94b485131aec2cc97cd2a6e0c3402980b5032216fc3ed941704b2506c45387d90f6a01d40f4828706c20a2458b879506fe2c3c6948513161610a4589437f8b7e01d4347892716261e7c2878b1086c354643798ae505462b843ca82dd0a26467c35a8adc85131f643e086bb0b325f34a9b830d26ae014c05a81910b7e1f6ca0b82590d560a1c6df941b114e1ffc99e949b03d623bc144828104fe0ccc8cf86dd0d6a13145b6851317050a261a5960507da18b459e8b4f0c1e59420f5c20f05b2086c45887bf264e0b8413d81ea84b32c745cb890115d62c143578623041e0b6410d827b1162164416f82e103d70e54a5a419183222e4405a825903d609ac3ee93ed0fb61ffc0c882512a6e0c3434782891d764ce46f797171ccd0a266c38e3304e210846f74271815a183c2904259832202d49ab9537061a5f3434793291bde13dc0568cb91d76399ca8e81110fb61f643ee87ff101e1dbca0588e9031e38ccbc58e8c83d73aa40c8c0b526ae16640c88b5d03d609c412c8dc309f23932138d35709ee393212cc599016a06445ae81eb2f9a39847268c870aba187ca8e87db28365f744538e030f2a395c289853f1c865e2c9fe41eb9cc209aca0d88a72a6e0c342ae861f0f2a143c0ec8dc32c9e395a0ecc2510c1e00420c8c0b50dd24d5cbe686130b321a3c375819117162bf4475855d0d4e0a1ca8e868d0fb2506c4ce8875114e2ddc21d843d0f2a13dc9948b6b0a122e0435a83610a2a2d34a6783cd0c5a0dfa0c8c0b504a24d5ca9b830d2f9a1664347827107b606447518cb31d6a4ca4a8e81111bd21f6c3ec87dd015a1ffc407876f281623a40c78e2d2f163a1a0c8c5992f9a54dc1869357016a0944347827107b61aec02986130322327c99481d90fb65a5461e41d998ce183c05689610c3e157412886e90d761e4ca0b97dd10d64d0cb6f8c79076a0ee413b822d0c5a109c216863f2cea0dcc37e85a5026e1c24aea81d90efe039408587cb02420bc484841918c3e1a9c2ae86e9050e547434681110fb61f643ee941b282e1ed443a876f114e362c15481eb0882110c21e879507be14fc28a8289032202a41e0825887bf187c2ae86ef1d361c5c99488a91bbe20ccbee851e87b710fc0b485db1d6a32a42ae86a7050e2462138c251267213dc1388ea32e2e37a2138c6e90aba1a9c30f8271193e211463342718852094437482872a3a24643ed8dd72dae386a05ad3572f9a16641558271016a) (ReplayFast.packedGroup 6 0x159c73a493d808224f249fc041127d249e0a08926929308b41199240928b2514971839125c925161cc839525bd0d6e019856d07320d6a49fc0450086478249ec043007e4482497c041125d0a86025823b010d0a76150829d053e490a49ac03f224924be01f911e87bf08dc1ef492b8f3e34ba494c143028204e48e94921924244c406290be83f307e41644927828e04ec8b049218196031c83d491d875e133a48cc51f13f1234e0a088d2922f0fc4af44907803e04d2480c141038123e601f912291db0324066907691a7051409c91d6817b02f4a21902e917b04ec0a49162917701147f348a981f604d21efc39b2b850f6e1ef83da90fb1c3436f487ba192060490642b7831a0adc33b486b90d621ec11a8227258521ee43592b704564b62435c229046e08cc95e485d83b64ed21bcc46d2bc253e41bc42edac1a0bb242cc833030e21ea425c6b70939211e0bf8181211120ce4c48d36800b09b4002400988020022096d091028e4214096908c902f04f409647d382da2d123e5c13102c11efe464831711f515fe348857e8f7b1a34a4747b982b6038416747b7808e27223d7c1dd03fd1e7e0a28149029646023ccc3f729b11dae06e83a52c2d0abe2be82af068619da397c0d7008e057c167472782ba1322379c2870222417454645dd804a007c12a45db896e18022e9ce8d2086375226ec16909b915be2b78864824f5c8409345c989ee13ba2b9c16906125084437456f902623a2231c02108c510ee2ae843a8a430a1c1458c448a3f1aac35386a91a291126143844882c307340b044d7a13643d414f90da88ef127429a8476896f079412a8463803e0a5a230c4f711d911261428cd08887012c11f8086888350d4546443b887a38ba215c14711f104060808677102e05d2212c189030e46221fec42b084a021a1efc3df0a1e144c64843df993a146464943db9962329c2858c9a87831a243468cb88773146428d8b46876b08dc0a393d505e10dfe344857286c30bdc81b82c305de515a16dc72f10b1096e87e91b9030649ba12cc46b0bb9084612d913f04ba41fa0eccc8f08c635da0c8c6b52eea1b520b5c035006600bc86940b582d235fa003c68f0b3254dcbe6830d016a0644003816b04b20764108830d18d230c46328c6f2d2a4d1c4a487950a2a144c62e82db18c1076612c816b032202d49ab9537061a5f342cc868f06c20c9c36e86d90b4a1a7435a83b503b230ec61f8c370c3e144c1bf89f883b3156c18697cd2d2a1f6ca0d89ef282e229c3d783b919562bec5ac861f03b232721dcd7cd077222c43ca8513174d0ee6be68c88876b0944be68c45160a0a2c18187db2f865cf21cec51526b90dfebe688a3113e27bc9a287af2d2a30d21b0c16b032202d4a9b830d04210d5619386d885b7109c35a842d06e61b6212cc16b032202d49ab9537061a5f342cc84f705b6096202bc5a500ad0b6e374825104220b6c3ed882d06060a2c61a8aed24d230e216dc37f05b610a463842dbaf8610a45794259a6ae13dc0b580070322156c05a86e92a6e0c34be6859904a208446348c5f1862318c1aa868905161abc21f8a5e84230a1cb70951d0b4a1f6c3ec86dd13de1ed416e8abe82d709640c897cd0b4a16640b580b504220b6c1b0437f8c12156c1d989172e3232fa1b0c0b504a209642d2816b000e5f342cc8c5d18d20d543ed941b282e229c4458c610976319463785150f290d56be680072a6e02d41868303051630c216dc251094654dc18682db15e631c4183d7c3153e1f6cbc442db87660b6c6448aff0f5e54a477a42db8766182412886e92e1e20fc3fd87af28162bd2108c21104b10a2629884fe84b354dc194825884d7153c1e44259aa6e184c9ab8007064e467c35a854f26da24aa0f5c82904b105ae30995370c5a4fbc21384a3032202d49ab9537061a16942e5842d0a9e05ac303821104d61a243d78353153e20fca98865503d509ae05a826b05165f3461a426b816a54dc18697cd0b3209ac2608c85191232041288303191e506c28988a70f2909aebe689530df908462d281912dc202d20f5d3650bc20c0a0b5c191016a5b8400381910ab602d4a9b830d2f9a252412880870982317c6308689087a31bc7178c30802705a42ed4007884254dc19381eb0b4a4d5c27c964f032202d4a9b830d2f9a166400386092dc2004c1358cb10a1a31fa009c0130a1e31da009c2510dd22ea46508c7505123c7c61c4007ac9e4d5c27c81eb000e1a3c00995370b961724be680b50322169418684332dc2021c45d8959120e24f44b986ab20c1014eafb95f902e9004e29b86b509821b62003d35707da06442b597cd03d654aca9b9357000e4a8419492d707e6097487a4007aa6e0cac0f5868f000e1ad436c953726ae5f34a56801300a611940c8856b2a5605ac923832924be09741f990cc82d706442b597cd03d654ac2d2935709f202d4a9b86bb02d60ca494e82332dc20bc43e487cb0be21d442249217034e21dc8ef416b816a1aeca9b8599061a5f34117829f05e21f2c3e9875110ba234c12883070fba506c9f688a70dde1c5c38987951942084457f4053a6ae5f34a9b94ad032215aca959195065246a412e83f32135004e0098143028e0cac8c44013a3620cac0a09266800f5f340b58007026e048c00991b1028a4be2009c1430296470a003c5992a6e)) (q (ReplayFast.packedGroup 6 0x394c9a58e08860f0c0c25f86b514fa0acc0c682f70dae16dc2d2827109820c34183870d1506289421686850dca0d04342860b2d6e3d7c7128eb5112a0944ba84341931a3392183c6b5031a0bdc36b85a5000e128c1a08b871bca366475c8251060d0d0635a818d05ee1b5c2db85a5000e141c25183410bc9119e21f801286833b243728f9d06822f8c5748c1f04a221142cf8c1326962fc21a0c341150e4d2c54885d708ce3a9a548cdf31bb61a9cabd4a8784a61b945488df31bda36e4353851529362a1c45183b106f92a4676484671c62183c1ce4a879be61a9c83090a11bb50d065a083410bae4d2c5be4a838b7e172c2d286fd287e5adc4f84a259a965adc6c9434196822e3c1a08b528bcb354c5128da126960d046b2430384e2179430a8ee108421b941868a831ada2fe4b428e591c02094435383031a052a0e541870d04e12a0e35a82710bca29f40c682f70dae16fc30a8ee108421b94003830d1aea38247358e6504a21a9c3048c010606342a4cbd347293517962f28a830d6a29f40c682f70dae169434286151dc21084138830d0e1a2a1c6138283051621b467a89971a392a1e1558cd117a254b4a494a858656211a541c5e50c2a3b842108271061a1b943868b2916262e0c5a58ae10c1a0944355830295031c3447345e58d6a001c192818d05ee1b5c2108271086613042f28a7f0df90c0e10787292d290ace04886910c220accae985c684e3001c35a830d060629f40c682f70dae16fc5408a830a0e2a146e48e671ed222543ff8271281639549a58e0a950b1ad40c682f70dae16fc2d2830d150a16fcbc8816302d25e4c75494251bb92a166aa96b71b452a0e18686b5060629f40c682f70dae16fc2db85a5150639b47338f69112a505c60188b11a192a0e18686b5060629f40c682f70dae2a0435a818d05ee1b5c54186852f22058c0b48adf1a460a2c6134a838b6e16941558cdb29262254a0b88b117b52a062db85a516ca2e5c9b18895282e2bac4588b1c94ff14c446c4303800e0c346d78a7d04a2001c35a818d05ee1b5c2db8ed70b4a350414583032fda30b253ec0070649244e1428912944b363c2878a249497189430782512a3a4d74a0d8649209d289666a8d8e856701d4348865b05664fea4cbc60d132d17962df86fd144a2aa45258a850bca5dec31283bb1de51a3e34784d094f7289c5f64a79800e2946528850694ef0ba46e04a7596aa2d4459082a5161529c619e839106ed29ae88f826d239d29a69a08877025203bc8b44a5d800e140252ad0090a01294656f8500949b1dcca184a4981de565a4a9c47f12a5176e33785da93e7031c0e14039865200e2495d42b13e514860a0892a8963148425843ff81460ffa26ac14909a904660a38118915f00fc4574225844a5352523c09d2741290e09c9504917b050445e46638c26378a265c3a50cc50f162b284ca86bb0f141ae4577897615da336c6670cd9290635a948a947f0eac03b4a3d80623882370c6210dc126160c68984946f465412e909a94674ad412e91109463021c501885e8b8f1a442e386d6945f1964bb9495f8ffa257c7784a2d8b2e28e2515c3a1070d289e51385150a1e2faa513cc150a1a2fca510ca21144e2d542878b48944f143428a8b7e94432e245a5851b16e905be047816e943f453c1ca914c9437031c06791449293252491f822f24a925fe4bf91be8faf1f5c48143b994360ee45a4851d16cd286e5b98b7f0a2e2d52509d6b11426146c28c8e129427387c28e8e78822b050408a49ad942626b48c3817b22e926b650981851359284e8db926d02ee48b2507d239238a05dc9434a01a21a48e40bc928693f7031c065907e93ef40fc0bd8f9693e7545c1108293058927b6b34888693d305048d749e7804202c24dbc2f7067524a64949288924326dc9444009a4e6477493f918b001244ea476c8ed1241278e93d8401226d264e4c9817902ee42424edc7af0c01178e2f18f2293ab0ebc36b41058cba19cc338810491db033c476498982fa05fc87d49839312260c93649cfa47605e488744cf80e201b426749c9846650124e0c0070a0d211e4238de085670acc9f049bb938226ec84781872345270692b90bf031245fa4dec13d135526ee0c1818521cd26264c490fb02f248b24c4c17b131126de8e38183221d26ce4d9925c933726444db91788bc7266c2f18179211d26de0c190ba920f054c483496792ce446a4d9d0eb0306469a484c5e70bee0fe2161c2c712120b0a4d8c4e30a0526b60bf920e85d703cc17549ab85a6001247cc04111f1133604284cc93530a4c16449a590d624fc39a44cd8102133242cc4e50a0121460a988a8908f21448ba8179213120ce42c8833108e42ac8b4499b8bc645b24c9d0b1030645ba4c8c17702f242724c5cf2d1dd63d1477281771dd126260c390b69307432c0c0920e9303429c0c1916486272bec5c38313165125fe0c1910492f7051c9dc488792f6221c8c3497badb2061c0c29098910f221c8654929a47605dc8e34927924e24a24bad18b219e05f4909496b87420e2a4b3c1832105259612895aa92c3156c2ae8eca853b0504a02429b853a45ec8c0829b230525760188035005e425247cc04511f124a6494915f027a46024acc223043e21aa4aac031006600bc845429783c60a5a4a9c94d070d02f604780bc929b) (q (ReplayFast.packedGroup 6 0x10843f98cb32c7e261c01c8b7504dd261e44383dd87da196a0fdc007193e0eac0fd83dd2a924db4264837302a605644b5835d0372001c423898b02a214042838cab08420a4404e863110fd25ae0dc898708425272272c7df27cd0f76003830d136e0c720fdc3ab000e327caa4936d06e60cec18681fb06bb2e1c5b4830596522c4cb988b5a83f7327c1d5954926da0dcc19d830d2bf6058c0038d15060a283c0fd8c4715725e4463041fba6da3ffcafd954902c605ccb4d8a2314060b240f481fb2b7e0f741ae8a5e87bb0f1cae7435d98960f72182c18d2bf6040caa481630122140428384e502e205cc4f584210c2a1fcc4b5835d0526541c9b8863f14221a7430e8a5f1a2e223499883050c8e09bc6cd8cb313f10d760b18a1706ba08041648283060a223468b8a5f94be34aa68bd4931ed2395a68acc9f075655249b6837314fa0cea137cd9d113e345c9918d15180e306c28e826e9a2f1814b428e7f199f5cc469243dd999e364c5e88d4b1ed2093c05683dc999f345c5df8ccf182d345e129932311be1a0c3ed94ab1bbd34565f696831c4922e60f188b8860b4cc49b283051af6366c3ea8d5c884b109486681852135297e7418ec51b32397475c86b10dca5124145843d0ab61a2452f4d07936e52b2682c1eb140132ce6bd8cb31b353406a0181c899cb43940c191a099af19cc4f593f6937b03244de4cd58bde1e9c20d4cd383d64c2a667c68303ad331e0c682c7196f19a436b4cb38a3a3572655c65f0cce1b5a654cea102d2366a650c3af0e4d327e1d58726993b22f44699184882f0e7c20b44ad993a12b46d24c9d9c8e39ba649ce07095637f2121c24303fd319e6338c92992b35cc2558d68992736f42568dd09903320425684a5192d320664084ab191517062e185c1010d32260ee935e990f0e949fc4c79a78e49e4ae74c77a5ba452c13692c698e30e641c8931a98d35b6c010967898cf12ac2528dc498cb036cb614c6385d606e2504ca09058d31867208e5f0a32392a62fc7fd150f0ba45434c47988e3b1261fcc3f063f0c8418a8d9886270c4c18c831f18a1317660d870b1831314e96295552549312e3029766988f3a7c7418d991a5605a47f14c3fac862e1a18ecc47063a30fa623ccaf062e314261fc30f1b3130be0718c2e986f04fc61b4c3d81ba30ba61cd3f1040130de0a591d297532ea492d913524c6475c4de924e986b051c09d91e8985f59d4a0783e8984b1084b3a4c238e1a1c3c74a4c1f829204ec8fe4ba1a17a2e848674c1d804246ca5e9cb31061e2c0a211d64701611076211841d06e52f3e7b38c5b063233125d9d0f1214a0b4c8704ba99752033c06391429753496c06491349743162c86343df82960f7a50fc13d23ad25164a2826d143d2dde5bb84ad094a30225bbcbff09562fd25bac6850d061a1c6434b67a5da4bf4969915b1356480a0f2c2bb04aa07941624b5981620fc4010946a969f515c3349350969b3d9c5824349874a0e7c1a44b4ba65a1b725a4c2970ced071e0e38ed8967b0c5c18e8aee95ff354c57ecdf7054a33aa1bacb3106ea2e6257bcc2117822f4c1528c1c95e73edc2a0905e95cb1aa43558d1095bb156c37482872d7e4cfa568d1d924f611b494047c58dd21f12566c70f192d1a6634c8e49159712ac2528e70959310f43d142fb8e161ff217cc2fb05f12b16219842f010d2b0e041968a957b08d4a5a4937957a14ec29f9280846308c449b4abf8c7a1b7255ed3210a824a1a05ec0c701792ae69ca8d9a8bcb17946cc43c981ae0f220fcc2f303f12a465488b9a956f178c4a482331325283e1738fff141d2ace0568d4895633e5c557cfb902f23c1a0fcc29303f12ab68d4818321d926064c091d892cf259c89b4aaba1c6466c0c1925095533aec6c982a51a490dd61ba8b9c8bcb17947624aa7a04240347fa8f3b13563dfa552c6b70a492a7e54f9189219a05f490842b3a2ce447415991b09543060c0bb909f102e42b254fca9f22ee05e484d4a9f830605dc85c4a99adc22cba548ca9116c92a5e0d98b88952b1864aa74a9395261c443878b9c95272e643868b9a95232ccc0b68b1c8def1bdc38787111ce51bde37b8e70943f287c1cc839122a52a3e1ca8399261d166e31585bb0b352a1e99b8e5e950718b420d4a73819e032c8764a35946a497406690ca946b033c06590ea944b3abc6d38eb2943b0564bbb4a1980060e641c8905a93e316eca4145e5854a34aa1ceced7301a3b42181c711038d09c62fb89eb201d01de0038271000617dc33885630ad2159c35a830d0bca01dc54b8a3529ca2a3c284860506a627c42108a19129e0e745394077943a12fc13884c10d6a01dc32e86df13ba1b5c8058303042e55b47ec4a1d8a0e09c425f84c10d6a01de32e80770bde179c31f84332a15179613885f70ad2159c1ce82710406140438682710dbe407c55d8ff309821aec23285e5102e121c7be46df8da650da2f2c6710d6a5394194906d001e10b436f439d8a620e7429888d91439175e21f97b48b3f05a42ea4271865209c21cec4470a0e13aa1a0c34b0cb50c1e3438c84860710b437e42f985f2021a159c9ab233909c613886b5097e0c341818a7d05660c1c1a0870d1ada395c341898d1a050d0635a818d05ee1b5c2db80070a0e39746e38d7516c639ac7328ec904a2182430f8011073a) (ReplayFast.packedGroup 6 0x227c3929492976f1c2c6c04bb58e16358a5c4c70b1aa12be66fc8d091b912b9670382a519dd2ae63858e1286930d2455c8bf50d0a26345dd4ab9869210c43228e491c2e2fb46ea464584a60c643228ab90c160ecc2d083e515f232b255ccdbd19c21ca6342898c8c8b0c646788dfd1b660a2c342831286931ca41a486451856300c0b68bc68c8b0c643858bff2e622f0a1a4c7290632149c5728349178e5cc4601434988620c645c4860b15720d2432286850f2b3d7c62a888c8c8b14745dc8bfd05160dc43ca9305113e0c9cbf8864510e12ae618c862b0d66168c2bf8ab92e6250945e04ab997722ae45fd4b89976a5f9c5ef4ae586322f9cb988bb68e531ca42188ae50c8e2e224cec28713392e265c48bd197a22fb634285a097a339c433d85a097132e246e4464786321f5444f93450e4a3864323834695cb2b945c2ce3b21fe382a572c3190e16381cb988cf89103021c4ee87488e530c64293843115ca22045c287290d0a16845c4d7e719d91ca612986e31a1a39b46e486b127ce083c3058728970b0c64354851d0faa261c44f934527ce3864ba186550c8e4e446738c3106e20bdc438488186322e1418c862711021a14b98937f07ca3374143860b18664c8c90282f702c60ec42798cab0b4a16fcb5b8cf69103189c35482531c0a33bc10793cf0fb6506ca0b88a71102526a572c3190c561acc2d1857f15ca2e245e89493111a4d949f38d35284a33b25e8cdc91cce1a0c2d04b8986321f5444f93450e4a4f9c70c97432926337c3239390970b33f4b988e0a95cb0c64572973119ba509467b4ae599de380c55cc683131917465f98bef054a2eda2d0c3190b4111ee1cf838a85ab10f41b886ad112a224ca0b881b2e8a222c6d482d50b4a4cd423d444da60a4c0c23591ec871b2b9469c4349871a3fe41c5844d069116f667f8e44860f145c18344dd85161ac418c888d1572174216bc18d0dca159435982f728ca0b5c36b84dd0b7a1bb41778b85061a0b0a5c2cadb15cb1f5444f93452ff92b6e7048bf11c6210f4129855b0d1238ba55cc88d104e224c371844515b50c7e22281690a2e0c7c1834a97998230a4543c311130d267608897bc89bb52fc358844b276613746b284051b1d1376a5f86b1051613744fc8e53133a3a9a4f5d7311ca9267634494a893271a143418d6e8ef70a1c172443b88d611a48fc43138c166042053c77b2e15015e0538057060b001c42040a780ae2ca41288c3f060a2e1c5b48b89014e2a5c3fe94652a422e0c5ad899308762c4a182c057170e2da418983049287228444f94691339233628e935c80af015c40cc00712bd1a5e22282e510dd11c61288572863f0a1c34082e58dd20b92183c1691709015e053831f150e1ff402b8e831b32397421e8d2b1d8a3a0c3548c1910324f9c0c686910fb232bc3e28eb880af029c18f8a870ffa0c1c6688d9b17a2015ca90946505ee27ac15586dd1ed2083c2d289431129015e5e88cd11af635b421e86850dc63144466844905561a5c02b96cc860f0c7c54387fd060e3a1472f97311a590c1e05383072a42519417b89932c9a1b742d28ab90c0a11c46888c0714230a2c9d744718c0a11c4572882f2e623da468e8bbf112a2234991941726ca058c44594cf14212b965fc80371a0511c672c8d2705164dfa183cae5119a0c1c6888c071d024f9c16c87db05ba505c36e85a517d90c1e183847118765cc46424471850e4dfc5fc8d0308e23962466cf0b118e16dc35996450fe6545cb0c8fdb05ba141c1929703260e4a9498089eb261a07d446648199dde3af460c8d2b05b24f9c16e87db0dba505c40c4bed9a22301c4588e809573305c69280371d6911c612989870aba083c7178471287128465f693e719e90c1e342830693271a143418e56920f0544276474f8d661a44a9340a7814e127a1aec99306b916861f2939087bb07ac50741fba8e23a82053c007014e2e245b486a903f614245708b29187e526c44f93452d2a2c4a053c00707ba3a1448381fb0a12327c2518ec526da397c342843d0b420c849b1889511261e4c407845d020e04444238cb1014e02c404c8ec50c1a0c846cd8a1104a213c417b82690cea21222d0ce5f1d8a1a1437185090a021bb429984df1c563b0421e820311262234407881b08ba0444658818d1a5a1ac49e5836906e23afc35985a10cee3aec141855b0e9d21d6358828b10e928467628ea1088a3a846cd8ca927924bc24cbc5bf04010f7600381fb07ba14dc2808421193e241c9b680b70cae211a433cf951f6d0f760038c9f120e0f744cb831f26da3fa40fd85330dda142417b8ae51422219c9aa86570cea32ac42382c90b7e30740584867a6da128c05b884709b20bbc32d86b310cd297eadb8faa87bb141c0fd85330a12128c1ee831f0fe62b944338a11aef227e2433c8a1113e206c3928d171d0638a475e837110cd280e1f9883293d739fc72b8ccf1b25265ea5683251359261e4cb887890cf3a0c4338e5c920f06bc0fd426f84de1f52468d49b268e3ef2430cfbb1eba060c78444258ce2199466b435da30243040be920884b7109412d426fa68e237a0fdcc9f000e02440fd832d06520a0461f954906ba09bc483883309b20564a56811d10c2196c1b0802511a1241e20a9031120e06e2137c007187e57ec1408fff02c60ca4443825b0a0e)))) (q (q (ReplayFast.packedGroup 6 0x388c309800728f238ec63f81658d461afa008ce0b1c923954a598169060e4fb40088dc909f6593c99c9707203239c433c8c8f061a1a8c3bd40119c1618a412986e92552399c9c2830d0c1e0042093c07302ca593c27d970720321714186825302ce08242cf8651024e39dcbdb818e82cf13340b38169105e1924639826f8d3e1afa0b3c1671c3e5edc70d4209ad5213740b48e3f1a52320a0b2c073062a05920c7d7cd1921059ebe68c7482cb0824152869f0ae20e74093816502d2343a0b2c25311be17543ee8dcb0ede5f346488111015a063a093c67f0d3e0a9421e826f0a3a129c3ea816702ca228444f880f10365da4b7697290c9e517cb7e828f021a0dbc093439d8c4e094c2de839d0b025f3463a811110f25c24b7645bd9c1a5c5c6d94571899a13740b48e3f2f9a14745438c8289bb237c137941b1c7e229c71a44cd9bfe15c46fe4209800e094c50997cd0412133426e81691cf2328c354898689bb094c2ea826f1cf11336b5490611ca1082670f8e072e2e36da039c52708aa13dc3748073041230345f28c030c264d5c21e86f90b8a30ac0c68c210d46129c5d882870f450826039852709ee0744003889d28f613bc2e295a10c26544c80d82e706522bdc2e896730a3a1694b708ba680e701cc003852709ee227427785c503b2058c358816d1a6a2be48218c4480e7001c313825309ee149cb4d81d1113a155ca3d84ef0b8a184c21b97972a961334a5696032cea0c340b18173203603043308a23040e283c46f85ff03ce1f6ca0d82092782229c13a85bd09ba01cc200897f13c513763ea84dd054a30cc7738cdc89bb31ec77384dc8b7b16f43ea8ae48d2f30245d686a9050e1a5a18fcbe717fe5aa45fa831f17491ac67678cc32b0e242a328ce791c3e34a465140119c1639541d981690021192612989c70baa384a323c55b283d190e351831e89bb36dc1378be08023004432184dc8b031aa428c85808c8b1dc440242f9831a0be22b8c169138d00ee01d84798852015a17cc2f90db10b6e12882db2dbd0f9612896f286271a7c3548d80816b094c145867b062501ce70982a519e100ee02b8073007602d46d78d8f1b0635943ea889f27d65dec6ba40b58076015c03980b5185a3a6471e8eb3060e05a4418941b279a350205ac0b502d24ecc1f28e1518160eec39583150e710f9635483e5060e4fb445287d487cb2fc418a9060816b4ecc73d8c13062a1aa4a4d889f268a094c9e78d208077015c039803b016a0f946c88d851ace36b47da867b27da225c76043e587ca2edc35484450e1610146b143e58e16363205ac073063202d41f2816908f2303470b8e97077619ec26e93910862375226ec6510c92194c17284da88f31ac471d867b068e137467e43e5816a01cc758867b068e3ac433d8e7d09ba348a05ac3e508f2191405a447995720c6435485190e1641845f743e580e60f9423c870b1cf111e6323870b18210f963858e1e8077015c039803b07ca36446c28d671f6a20b49f6889706423da46d1865b00ea10c41a581e908be35521f2c03b00e60f946bc8d59199a1aac202843f1ad10f9601d80730d520f94a9f87d5113e1c94a498d6a87cb1aa47668d5b0a3227e444f93eb241610c46a1403b80e60c641f284791c2e39f40b48d1b051600ec724447988f215c4358c3070c8b4fb49784571863227ac69144799c462fcc0b48479279a33f223cc16906321f74a0d93ed1132238c70543e5863201cc2b883e508f210c432243e597d238346fe8cf104a61a1421f83e51c5d15c618c86a90ae21474358882f177a5f9c5fb46b18c4a0c6412990612936228c44f934527ce5d0c48f843119c515c618c882f19e65f9c6ff4479980a2eec0b4851b05164e32225c68330210e763548db5298a2f721bec3532f8620444a0434988f239ba16bc3532552204c4a04073869210c416b8c2d1c7a36bc6fd8d41051601cc3ed83151c3101ce1d986e904a6183c039837d2e3209dc1ce42d788620d2437282d71b0635945ec8d530d5214741d98cd904be35d43ea82ab087a228c450880f1036112c6d589412dda0d2c1a981111b4226bc62c444ba7b20df46d042d7889610c416b838d15fa1ac42de85711d291ac639083150a3a1aa4358949a8e432f141528c28871b210c71c42d788620b5c70a8c0b1ba634641d9828b062a094c70c87db0f262cec745949f00e90b5e21882d7062a112c1c687d50d63228c44f93452e865f721c6cbf119f6094c56d93e700ea1f6c0f494aa85af36e46758be30faa097c44f838d268a0b5c9f3831118d90d2621883490e422f6c66d8d851ace35dc6aa86b10c520ecc3ca8dad12f226d44499492936b203c3da894126f20d2c1a98c5b1b4626be0c6876c8f2b0ecc31486b10f2a25e6155855d06e2083c2c8897910991e564ef862b0d6615fca128da28e431c845db87211712182c5da89af0d0a0c843ca49af8e1635ca390cbc10c1626bc6668d59179a35a41d989b50556083c1278720936b26e431586b30afe50946be49af8dc626bc1d989b517721f524dacbcb199626d412f87d50556228c31586b30afe0df46b749af9d9a2f246648d57135e0aac1078bc329261aa444a8893111a505c40793310b22504423489f897870d2c1a9865b1abd26be4d7862b0d6615fca128d5e97833b346a38d451a861aa428e89f91773) (q (ReplayFast.packedGroup 6 0xa3e6bb806991d2203c03440d18e1a063a05cc1bf04f602e405580d0850b0a14489820f0d5e22c454682e105be16441ca81f52969098e1dd8fb52a4a20b20b3c8e9101a4da200ac18f002a098c0b38acd1935059e0c7828f0e1e144c18d8ca31916059c62b42e5862a0b9218dc5390a661084612849f190231ac0569108851f316c18a828f194e0b942108c6e85cb0944056860f27110a3e277818f1986184c3168c5b062a12ac4b986eb0a7214cc2108c25085a127c6478c6f06fa02b465c974d221214fc86481cd066e170431f4263802a063c131831b051e0b943878e790a1e3604143825102d20c243ee93ed28ea3912172c42108dd0a3e0c7831b09de14e42998455093e0a3c3878a671ba2391405681110c26309426b853b0a7e1634864428f831e14e4277849f0a66115418d86eb14de37547248699015a0dbc30b859e84c700540c78263051e1c3c289847908420b9223cc5130d520c6c1438251150e15cc60842e59aa216046c6428f884200540c7826306360b943518681095614e4b3a828f093e13fc883426389de063c29c83cd0a66115424f831b04c61b9438786a90a26184c23c8c2509ae02b4b538c670ade354226bc62d221243f42a090cd084e0cd419b95a50aea18fc12284d684c70c6c2998455079a1bac1018acb296218b4309847920361804126859f015a37246aa843d11d21bcc22f881103ea098c2ae90330f2637bc6fa86f515e1167e612862d2e9a442429f842721920cdc2c685750c7e04442e181d88adf418c1ed44ef831e145c277852798461fac74c45178ade1c343878cc089df063c18d84ef0ae20b9438885171d6513be0c7831b0a661084612832509de1c3438785131d3a37da277c18f0a7210847818163184a0c6c29384ab0e2213bc6fd853f015a430cafe90f88a4f0c6c6d682510a4d11be18d8dd51b0a39f4143825108dd13be299818f0a72127c98442e59d6213bc6d6428f851e0b940568d5485cb1114143816905c9160622288ac8ae31c343878e951b561aa42898a968adf33143888cc28a4f37e476c8dad12ee0a1c34945199d6239c4b8e912911d1117e3748df9133a372200ac42100290f6e14382a6802b00540c783db000e117c28c85270e1a302a293c5270e1a374a293c6270a1e093c30780ad12d114663868e7a87b7001c0c7801508be0f6c3868ca5068214621edc5130d520c6c38683db0a331c3428986a90a32354c8308be28a334ccc26ed3ed03150f6e6098a871b1d0d0618d831518b1005626e80070842005474c8c9b1cfa3754a28860d076e02b4ad48894802b2f3c0c78341002a142c28b94510d0e2234a2c88272b02355200acd911d66377412894510a3200521a0cbcf0a720f6c6628ca718de183c056933328b220b434187ff19720d04a48451983d207d403a8ea88a2f36bc277c28704a205a418494212afd13760c7845f800e0c946128421084e14e41e6853308f2001c7818507262a568422f888688d311a423a91ee85cb0b94abf44cda29247c497784a7a5b626f49624479808e0134541445f8cbe073c393881e87c339cc76b843d0d5a36bc6628e730dd20a1c1f04441888233146479745197d110640788e91aee399c73686ad0f890f86346856e873b3054756820f1a450dbe2e98c9a86cb4974910817921d50c7e93296ff235d0c4e8d79265030643ca183d0e5243a05e492a42d7a1de5a3c930428f815a3772137c8952926323a104c8970d0e4edc2e78864824f1a3418d8126831f11e40084167887e05a4354886f031e059c3138bac831f05a44ab4011802200ec02b818f1ace36146bb82091b220eec28b8f31105a20ac407881b04de36b4b7689410c9e04441a5837118b60aac0c697550eda35549e18da284df1ffcb2795371aaa0c3477a8da30cb601d41a581e908bd08266bb84f70a4e5a6c22a84ef2f2e17141b28d5502e206346d181211182316a0c7c0110076015c003820904de10fc0c78d591b020eec28d977b0cfe20b441589ef101e1ed4be68c4d02221ef42eb834b0d861b1c147873d1af90a3e34a93852912161a0c7c05700760044003820904de10fc18984051ac610c4253867f0a32063c2eb81112f9a3122137c209062635a4a9f8d56841308246b48d7909ee149cb4d845509de5e5c2e283651a8e05c40c68d7d0242230462642098412147414784310a3a5f341378d8d1a92313c1d981112dda20443ff8d491566183c1f0426f89ee149c27795a104dd0a3e6b584f70a4e13bc22a979702e20634090826f83a2544c17342099aae356c27b85272d3613bc22a97970b8a0d940b88d43031a357c09088c11891063e1dd83b71a85004601d801100ad059e18882870d1a0b920b2cc8f1ce2395470583110c85049e2ad81f5088101ce6fe8c731c2609bc706401180e600440938c0d182a300c00397cd185605945d84127824e001c0b3818f2ef60824be68bad054a2e7a104c43f02d20a6418882870d1a0b9434f8696831f001c60882a51779059e0038bef17d61a7c35f97cd1745049e5fb80072f9a2e94188831e802301cc09384310022094c0b386290dd2001c0c7972f27da08241868311270a2be495497cd197108260c78169000e1ba457c97010ca621120c7c0072df61ba473e8ddd1d625f3425382d70cfe329c7548311133a1bcc2ae81e90cc63ab20b3c0111c2e) (ReplayFast.packedGroup 6 0xd061a08f1488cf58ec24e410188b611fc080838688bf456490092d125d626f497d444f8cb2197c24d40b9a1f602e4916444580460e1a220d1cd225e48844de921a87c3122443943dba26e49448ec9265137a49721ddd1db24be499c92989bd22710df64698c9d027e457a093c045007e049c8a89141229a2a8c8a9436f869a425c0bc917286d3264491b434d830605dc85a4341868242340bc916a8683060c0bb90ac863741f488b818322650a3e290879f051d0c4690c817921c10b7e110821f004201f406042cd86420d02153c149186d06a693581a9245505d65c28d66820315940804095812a05d2147d2630286051c8c24267a102099c89a417d82fa49aa0bad3f113c204cc0ba428da19206248c2426f898212fc043426783064462104d5c51f5507b64629180835305e487c417da36a060c87c4167a292129c8f841659eae1ff2097d267030643d2093c045007e451a086c123024252b409740d1a61211b48f940b982fa46da054d52b048a18644ed406983ea182413440158a6e334a008c069002a0042039d4211b0d01a60548069000e01cc6c08069000e02a40398c971c8a044429c8e97093e02e406884671cf103461e384f901a24ca48e0865f0a8258e48c340b9802a01a40548073000e3a5c64b86e51c8a384c6e883b30a72183ca05904304a21fec744970f03523a3a039c069000e005405480b9021a385c0398d58821b14e43878c9b1c921a64aad8e7c817301a40038539093e02e41e384f901a24ca432f93552c725ad43878699021902e6054801501721c3c70b40b980d20054054870f1c9236143748dd5076614e41b7860f281609440d487fb2e1e3a4a054c069015202e40938165000e328c2228cc30d5210120b2c069024e02e4003818f015200546458167000e14e46358bd5196a06a4a4b8cba824f063c05c870f18b6323c0b68c44817301a4003818f0152144429c8015017214dc24f8127297a059418882870a321aa40f684711ca107b62529063054d05966b9828f1b19049e28884ab0d46418c833870f059a0f6c0b240b980d2001c0c780a90a72005405c8167035207b4474843d10221ffca0582090dca1aa43878deb1aa20a1c09342099bde35542ad845e83db001c0ec86e50c4a1c3c6b98dc51cc60944a058801255106a631586130b661a546a783a526b1059e0348007031e14e424f8015078e13e40688455265210bc32f93552c7206a4b5a8c7915a2150408640b980d2001c0c78539093e02a405c81ed02ce23a440887ff0412502c6f8420991d220443ff870f281637d20f6c007078e13e406893290cbe4d54b1c96b502ce129408641679cd21c3c73640b980d2001c0c780a90a221ab41b88167017207b45658c95150e2dda0f6c6ad0a220dc40b3800703da35cc3878d7683db1ab4288837102ce001c0f68e7103e32a1c5ff41ed8d5a14441b881670aba0a1c18881ed0e1e300c307828c83db37245438bde817301a4003818f0a72127c00a83c709f2034422a932908f6197c9aa963903525ad44bf8ad0815300540c785390172134c29b882900d2001c24f80a903da418c373800703e21a8c3878e0b0d7e359a0f8ce3b1c0e358c35483da817301a4003818f0a72005424f80a903e202e40f585371bfe387c6ad906720c626720f8c00703db31fc3878c7a817300540c78069000e02a429c849f017213e41e380d12652197c9aa96392d6a04368e092810306441a068d5a10242113c9aa40b9802a063c0348007017236ec3878db681730054034818f000e02a405c88e9102a1eec068870f0d4610f46b386e9050e0c444ce87a3151a157471981e90cc638da068c8e910164cc471d86a90a26526c5f740b9800e382c3878e06815312946494069831e01a40548c990e1a326a054c069002a063c0548cc518fa02e428b87f3197a0dc428986a9191a4da440d88a129362eba05cc01500d202a463e818f18da331431285130a2e502c3fd880311062b8c3d08cbc8153063c3868015031e01a41048517031e034430a8c8f2926224c40788950f26226462d8bcf12da25c4647843d0d0a51f49e2810d02160d2c32d8cb90c0a0d341a8826f04ee2ec4128945b04ce02e40f881ed01523c62137cee109621102104c01500d2063c386820918de502c3ff826e8413063c068c70d18fd01a60c780d10a4e03440c7857100d20344104428d87661ba431482532f5a56ac3fd883926c205e42a14209831e3b645e782090d8a1bdc47488150f76244c6a04209831e3b6425586810d461bdc4748813110a1b2c1718d4080d303440c780690ded034600a818f0a72082414680d11ea6360c1888d831816261c3558d1881a30344104428d802a063c104870d0a261aa416f831b150e0da4600828d02cd0da60c788c706d2059c600431b831e144c354837d05560dc418d437d918e0da418dc1671ae90b7e00a818f04121c3428986a91aca2a1c5f84209841236141438e990d0e2f3c61342cd9aee3644147c4a52ab508265e78015031e08241478acf1b5e1aec2c486b30c563c2c2db88c70afe0b349e38ed1064a07d495192a70e260e6445587f10b5e08dc11a894a851f3b5c2ae83e084132f3c0c7828f05be0824306802d1805082614386870dc6129421e88e90de6203c40981e91126082403a8f690d5a3b2a16fc6b30c56168c2bf806903b1))) (q (ReplayFast.packedGroup 6 0x4844194167800a059cb5e83290022260c4198fef051206e20b3c0050652059c83984c70cb2197c50180111fde52b4091846f024212740418535004e0da61c3862b0c7a51520b3c005065200440b3834d94a226b20b3c005065200442e08a5113050016008800505c6059a18ec70f03b231140b68c5a85c707340e881a303360cac263844f07561a3a16fcd411a7e1c44696421989a212620f8c1f10431059e16f800506560b8c0b39517059a4b6c952825d21f5059e16f82e3000a0cac2c3819b033e0b340b342e3800a528c00282df002207440e781fb039a108430a842f05c6012c44089e704410b8e195819b033e068c0e882e308be0c7443e8bce85c74c2c6ec85bc85bf004400281d114a10a5ec0587fc81ef0a5c07b8c28852f1c3c3888c2c83f72b7c807934902675f94b3940f78e1a30aa002c011000a03dc30c80072f2e19640868847082a06e40988127075613442189674824f155c083c93712bd03de002833b002203dc55d8107064a1bac30986f5024e04cc240848d1691049e0dc8a4701ae102c14882df14760084552410781ee545c55d8005067600442328107026604c47f781b1052e0a3c19286eb0dde184c00386f52ab22434476835d153e2adc4aa834d10324ce421b8435070a110c8158367024e07ec402877910d21c5c36286c706d107ee76392730d8e58d2083c1b909320c94375861303f610a421b8a3a81ef041c2a780f6850b12244a940f78c32001c08383ab002203dc09884d081ef186408394ad075600140088465037210542f180f726922ce207bc35d0466262c30986eb07924e041f683e7004602741e28601070e18c407b4267880252e207bc34100860d7449380f7050a17e406688170d8a433a083c0050676004430c86ef000e1bd4171853908c24ce42149675086e041c7f781b1070a0a3c2f1835d06822a7c4768223078207243bb87790f5621a413e871704da1b1c13343c19d8e1bc4363826d18222f5c2e8851b1855041e0dc8499052226fc04f810685c718640038005002207ec7f781b1121a178c1ae8341153e0d343fe81650d8e0b8c133826d177d0d3629f853b1d8d07ee0dc849909fa0f3c4df83e7020f02741e24005867600442958005020e01dc0fd94ad108e57cca2680b1004208620fdc1b7036a004429585310a6a041c24188f9067601dc1d580050c321bacbcb85c50ab21a3ca5695f3289a04dcb5c831f108e02c461e82070466008c31595bf0b9a463c2c683db125205dc50d86c5151e52d48dd856d2325041e00281b5002214d408386190c265e5c32c865f093a28b45458a3883e31d241104107800a0cec08393570649041e00281b7036a004429a852b0a62142408386eb2f2e156432c865f093a257c09683db0a8216340efc179220d04b61cf80dd187a02c43158444820f07ec1ed854125ce4bdc8fe9155137a4b32002c0110a6a14ac298833b14f20014242848308fa041c55d85d50dd61bd433b81e30a4a0882083c0110a5629e4002847d090a52b429a85310676041c2eb86eb0c261bd44a6890d131619dc23186311e22176a083c0110a5629e400294ad036e06d4232890d0bc60d741a081df01ef03dc550817703061b1485d40f781ee1b1440b812d02f2457207bc99122f1001600885350a62175c3758613020e001455d93bf2fae00a401081e10c563c443004005820e175c0db890d11da06d400885350a5614c419d81f10ffa059407b85e3124e0d741a081df0d8e0b8c133834d000a458a07bc0f7002107c608385d7121a06dc0da80110a6a14ac298833b03e203de37a947f075a107c30986eb01ee2b0c21c8581023e01f435b80252a9e173207bc3ad0c621bac1f3812301ee02a404086b70ae1041e2eb8613036e243447681b5002214d429584650c7e18ac4ac81072aaa28e410f822127b623e40428081005200941b1811f124e257c142854106dd0a164ae85f924e629a2083c0110a56257c48681b7036a041c0f8c5e306ba0d040ef854104ce0d344de916283bf17e44de86f0820f0044295853109fe041c0da81b7037a24f42eb86130c7e18ac4ac85ef0c3a0cec37a86eb121a23b400885310a120c3423283ed0246048407b97a90102039434e8491040e05ac3218541062214841e0870f13f21c0c45188a1113e505c40787b5268a1e5c0f881df08ba31c421f87ad19460a1468f41f19ae607c464543c1896207641ce83c112c210fc37394408c8724f493989a50e6e1ea43af812923a229ac13e41fb8ffa05942f28449262207ecbef4619864a0cea2ebc0110bab14ac52845d390b2126a2e7c6c90ff9170e01a803325551706091812100f658922deca7b144e303c28d8c1a8b6716cc0a389e88b6749940a1918686b748fc1ad92588b3f30b43908bd8812f037404b45918d6a04322c6c441244d161e9779227030243ca16bd1d9214e05e48e641ed85ae5b040f6457f888e126424d86b7111115ce2bf857321811606561841f26f915fe0bd8187216104be09791b083db07b49304573830248222b8c5870b9915be3508d3a8a8708b411982272519148690f817921d106f615381bd1751146656f966c84231eb4136821089df43748cb81832499135e881818323790df645e837c894f1ad42989793088e11ee0d3849a88f33fbc4194471955a14f48d2818321d111be7f795a10371) (q (ReplayFast.packedGroup 6 0xc463fe85e52fbe3174385860d0cf632a4991417d80ae23b41b4835b127a06f40b582710a4e0b7c0be8541095212ac4a493b900f105f65d48bb3062205f21e7c1bd127a23b413c82f10f9e1cdc2548ba917660c46188817904da44b2056c6c70e221c3c5d980ad1bf50b7e16f870d0e1e34f20f6c1b7064e06bc16b800506462944aaf85ff0bea17f42f6849f03d90b5e19481af06ca00141be82b92d8e0ad42fe818d036a06dc4768369078a0a6c16b858d07b605e487189ab21050f169d48edc86930d246ba437d835e211a1b7c17921c50aee15d89a904a90da62f681e103e10d6e1f685068537051c14d434d8f9e1eac13e43458e2236b204bc5f3012d0c7626f850085b70accaa683e70a050ace37684e12a990a9e2b99222853704f40a591d682131b1c084428f8e1a38e2146d5af1dd63eac0c48f46850b55cc7db425b873e07fa121c83309c6221a108d233040f077c94041ff87e655b20f6c8ed1316178c1ae860104660a3c08586c70ffa15043a986f1007e07b41368341047e4e720f6c7ad095230220f1c391072e41520d4caff1bf5061e210850682fb14845d4417b854e30d450f9262823706a443d818702f642d2088c331065220ca084c6c5244a442c0bc9284812b3ecc7c981791e0100463d793dd040d0016002832f0022025408481ff110d042604a8011000a046c1938982812b004400285c12d6a0aca008c0950022001c0be40118022025408484bb00ee07b42c881e3110e001417e834d097e057c06e81112a25078e00280950212004425f84bb0a0207b446c83730866141a084c0052aee04240f1825a82130014084957703c60acc218951283c702540bec54f0213001414d8094813714fc556409583da04240088095034a026c1e78498812b025400881ed000a042419381a70509025604a81a7021102560f68011000a078c2ab8327012a042408d832d137610c4282844709361adca15893d093258644ae88ed073e0df4214838700520b34121817d09de1c14113839704210a1622784c683c70014084811b002202540f681e3034e001c16d825b864e221a0f1c1ed000a042408d8095064e096c4af853b0a7e0a340be4109812a00141428095021200440f680051fde4e1c24c801f079d04260f6800503720c9c23c409583da02544868556812b00440f6800502123ffc0358a050d6a078c253809483c7001c0d382da821300440f180050566146452e81ed0212257a16dc6b50ba50ace19389ac83db06bc0f6429b82be4dda142c327106507b60d181ec84e303dc62e87fc83db07b40f1883303ff0c9c00241ed8346001419381e3121a26b20f1d5770009059e352856e8223550c029410d8b960e12085c36f1d8d042648689368203266c4ba408584fe0e12004c04d073e15d2002c005002206bc0d381ed2b420024042827f05020ca4224883b097212f40294085801207b400281a7035e065400880850c2610a427b84612f2e406c1d584bd274a295c21b8881068902160f68005035e002430984290022069cad0845b010a013408083ab097a0e1c3a48742820310a42248435021102160088613274a12642a786f88013004400281af034e07b4ad081950012021419489ed27264ed49e883c509ce4fc2042cabb0c260cec0f8802527e207840f18455010a5e5c80d934b145e576cb3940858c261bac37a83ff0e3e180410f862d010a01f421c4009802200140d781a703da5684003819502c6002413b83292cd24e14263825b2396257c2278a2f0742040429f829b063a315c6208c6b062a0b6a080c0112fb6108422d83688013004400281af034e07b4ad080070356065419d895f00120134b5a8101021605cc13881110756043424486130dd61bd42739371096e176c1e2862d050904464768927022211c429f8541056605860c1910882232ea429d83ba821713fc0864101800a06540f6833b00225ad400481a72b42184c37581ab08425f6c22d810d0dea042c1d584890201042e210804d02c22b1421781098e920e1a004c01103da001c00281a7035e184c0d58499145e0eac26886f9001213fc2738a831585002600281ab032a07b419d8007035e069c00884992be63ffc3098a2f0df251341d595a107ae1084bed950308b62a940ff800907da2a52004c95511da001c0088499289a257c49e892708ca56fc2e68109001214fc55684d714660acc118818321b50026435893d124e0eec0b38643001216f408580e714d60d6a084c95511da1c3c18e81d90212044429f8a37155904264358927002211941dd81670c860024084956283db00140d381af0022117422f81ed00962aec8019393276a1adc2dc862b27e2078c4ee887f088e1c7c3cd849b09821a6a22fc45d000a0ca413f81a7035e065400895a113da153c224c49902c201343a141ed88ba0b34002966906520a0413f81a7035e0654008846508be27b40f684ef04b6118c2248fa10a022364137444982ca1ff422497df0bca1b0461344638a7e4cb493891d50d8a205a22fd5a10009117600281950c3111163638758878312ec7d0428980ee3e820b3d17f230245f488989bd22bd04364b3898106262aac4de89b2800b00140b384150022067c19481b7036220cc08694ad0d6e26fc24c4167800a0cc4002827f0022059c29583850371059e002816706524d6c01080252062) (ReplayFast.packedGroup 6 0xd4369901f028e272210bc0eb042e01de25d8076842f085c07596f702b2199432e854f13aa132210bc6650cba0b6c36b821706a10d564998ab50436267a1a8c2db0ce60b2453e42db8dbe03ae0759676850b59f47c8424b9f663d1c7c3828512a228f20f9c67305920a14aba40eb85b607cc0758af30bce0294001834b0bee092c1fc83548497263c05280dd11ce0dca0f9c00703e603ac332865d0daa263c12580a50a0e589c2198421007a3ebcb258203040a2da43868b7083e707cc1a88af28787150481a435b81263e8c0668eea86a3001c075890d014a141c1eb82ff064e08343df8fdf08660b3a106c0031f5640d47a88f8f1df2115c3a041f385ae03ac0528003006a158c2b28b5b170223945c1828506a2024c17b95570bf655a457d8b13041a07cc7e043558006158cbcc8b5a81d7199432e86d905fe029433285650cba1b544c785a5049610a421b84310e863ebc01e88ef0712237446a88cf0d5a03ac1b883b30dc10cbe47588db06a6233a0f1c1e30005036606c8fc5045a3f1a14dc29b1f023eca16bcf592b710a16001834b2b09029614280050ce6029417b93510cca197436b8095121d029614282d7014a01dc332865d066a328436b428585ae0a14a5686650cba0cbc31e8f12865f0b5c1428d0705ae0a140ac83ab014a0c8e03b84c8863f000c01a87330fa20bc4b3f4185a0763edc0c28f5a850b0a1414696b502fd0a1618f82852d6a219a18fc007121a0c7c43080a50a02080c16b80a500ee17dc32e8057084a144c28a804719aa285218fc007121a262c052962686231994338847685d33e6c7d582611dd50b6e17b957685af1994a2b80048567144c28a8a14822f115c08b40a58a72029425d818e814b0294332865d0daa1b644c7824b02ae10dcafc9457023d0a6e0a581491f4d03667e28ffc814b029406c82850aaa029406c82850cca197419786d881b303642a980a5051a19743328354814b029406cc4bb052d02960f686710cca0364052849b052f14e40c740d983da14e433286710cba1b5436c824b052e03640ad89d1092e063a14bc65d0cca19cc33881ed27ee0a5c06e83f3053614120bfca5f2b6e3e1c0bf8f468537593c05b42978cca197436a86d9075a092c06e84312b6a4e9c4334209ab8a082477581811f0d07b629c852b031d077e0da8099835e00ec0ef809881571ff41748f748133026405583f32cea02aa04cc0ab03da036c818940f013255320f6c1ed035e001401d89ad0156037418841ed815600ec0d780591359025600c809483bf1bac376850113ee3ee20dfc58b14c502b614b80ad0e221c3456340ad959e1c3c56040ab83be00ec002818d098e06bc4c180ab04fe18ec31e835b28d607741598500815700ec002818d098e06fc0ef81af13060c7419682a704fe0a6416290370dfe19bc14982952bae046c14d81b703da1b1c49e87fd0a820b5c31a863d05b60d6c178859d04aa05ac3e7802301560e1c24e80ac815720f41c7839f0e6e02ac8678ba10b5d077e01d81bf03be260c002818d098e141c2198311885e0cec0ab82f32bf20472056c0ad12bd077e0df803b2da60cea0dfc03b000a063426388332c4e221a01dc32b007506f62f785e72d9618fa0bec07100de504a099cf9f1ec6013c00180352b2a1ccc3c6971f044904b60968fa7027a3d8a096c13b028e3db204ac06d023900ee002803b0ce6179c2f783290c7e562c42f83ad01020254ade84d1083d025601d85e70bde0ca431f80052b1606d4040891d00fa0eb4191812d0a6e10e40d78057084602b404a412d807617bc2f3800506521084b3a8abb082618fcac58081123a0c9c1918003006a15941868299035e015c0f683652d8e02541388527025a0f3c16f403b865600ea096c4ab0e221b1c6058d191b060b647484101878e04ca056c699012f1c34256403b820206bc01d800506461bb42808005057206d42f490211f723e5c0a381791e0e105479d8329018e2a9c06e89e703e100ee04b81af000a040415a817d064600ec002818d063a19dc224862b14a21ae201dc329012e06bc002810105820ad415c817d0646063430a83c3078a02b420a83e9036a00ec06e83f1025a18c405888f9004207c40de85c307b606fc2a08b6725ee4ac498986c5046100ee01d8531062102b60568c5e812f06bc0028323012e1bb42818fb91f2e05e4b3a8f06812f0ca404b41098c6618e204bc1af000a040416082b5057205f419181b5036e141c04b810908122b0c1ea811c821300140c69675078a18dcb638109015b27142a081df2465025e298853300ae00140c6831f09d219dc35c85eb053259cc04b83c5082e0d94b6382df04e2149c2ca80ad07c60f3a18fc4f10cce2b0cafa410982121ff2085c27f15890406085890d0201042e19481012cea06bc0028323036a0c9c18f8615082a0374058802103e20f6c220817712be466c8b282d305bd04060be837d036a06dc0d783270652040400283230a0104061ae85e3046623b4493800505321bb4270853100ae18dc24f81010212042c1cd82f10a821f3c49787530e6d116ea8b89a9277d112630a83e70c010c0e387830282fb17f42fa8c3d065205f21b4d12b226605e483e42d78c7a08dc114822f253107b6299850082fb0b5c2fe80050646063414c81b5036e06bc19381ed056a0b04bab8a5102f9))))) (q (q (q (ReplayFast.packedGroup 6 0x41c2085c0b701b2003cb658af30ffa041605b905f0d8e407a06cc00f0cca19c406c80eb0a965394aa540eb8712003c0be804d0096012405b856520e23fcc82b852f037d036605b85590bde036429c80b7000600d42f385650ad23edc04984291f5e415c022839101d641c431f81a12d26407c7f98217028e1b1445f40eb800602dc7d79057072201147db800f006a5b3cb64900b0856407a06cc0b701d6155c25985390006080c06c95bd009e107c0c78fb720be14bc3ac870b16e1036605b84290aae12cc29c8105031e0362082c0b70a72000c2328fb7030a417c7ad8457287a065a075c0b70aae12cc29c80030a5a14ac0c780d92dee56f40278fb720be407c297844481b302dc001856520ae417c7ad845716bd02de00786650ce202dc03880d901d61544a7781a329c903ae07580b70bce0414a3c800481d703ac00780ad016d03ae2a980d9816e01b4038800f01b2134405b800f01d6036408585e70cba1bec01d810481d702dc06c80eb0217003c0be804d0096012433286710ac61594a7284cf040a299c52d8a6114c6169c83a971e81d7036408580b7002e3844075410b816e003c47d88f50e22239a075c0d9016e01b4035806f00e2003c01d80eb041104161c4800f02fa013402485630aca237447a88eb11de169c7aa40eb89c6014a06cc0b700da01ac00b806f00e2036427d84f7012a02c416d80531315036600780b7009a012433286710a8e53942a7820514ce056c53640b781d6041406c80b70bce19740f9812d02aa109437d810b0a0504b60f981e302ca03ac08280d9016e003c486817f2b221ff4ae3812c82ff038cad99807025a0e7c0bf41f3865203aa0f1c63d01d505fe332867103c503ae075963c82cb041406c80b7001e1994338849f2b820e84ade84a081d703ac10185a5016e179ca3c816481d758f405b8501001e562c04080d9020a17dc33880ea820b04142f3865d03e61bea082c20d02fe02dc00786730672571c16483371e9a145c082420d8bce19740f986fb121a07cc05b828d0406003c47e41f3865205fa0f1c49700ad06ce007969e82ff179c2f7863f001e02dcac5867310be16941018165800a158c0b2870f17022becbdb8b2882cb003c2b18b8d15322c02096c2e90786150478082611fa9041600786732b8e0b1c7a6816481b3068c09680d909660a14007817f016e296408281b32b8e07ca0d9c32d01b104b606c812d0ce600147fb812d0bce197437d80d9048e05fc0ab812d016e24341048ac5136105fe09685e70cba1bec05b80d9025a078c007867302fe0b1cae38f4d15f62c0c3888b0082ff036409680b703c624342598105034205fc28396272b060f5caab820d2b8e1594174884f0366065ca5b41a181c606820f1c6730ac615a4002935f059504b606c833701b2571c05b800f0076041400180350696158c096833314b212cc14d828503c507ce14d800f000600d41a5856303c756443fe8b8d2de2024c2a0906b04623f520d0c3ab13f904b608284b31432036414295c7016e003c01d8003006a0ccc13f8abb1eee06844d3813702a6013ca02812c8343003c00185652b2221045c98b612b06115ca5b417f801e589c0bf8840820b18f406cd63d020a068405b961b001e2964486832b06b6003c2b181bd053612cc0f189151f2215a48d980d90076000c01a94051f1506860d181a083670aac18b8b948343068400781bd0675068605b8105001e00ecb1e8e0f14b2243419284b303c6003c0de80d906b60a6cb1e89151f220a6418f81b304050416b1e800f020a0ebca0980b72899065e0018457072e024c2a09400820b179c2f7863f032e19cc05b85e70cba1becb13800f037a12cc48682c7000a04140d041978bde179c31f80b7001e00ec48681f3032e04120f9c4b3035e06861ad800f05ae562c1228223122a06f4001803503c63e4439881f30ea20684ac1967f1f121504aef8fd4816f14e42a9854f0a8e02dc31e80e3045610d4c0389dd2b8e0a6cac8814d0c7a003c00180350aca013c20f87a72cfa0a14102884f1d1e5ce4a5b422b816e18f42a3854f0aa614e42b1856905ae10a47d7964b03c60a14115827f04023ddc1979667051a0684174432f85ae199400786710ce619749fb817f03423ecc7dd8fbf04971b0c509422b865202de00785e70bde02dc31f84352826020411597cd024508ae00780b70bce17bc31f8435282602042a384310bee19c428280eba9be13ca05bc54f0aa6003c00180350bde19cc2f382d7086a18fc2188429037a10dca0989151f5e088c42f824503c63e4405b835b0e6a1dd42a7855305ae14e400280ea83e719cc1649059049506860018035012617ea0adc70b040503ae0e581f2801f003c075855502b5029618b8c26801f003c1c4804d009203ac05288dd040a15340adc00f014a239c00381a111f5003e075815b02ba0384332865d147e003a0add67701d603840ad83ab06e5056e075815b01c20b3c7ef41a18e1a080a082c6650cd606840ce81048267402c7f9826d1e7104b650c8217025a3e9c0998f9a842f085c11b822b1fc1085e81282291ff503ae07586650cba085c31e86d6842f0cb4075c5e70bde18fc10b966301d5085e10b86650cba18f4a1942db8006158c1974217842e402c07580771f6e17bc2f3863f000615942b389cd20ae0e440228093014a) (ReplayFast.packedGroup 6 0x123410443c38c5a55b21e0d5f300ee4db21d6c74d29710e8606b84fd0822185451d4323864613421c6c2d3027652ea1c4c07709a108262408208870b0eb42214379846e22ea1b6c40d278d09862468481037d062e13086112cf5004e0b480130316192c32a93ed2d1a17842ec97f686c31aac0c593ed2d1a17842ec87df06150cf6295833d03a60cf425d8348867b12ec295833c859b1abc166435b96362e745b88b5304be2e521a8c07710b50d2e1d785df010d0b36311820f0f3907e616681f8869300b42ab433d80923f0a19cc33d0dde317c02b834901220ce4642818d0d6a1b5c36c85cb0b7e01dc11882c286930ce417b8c84867b397419c97cd19090ce614c833884571ad411541ef8dd207ba19cc00516b50cde22388d7201d0cce14c8004865f0cbc29c818f166d0cbe1998dd3065e3732199cdcd000e37443878dd4865f1c346ea432180760ba218fcaeb06222b84386870f15d2001c573431195aa2b4c56b951913190be66d5870f1b5d0516190814485d3068c0f681df2a6e001417b81af06765af4283898285b71d7449842d7831a1ad417b94570dae130437e41f9967a2f4a0d9c4b9097a2772086c545005903461878a4a805b034401684f7021a2dfc5888b27054a001c5bd417daf9a0012086c02d09f60344086800702b610fc2148167080a29d2086cb3316862a442148b550b3204345cb8b730aba18847da97dd105905d60be8b1e82b72c8c58682a516c104362cc852b148210d4214810d1ed5034600297cd0059021658587d3164101fe226846901a100b60d9802d00fe2df427a842906ea2e745a98b4116c602145b885770f660e7c098843713e9021658d86ab0766189421e87d50a3a228c45087ff100e206c4b78403171e0dc49ec8b9480ff10c429c818f08521414002898505ae1bb40c6802d0a8e06a40e38349071a18941d98437086a065c03f816309ce05cc0fc859f0052095400182030676069c18684992c325ea476480850cfe04b40ad8d3306a6169cb4b415b854a54e46d040859a7a36ac145860f12c900b616d8429086a10dc2a38085005a0ba41b989f52c8a226a016c085086e10d416d8431152206f401640858a8e10dc21a842905b610c4002946f02ea141403f870b05f101fe03f815b201e56f4042813107a628c4b3942f98852151c002946f05f21bb40c6843109ce05cc0fc802904aa000c0d384992c325ea418886850d06398a188c31119d226346a843118642182c18f8f5e85f333e470387291ac505d617c867b2dd605d430583110642518418fc8950ffe4f7a188cc030b4235da0fcc985085210d450b8387093256f40fc838485f337e471d8c2b17a236b216dc2db0a72063c54882e98e162d84597872916310b6e14b8435086e0dcc36e85b70b7e16942188429265a0c3416d82e905f22dac59b96b716ad0be63ea88a3113e505c392888b05df3da45c542e9968e2d14585973116410b6e5b98b65163a5cc459942d7a8c60012165c4d724ed00b65a1860b16662c140168aea8007000c31b41098006042215fc0030891004600180108133000c04c41df8006077a054c00301510ade00183e0855f000c632429b80060ada148c003185d0a360018c3c81fb000c07e428980060aba142c00306c1098600196c28497000c336423180060bba115c00310d9087600183ca8143000c05042178006421a106c0030815082600182be840b000c9d54203800655320f9c0032ab103fe00180fe83e3000ca8341e3800618020dfc0030ced06ce21881b2837b1ad417c41b389a614120cbc2f305ea1d0a0c8c40516a1061619e837682ff19ec3428e7082fb2c241528b3e82cf1a7c3558b1882cb20f4b19415b804600a41e8888e828b0c546d541338d0632e2096d37b1dad029e0b480a680ff403c9a4857f07a601fc148410b8d3e1aa45b741058cf21b62075c6611385037e9da81f081b30f0414440b78d162b72007c4bf001d02ae34f8166812f17ac1ec409393da26b2027c39306f1003e22781908007003c001807100da024c268804e8127042c027c0eb0007013c00180930bde179c31f83ab04fe037a027c0b7020a000c049815d001e06ccb6783af0886156404980b7001e09c40cf8132800702dc082809300060d2c027890901c2025c3aa80b720be000c7ad845720e20d2c00785ef0ac615a4139935f0d86569c731409780060d2c05b8909001e18f448a84210ab256c40998270809f02dc82f8093001e000c01a809720e202acad295bd0532013c7be804107be407c19c81bc815702dc06c8f0520be000c7ad845720e2003c36196a6812f02dc82f81050126003c2f380ab1eb65694ade87010406257c04b86650ce20c4424d40ab816e0364782800f0006417c1cb81450c7a562c48a900b0446091406680aa820b02dc0829071021602dc82f8093001e17dc338854d085213ac836964b04950416082810b8aaa024a082c00f012602dc2fb86710a9a10a43dc84eb20da592c0828a1281b3528c049c09300da01c406c800f09a203aa055c0b71fe6010c8058003006a1eb4b44949d0265024e05b8fb7012602ac06c800f093e57cca26846506da000c05b810b20e20e6401a85650ad204dc0ac815f02a63d6c80f8f7d01ce08dc76f82d3043a3fca085c00f2d5902ae05b80d9001e15942b1810b15e602aa085c10b016e)) (q (ReplayFast.packedGroup 6 0x962051cb9101462dfa024cb73164a079c5b8870b0e1a2dbc5b48431065e182c2148b47076618940248b6b0cb601d42df831f161e4f1ca8b83172dea07bc2ae8b6c80932c940f38b710e1a2da42148b470c4a10c419783b30c162d5c37482510091079e5b980071e5e2dba0ecce3b0e2238f2051c00503ce028c1518a91000e2e745a6860503b10a8e05184d3084210c451041d98842253c5aa40aba90e508471340a381560d54345856b03b20dcc5058a071aaa18240fa8287061e094405182a31fae529411a834b021e0aa41bc87b085470c3c14381f5087e169434587910f261ed43e2889505461a7416e86bd28a237e48cf8dfa8697094418781f50c121cd439f834b04d21e3c1bcd3652a390d2e488834b015d028e21f839b0732028a1a5c30f011a0efc1a543738ad607641aa81f50c0e1f0a10ec529043a4342055c1e701560d5434584c286ab0014582434b887e094414383090fba4fb426d4311882a58740dc41e7800a2d920c8c1d1005904362a4810c82db14ac1674121aa36001207dd5bd0462048c090849d01064e3a055c0051685028e344932b08b101262ad83532a6a1cea015c02b2f9a0122015cdc7014600ac6e240a381460cf429c818f1669028e6e383390e1a3722024c005166900ae3858dc8802f00ac35b834b097a12e425d8049301a10c418880a30b761d242cd89f1002e17a43018613152205d41ba847f14ea3f4434d8627049e1a140df86470506029459540a3897a01b2042c70b166500ae0158191069612ec54880ab014610fc20284290109028e593816d162100ae0c884bb00560dd43858a908057111c2918017097212ec21497cd09ee1724bcb85c52d3613ac32c86612b1e54ac1c385ff014608fc25081e701f600aa0c8c4bb17262cbc5cd855d0c3e1a9c1aa8b3f0322148c1b984292f9a13dc41d85c916a22c042e2830d02c60ecc1438b8d0c0e25921b9c4bb17322cbc1a586850976263458c419189762e6c353834b16f610fc214819086ab12ec5cd834b15b210845bd976d16a10d2e5b284bb02b50d26539925f019a433219bc3790f9d0cd60a98098802f005c1e242d7802e0d2a086c01702190b3e00b83488567005c19b427b802e0b5a0cbc017032d06ce00b81b2805b005c016426f802e28220d0c017034106f600b81bc8493005c3dc4243802e09ba10cc0170ae9075e00b888083a7005cc034161802e107206cc017158902ce00b81d2815b005c4874099802e269a04ac0170491021e00b82ce80e3005c77d406f802e1bf2036c0170e8501ae00b859280a7005c4fa404d802e2792025c0170989012600b89dc808f005c9d3402b802e00aa00dc017010d00661b980178032074400b401984f61bbc05683d5002e00640c7800505ee518c03b81a300d5006600b80490032011c19a805301b2006a023c27b0dde02b41ea827b008e0c64aa8404780e20f5400b80190662001417b806b009a012c023804900da01fc0378a6f123602cc04c8c7680e30f5400b8019000a0bdc03580710e4d01be1ea80170662001417b806b04f61bbc02580470a0610840f58c77124501b6025804700921332035c6b529ca025433a82c680a709ec37780ac80370f5400b8005003601bc03880950e4e03ac36e8997059100660d1801780d601b4037801700e2006402940b3809a011c31683cd0835006600c853907aa063c00c801702c609ec1ea804d0aee2b6405989ff148a2664305868503ae274a04cc2b300ad006604c827b0e1600643fe8a7f00ad02ce13d870b0133026400b816113be0f5413d80b3141a182c0b18219158e19ec991893884330f5413d831911b2268c537973114a502660b080b30132090a0b0c06b00da01bc00b807100a502ce1ea84211452026454d801702c602cc5448b7927da225c13d949314a502ce1e380170132108451480b3214229bc1ea827b13be0c645299731134502ce54d83d509c60254529821914de552428884a52cce4a0c0b091c2813314e41ea818f067a2b1c52989a302da277a00cc70d04f5005e1ea827b0dde012402381b903da01b400c801700d6026405983d90a060d521ecc3d5008e01240dc809903da090e03580710a6610e204cc3d50092011c0dc806d00d601bc0388421012a0f6404c96d5048502661ea8047009206e40f6842107b214c4aa483c70dda026400b801b064e095400186dc87b30f5404a8049008e06e40f68099000a09ec37785370a021ad44d6807728ad0d5608e8846843301b4026804900e214c446c821884f70f5402683df0d76001c46388b313b224cc55a8253062a0fa414c899f07b2310c1aa8acf2ffa0f6ca1c827b04f21f6c09e82f1282e1f3c46588bb0e110f7e1f183df159d0fa600283d487c705f41ea43e18e1e20621efc99f13b20a9456043db93b20b6455a427384e610e21ecc933156a083c4cf43d587aa23ec00387d687ab240c54081d11186011c1ea80490372058c21488d5120623243eb831f067a0f3c28e88dc87ab0f64295852d11ba2354481804d07b60f5447743db9186240c12f88b687b3239c386890287ab231c38588f487a71abc465421da9064ffc11f86b70c5e168c25e83fc803b007401180270052095410e43d1804a24921e7c28b0d5623421e5c00516010f160d996730a9e42ca10ec6eb0c2608721a1c57d06860a6a104c0f3026a) (q (ReplayFast.packedGroup 6 0x347d487e10eae00047b78051007a3d3c073811708ae0ccc08a403d8aba00047b787e50fda01f481680350fc200347d4803d1f1a1fa441b804100a2010c03d8157202204fc822805b00ce08bc1148fc91fca076cb10407d88da29c202dc0cb1ffe3bda021c0350fca00347d4803d29be3e3201ec5f100023dbc02085610abe292407784d508da1c64820902d0112023c0468f291dee106406980c0801b00d401e80432066115c7a7815529be00347c6404382ba1fa43c680450fca1fb441b80011ede15742ad80e10756155400d84d10e4e088c35d84650b5a29c4822902d0492110c021404580023dbc2ae839707320e448199045205a057407083850492010ea79803f9fca40441128fc8807b1f843ab80011ede00f47a794e30666290a01ec7e5006a00047b780410ac2157c2bc80e501ea1c647c6808f033e3ca2006c7e500023dbc02085610abe03bc38c808f011a3ca420a8ef6800300f400096071e9d000601e81931f1a053c0009027006a15842af80e903323ca401f808f0e321f940a190332072035400090270abe00d401e81931f1a03a40cc8f29007e158404787190fca050c819800d0fee1574232848b14e240b201ec03d008614fc7d4404380fa3e340228f4f05d6016c23280432059011603e8f8d034a3ca40009027008a40cc1cb8fa900a204ec3f3877302ee27ca03ec001204e011481983971f5201f47a78457027653c4a7f407d8002409c0229033072e01442ae82eb08ca016c81681850fda20740c1405b85d63ea402d80cf20020e7c0b2405b85d6123c24a8fa900a23b6c2b0855b1fde0a640c6829b03e63f241589011045e59840e4404582a6011406a9038808b3ea400090270aba1194243848b208240b41c881850fc61d1c0218f8d0176031c13340438002409c1c8855d030a1f8c7d48051034a218c794403d836a4102000c0db000240cc0a983a5007a14e426480012066121c29f9040807b051c021902d008a00f480080cf000240cc0a98051006205dc0e187710fda1e14af5904100b604d44548149004e3e34265808d1ded016e0a9855f0aba119402d837706f64114032840101023ca47f2823f0f6d010e000903302a6122c47f4001874a01f40008031005e3d3c77b814d01ba006a000c001208a0e6c01e9001046a01f40cd8fa9019e0e9402881fd205a0cfc24990410a7a010c23281310036037406b8ef71e52265441081ca8087014417595bb1e9e3ca40bb8fce8003066c7d4803d20023b6c02180011fca070481681e103fa08cc11690111f92076c2bd85b10511078676d855d006200cc25781e11e9e3f242ca8029068659aa0fec045019e01442af855d0e6e1c8c3bb87ed06ee11941758f4f03ef05dc48041e1806600bc7e489171ded070619f840f07de0702000c2270001010e01e900103363ea406780511db601941c9902d067e124c20783ef208214f40e08fe5008602020e0d6210b2e078420381e2810315842ae81f680fb00f4800819b1f52033c02885610aba01f40408223038241141c28fe500020e4c816833f0926410429e81c90ee21e140fbc21304da02ea0e0c223019e01442b0855b073600047f2823d047240447e4813f10ae1fc43bf877503ee0ccc0e04001819e014400080bb83623ca2021c78b0391000602185610aba09b410987850f121c8c3a38001017500f601e80db83363ea2031c5550e4d00f601e901100c60bac7a7817701b640cc19a8851044609047c68fc92bbe535c0a040db807a06ec2a080db2071074e31e904481b7128c808802d0c7a411436e85ce80c700f480883a500c640cc2a080da80c7038c0a9833500d60a841118241208a3f940318fc8807b091c01e40db88ca06ec06d81cb07364114098806a8397128c028818381da00b481c40db89460e940b280db08ca0144411881d288a1e0441b87ed0eea04fc822818300be072a0c1cf4f01b606ec2af855d03fa0ddc02e80cb205a050477b833f122e3f220b2c46501c601440a681d300d6006c1509011208a088c1208fe51f92018c81986c90736059409f4177830605dc77b8f8d2cce40e206dd5bd1e9e060c0bb8ef71f1a40e406d879883fb40cc7d48051207200b407694450eea258a0a4c5610abe04d407287190ee2070a031c0330aba156c02d8063042a1fd201ec3a501c600f20a3d5bd1e9d050e1cb813a828315842ad829f03ed04fe2ae855b0d9208dc1cd85ac8277157c2ad845706b104e6808961f208903561d594e080c7122c816804500a2016c1ca950080c3033c800823b0131016e2af855d08ca122c816839506ed01460288fa902763dbc0a08f4f028e40440a49033026e3b6c104405180a2064c7b781392d223d3a028c05b00c6157c7c680512022052c0a1813d20663d3c7b7819d05d641040cc846509163ca48168401075901467c680511e9e04e40cd8f6e80ab15742ad85aa80a3018c76d855f0aba0c143f780511ede0bac7f78465031a0ac41bb81f32059014602a805100c6018409b85610abe156c09f80ef20660cbc154877d0f061c643f0808f011a3ca477b80d5293a0f5c1ab9027074e1c540fe801a865f0c1442b806300c215742ad96230b564112182c0610efe55dc154c5610ab60a6415e81f71f91003e250800f070d09665898b2904b21ca419c42a38a62074400b82ce84b30c145c341e781de) (ReplayFast.packedGroup 6 0xd6122857d29b900c6017855502ba0e22017c3ab00c500361f883a501ba0f0c0c54001800200f40c89038800300047b780351e9e039c01e903300620c043ad800d204e157401783fb009e40b4022965d1ded00be2af856100023dbc01a8f4f01ce00bc020871b001a409c1d2876b1dee022c81c8f2907da595a01ec061007e00f4794800d204e0f241f69038807f00f47948047205a00047b780351e9e157c2ae83fb0826410423a837b0fee1d8c43b403d8abe15840008f6f006a3d3c073802f008200f477b808b0e361d6c3a28719008e40b4028803f10ee3f74498846506d622bc1058fe52a2e3f24021822f0112400201fc0011ede00d47a780e7005e010401e803f1ded011e00690272cb240e2022c0011ede00d47a780e7005e01041fd84111e5200fe062808b008900f600690270996008c0069601204d00d60069027074a00d40ac803d1dee0fc406e95e7003500f60069027006a05641d280011ede01442ad8055007a40040d080e300d602641508241007e40448228fe51f921e1c3c6839505a61dfc3b0902d2baa23fc14c8465023e0394095403d80aa003481380351db600f48228395205a57bc118403d806a05640069027074a011c3a5803d0036091412e8fc8808f011c0069027006a056401783a500023dbc02085610abe1e3402e80d71e52022c01e87470e3a039408e403d806a015402f804701c23ea401e902d01ae3ca4006902702b20e9476d96091262100413690411fca152c26c8a1d00b611f40f886cf117101560238035005e003481383a500023dbc02080510abe157403287ed28861e1401f9001019a1ccc41b8055208a017407080d71f523ca401e9609205a10041bb904108ca152c26c4055808e015201fc03502b2003481383a500023dbc2ae81a101c602641508241007d01960238035005e003481380011ede0104028855d0ab6215439180cb019a3ea48008555012a287482286bb0b59011e0069027006a05641118099200208cc11a822d202241147e4857d116900d6006902700023dbc0289033006240e41f6965929b640b40138393006a15e43f687f71f5220743b18a491f1a00b427f80ed09c6019a018c465001a409c0008f6f08d611b4820836d205900be006902700623d3c0198fc9005e3bdc032903301ba0fc42ae84af074a00047b7965d1276321c1b394c9205a011c425904508da40443a786c914c9019606e83a502b224ec00d40458ac2157c9a940358abe15742368376801b011481980011ede15740068f8d01de0194038902c801b0034022903302863d3c01a81551f52156c2af839706b240e41ab83d7005a141c27f94a12a6e138c3fe80678a7a4102032c00d008a40cc0a18f4f006a05547d4855f0ab60e5c1ab83d700023dbc03284fd15863ca41fd840d00cd019600680452066050c7a7803502ae40441cb903900023dbc29c854720821b1c0f34035808a40cc2ad855f001a0e5c81c835707ae050c7a780011ede1574a6f8f8d01de0194038902d005a00d2038d5e129f201f201ac071001a011481981431e9e157c2ad839706ae0f5c81c80651f5200047b794df1f1a03bc01a804100a2158427e839f04b63ca421c8ef713f6023c071871b20021d143988279126101c600680452066050c7a7855f0ab60e5c1ab83d7207201947d480011ede537c7c680ef0aba0fec027902d09fa10347948067a08211aca6540658aa6048cbe78506808b00342af855b0756019c7d4815d0aaa01141ab83d709a240e4a9b8506808b0eac0338fa902ba038400d822300ca3d3c1cc8391008a41148168787049253cc3bf901102823f22033c061075600d40008f6f008201442ad80672022057c0d084d120021aec36980cf208a0e6455e4067a072157c2ad800d00e23bdc03383d706ae0e6482283e7019601947a7817700023dbc0738edb1b2a0a6414f8fc90c6202a2033c0cb00023dbc0328f4f01ce00d40338391205a13f4794834f149901c60328f4f02ee0eac01a80512cce0fcc0ff8f8d07f601c40338391205a13f405e8f2880cf05dc0008f6f008201444e4806701024002038c62d1db6033c800863b055d019e0bb80011ede010414e406582b23b6c11883ab00b601862a7903880b7132435a84d0807b05641d7803d1e521cbc06b901100ba24143c28645208100f60ac806b20020ebc0008f6f007a01c42219011137a3f9201ec5610aba037477b803d1fca09b416d8212807b10b4516400d8fd21f943f3878d28861dcc0068fa9007a0e3c032805f072e0e641c89033208a40b402d900103ee3d3c02e80d701ba3ca477b89312c1209b41fd8a2d1fc901760008f6f0ac215740ac807108864044a0a8fe480b700f41cc81d2807b00347d487e50be200047b7803d206601747a7815900ce030c067806100b640047f28f8d03420e34808406780ba3d3c01a87e1007a40cc0008f6f0082014403380bb200208cc1138235045a40447f290451f921b4c4eb82bd140902ee0008f6f008201443f0803500ce088c01e903300ba3d3c046c1590131017601a87e1007a40cc3f285f100023dbc020805110ee119402e806700864004040808983424042040c22f04523f2442e8fe480bb00347d487e10eae1fa43c080011ede017406780cb20023bdc0bb81a10226404414c903902820fcc6348fc8808708cc11a8138807b)))) (q (q (ReplayFast.packedGroup 6 0xcec05980ad039e1b7413d8c9e801b0bdc14c800b0d76015400996731956003429c80b3052e10c4026842900ea59d427583b906924a1c99283b525f5003617b80130dba0eac02a800d125a1322006c02900160bdc0188013031a1b7402a86d70d6632ac008830d0532001c35d82c9001a196c0109675006e18b431f860300962ccc5ce8b1d1722094c145844a8097141caf18847020630e201bc00d0016004c35d80070532063417b830d00aa1b7436b86b3006200a400882c90cb6272c010d51712b21a741d584210c2a0e2c02580210206011a010c42100ae0eacb39895d2b9e140402d8103026e054c100893f00424e04476806b006e138c1ae834105e225149dd406b91da2574035853f00f101ae17887cf0f9a1cdc3ba806a806f23b449f895d059604bc1dd897b0732251496a400d8052002c17b80310026063436b86b30d3a32acb398055061a0244003800d006e108421983ed0096211c0d784eb07b9012e5998b9d163a2e5c5aa86e904a64f9c306979c806f002c17b86dd139618b4b0297608053002c17b80310026063436e86d70d66015404880070052196cb02800d0c5a136402b89cb07da1c347a9835b06fa0b9a014c62700160bdc0188013031a1b7402a80570dae1acc34e83ab19560044b39830d000e016c08183c102b20b240f4820100520d8c386804b006e34e468c8d0b04a6144c21e809713f221c421085a88097189c02b809f0096141c21080951ea61392025c0210162015cae895e327e2211c025409799d62c6c68c8513149e4d0a04ac2ab19b2360c2c18d6480630bdc00986dd075600c2025c6270092144c4fc889f268a4f9c41a40378e1a3362009c5b70b4a015418680070026012401b804b160e2c6c58b82530c1a15740338431161210a44668b0a809716942db8037009216fc003804b0556025412f825704b1012e9f387db2836505c44c88b105de2e5201bcb33163a00dc5cb401385ee16dc2df85a500aa0c3404880070026025c69d8d3519b6350468d86050d06094c7b486ad3022225404c828313de199cb2696a304622122009c00700aa063c18680130e1a16dc28f86270b4a027c458804b1d224f9c28987de813f189c42693d7268a22849f394f71231004e2db809f0c4e0154003801327ae228448c870d0a26346204fc055031d004e31380550e1a027c00980070b6e3e9429c85a51a7234646908513111627e467d889f08424d1478181632761027e0038cd8813316fc2d28007012e336c6a08d3b1a6a346c3068f690c461a0c44a888d282e209c9b280a72646163c445839d02c6533c67e40978b7e169404b884d1162012c7658ed704a60a2c5d54097a68a1c949f38daf1ed2368a04ac8351665012e2d285b7298d00463308cb680170ca4140827f065a012c00580111381023e33088b881171ba443a4089843a0e0a009c50f00250206287836080fb043418e40758a9e0642038c50d04c5011e06e8b58804b10fc4a1401180de0cb4140827f0096002c0088047012229741e38285004a1b742df8c89021100960ac84d900490046037832d06620a0413f804b001601c45a5807d000a0244003932d075618ec31a826b012e078c3f98011049a01d40fc831f06b61c345ba860d09626044599407d800e061a038c005065a0a0413f804b04b1002e194828104fe01c4196804b00de002c0ac84d9004a52b2005c27f065a0ca40238281009601c403e8091000e002a023c2c30b7e331a005c331012607e40008067008e40f493692ef23e246dc87d800b05a6314a03ec27f066901c61968abe8097012c55f406f865a09fc14082430dba01bcb22964d0d6a09ec04880710a6a03ec3e5407182623e82033cb1d16261c3458d4065800a018e549825880c30764387828e80bf0be43868344809f0b7c69582fb1a59009632d8024808b04b47694033831a1bb407f826e804b0b0c08e802526be010a011c415033e260c0028023009e0b0490a90b7065209741b24023833e260c19381b70066067cb6380450046013c4c180652b7a12641cf841108ca081c0a58aaf000a06c4160805f09325dc403080ef025216243b0878d044a0e840314033808a06c40db803300ce126435b84112046101cae74067833e011401181b700cb24dc02b4033833e06c402f80ef2d8e0114103814b0046280423581290ec613f44128033126e1932022c023033e2abc027815904620eac02d4023833e5b1c0118044806749ec0bc9104804717ac2f68429033e013c4c180050582018411781b100be04f40778041036e280415a818d053214e4557818f01ae1194094875f01820194011802100c60ca451a8033056e58841cf8207292a5734b189316808b14e40cf96c7155e260c0278067000a06dc0d882990582280402f8061008203bc09e80d7031e119409480c10046027c04e806500c628ec1948a35006708bc019875f0be21dc439b843100060114035c80524e50196117813d05a60192033c19f009e06c40db8539155e063c208820d093205642ee811c80cb0bb44d0406386de4942030d24502f2436202fd0a702f2476202ec6b500ee1b6202ac07728c5014637684ed0cce03fa027c847009e0cac05c898903024262027d175216e062454280b8808f18d41484045874a0d7a021c295058900fe1dd8541259e455c8ff92e9137a4be201ec1dd2365) (q (ReplayFast.packedGroup 6 0x32600d8526818f006c48340c58036071a05fc01b0bc902f600d83028177006cbef40b98036054205bc01b201102c600d8b7c815f006c58d40ab80362cc2054c01b1681029e00d8bc4814b006c76c40a380363aca050c01b0649027e00d8506812f006c5c740938036140a044c01b16c50206449834680df0ab4075403f807e14fc29d8ba880d30d34178406782a603f2032c6ef0a720194027828b0e1a05fc05240658e1a094c006800b096201a40328ee1301a180c613897d02650196006870d00d2019c343800509621b8c70c87db0fb24f04a0b87b505a201bc0328b1c80df1c340068005172d019e388870d04a631144b68cbf27ce188c10786af00ce0b6410d87db287208d49e09417027a09d41e982f101920cda034c00d2d89019e145871104a6188c3e394532fde0b3410788b1027a08cc17880ef109a214c3e493450e5a510c2f8876527ce09d40948319019252e447b816e80cb1f04143862304a6083c35782d90436513c45883d3287209d46df823305c203c40648473072a5d9200dd7cd0035001e5a88b550e16001c5a94025804a2e72023d3cd2842551a01ac0f30069010e1258150806b098417540318062140200dc005000e0c7c00d80250d3e5f340098065247a1154994830d0a12261c0d64007806a00940038174806b006c012869f008e0634009803500ca13dc83981ad061a010c00d8025008e00d403284f7035a0a94839830d0c26063400986950a12406c1d8831f10f21f6c59d806e80cb00d4032807520e5019600d8025008e06b40328035031a004c34f830d0dea010c28483b903a2005c2ab4065885200d2023c03500ea5e5a01ac01b12b60092018c01b07c200960be800715210076004818e80370074a8d8005003a00d4949865f000e40643fe80312a360f2c5b08b2f16f6006c5cd80250d4e042c0448b92804b143c143802529360c7a01ac031003a001ca8d83cb061a00d45b08b2f16f62e6c346843f04a2011c12c93390d2a2e342ad8e2f1631011e01a8031000e2dec00e8b2f2a360f2c1868b9b02ce143c021c987063d00d6090801c80630074003951b0796186c91e932909f20f1c186865f0d2a4d540b18005035a2e34128828706121f6c4f78793267e5454034401d82fa001c59797cd000e05f45b08031079600745c68a9d107e4d94320401d800e0f2c187817d00862dec01882510b8a13dc3fe801b079a1a5430b860f0dd619043ed8793003a07a413280352a9e077431681e2806b09dc01a8f26803b4f6cbac83a9003a0d7a018c007167e0ccc018404389a6010c2e284ff00ea1712021c043000e011c59f8b8d173600c42ad8353076e181c128843f0dd22a740fa80b7107e2cb438393f4808f0944021843f000e5f341e58911015637aa021c00702fa2d82018d7cd0795006e0038b2f000e006c5a88b9b0c4a2d8447988f12f9a0f2c1438043167e48f499484f9061a197c34a9355171a058c128855b03ea1824184890b12ca1f6c08783bd13de1e4c018837f267e3f5ca52873f073208d439a4043800e2d445cd85152f9a03441e5401b800e2d445bd8b6117361374ba9400983a20cc40e78009032a07ea004c32b033607440e681cf0036001c35a8043000a011c12c8067015a0194121800908cd019600382fd0b8e028c3868b7d08a22d8a021c6b505ee515c78b824305ae0914021401b81020cac0e88331039a073c1718065125616e4315801b088627c4139408183a2024c4af870f0e1a025c549804f00be02047574097af9a0014023815b16f6114458c4093832a074454880050662073cbe68453012e5f34195833101ee024c0cf81a318ed024ebe6832b03a20cc40cf80931bb1026605686dc812f1ff42f2867b009e5f7c99b81fb19520f94760409583b608e49cb980d0401024e281842100c214542868eb30e223ac2047c10109e501be58a806f02fa34ca037c06f01263492037c08d1a2601bc69a408d811a34cc04780938e1a34d2047c465031e2c52046d7cd000a2c52037c33d0e1634c2036c6cd046101ae17a82f30035016e2808106809b013428994c28087010c2bc4047800a004a01cc0bf04a900b61fa804680430ca4016802104fe0cc40468092805b002c198802d03da077a016c02100160cc40934021804205f43b4800b12be0cc40164021807200840888329065a1bb4002817309ce07941014039ad7a0fdc1f58281281e0084002818d06520cb401c82c72f5219bc0844021800a0cc40108539005b00b40d9818e80430084be68331001600a402d8a55093d016e0108331001600a44868329065a0a9c08d86c70ffa05142a0853b24dd008619895fb005a0084375942e80430cc4afd802d0016257cb6995fb01ea0cc400580290c7618d40508329004207940024029821a077a010c93707fe080a007c0210a620a8c003800f2011008635a82b300aa0082007c4470a6200a4007404d982a142c6064041808224d2025c2fd05fe01b201bc33d052d00c6a5280af04d1004e0188b0300262c1457782a515d900c657a8aed0d0a2634577402980ee1ad423d400f8d6a111c298800b034e126c00781951e160cec0478028801f0014151800700161ad422385310dda0e040d38195001e0cec368894c80531b4411540218d6a05c4a2b8f172bae12fc2ef821900de26da009c0070795003600682f70016) (ReplayFast.packedGroup 6 0x1aec2fa85fd002a002c02a800d05ee022407185e306ba00f41648669052601bc033892700d2030c476809d0072030200cc017015a022200bc00103a217d42fe8015000201d40104015802e01d400a4017802e001400a801b0172199ca2b8000802f00540d1802900fa0244002818d00ca0ad40df86b3011a015c17b81b72b7a0b0400686bb002e195c005817b121a23b400c802b060e22442a091e505a64ae200cc0050532150c034827d0f4a510c1b489312b9642c200bc21f07a2088200ac0150032074400ac01703da0b3c00b81ed0a72063c00a84bd023a56f400f8310802f005400b82eb003a008c0dc80250a6e1084b3a8014804b005402c86ed26aa199c125807a8047105400a401d83be25aa00bc001000a1ad40488025040900560118005003a260c15c8015084200d401396a126aa005c01d4035800a063402e8000804f14dc68240238862005200ec01508620066004802f0002006404c40158016008c00a88ed06ca00144c182b92d8e0b0414c801d000200d404695bd0422318c0208026806b052c14c80010d8e00ce0068068804f1aec1b2823315621364036823102d61accb3889c5139e2a3c4bd401d800a00544c182b51562008c0c6803703da0a5c0dc8125006a010a00ac1d10012000400e802f02aa00cc1958015085a109c029401583d600548868181247100760aa808b05d2047400282b9033a063401380f9008e14d435a807706a223842db801c808f001415c8045805e0262019c005031a0144198808b2c8202b4b394021851a211a00eca2b070e0e8c36d40018026007401082f505e603640278327019a00cc216804500be018403983b30c520c543078000808b013c3fe80bf017629dc18c80b480670334009802105ea0bcc06c81df009e0634035808707560e94bd480330ffa02fc05d8aa90cfa0c646258a108067027c49b4021801e021200ec32b001200bc00e80c9039e066c0278013034600cc010806b073e027c0704021803a01cc00480c900be013c0ca80cd0042011404080ce808b05a428583b7008d00ce00981a3003a0024064805f039e07340cd8615084210bc0eb8061071601ac35c807f063206540658045006601c412f80a2801f0c3401d800e80e7034403987f8801f03341278083014a003a041c04f0ffa02fc05d867b0c1a3bfa007c0cd049e013c010805f27ce506c453800f0106033a007c05f001e0b940504083817a031405b808301c902960b1804f019a257c05e802100be02941e7853f0a2a4ff4050c0610842034204bcce524a901e618d90c100f21d9a040c0c70cce00cc0094069846601a2031c09f108d005e125964c80270014003c081000e004c00b80628027001c35a8012811b002402a40718c4201c202ac05500c9022e0f68320803b007404040898016557a016c02d2ce90216005833a80cb002c4db4021819a019402f400b80160cc401081b302d90086010800680170084005806281071aa4289949a80e30dc403840818012001a03dc2172c9901ce3858e5a8097015402b4001800207ba024c011059100ae5e3870d014d006617b8004801f01cc18540078092001c5488007010a02045b24007800e0964386800f01b9001e00380b3001610d421b801906760284006831e800f10a40428431000e189406b870b0c1a2cfc18b802b0fb64dac58c402b8766021412886e90f265b5cb8c855b00022e4c5c680a1031a2bc2012c08300f613040de40138056012c007c025015e1aac12c8085063e0034009800f0092144c0698986801f00340098025015e003c05884510111012e0158259010a019418f402b810a0cf421880490166002c025833b061a022c054802b2e622c22045c0b30016012c19d830d0156025c305808d0d063d7c449888d01164cc43ea898d08522c2a046c08d001602cc0258b5d06760c34b9840ab8d22196c2df8fdb074e1b5c21b8018812f002c19e86e9004a02bc354828b0156025c214980d01b60c7a055c0e70096041405540e789462b2404440ab8ab610c4054804b0dba1694b328088810b2ccc04280e9164202ac58380ed00921acc155825f063d02ae05580e704b202140778b1f0c16012c0428b07001603b402480eb01d22c840d680ab0dae0cec2df85b716460c344c982ab05aa3d7a077c0e708620962076c0e704b20cf404240eb810a039c059825881d3039c2148258802f005c0b64085965e021405540e796661c3405540e596de03240c74081804a1a14040808b963a0a2c5b2843d004a1a143da80e501165d142ad8b97172216d42c2869103d21b5c16e89471e2e004a072c0250d662e5c58e828b2e89038e005960481c303848fe843b24010386070932108ea4c62070c43b2639006eafd801a8087010c070819b03a90386021895f0a72066c49b81df01b9010e021800923b1010e02191fd037615040ea895e808747f423286bb0d6a00248ec8c1f0a82010c8fc839301c1010e35d800923fa47642a08c1f0d6a119402180e1896a51143ba9457000a0712021d1fd071e0e6c1cb920323ea202419f836306be1b642da81612c91006e00d804280c7006c03140458036011202dc01b00b5037600d8a9280bf006c02f40618036018206dc01b06b5035e00d837481a7006c0fc40d1803606a2067c01b144901f600d807c819b006c138404f8036013a065c01b0b3d))) (q (ReplayFast.packedGroup 4 0xc4c00e849f0d7600ca00ec0090036003c00c80770001006e00281ab0036004c0048021001e007417b805a803b001400d93f10012008400f800f0016069c49b80930c2a037c01f401b80260024010801f001e0014376801d200624dc273801a804306bc002401d800a007c0d5801c803f002400780190026012c000401d801200640058005064e069c01f401b8006543c00040198012004c03280168013004c0e88009005e000417b8098802f003c000401580d20c4a007c075000a003c0f695fb059d003e29c800500260a6400584312a26065c4d98313146a16cc0d581a712ce26044de8aab08b6025449089c51a020462002c005001e023417b8045001e024400282f7001a02340058299006e006435d8017002a211c2f1835d0036108415f84330c6232ac36e801d011e03540db813711da01a200ec00f003610840028037011a015c0068019002a013429b8a9e8037003c01b801500c60066002800f006e005417b808d01220064146863100910066048828d0c6200b408186dc801f003c1958018801f006c00c96750862003a00dc015108e01d40004019803600640028015001200bc5a780008037006400280650001006600a8297001226b44868832802f00542fe85f50032005c1468832802f00142fa85fd051a063414c8019002e) (q (ReplayFast.packedGroup 2 0x14b5a8009003205cc376801b0026008400f800b0532139cafd80170d760bdc00681a703560aec0018f1700221acc16489592a2e23b4493802b003a01a404d8890803b025c097853f00f1005e004801680330024007803100360eac00c80052d6a0024007800b00260a64afd83c1064628d44d9806b026e) (ReplayFast.packedGroup 1 0x3800900260014007801b2d6a000c000800b0532001435d82f7001a069c0d588ed2bf626cc49380148007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37736 : (runProg 6 (evenMask 217) (s37736,get4 s37736 0) p37736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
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
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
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
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5980 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h22 h46 h64 h78 h79 h86 h95 h96 h104 h106 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37736 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,Z6453,(R u1 Z4 1)⟩,⟨(R Z913 u86 86),Z4505,(R Z7287 u46 46),(R Z913 u86 86)⟩,⟨Z1995,(R (R Z5275 u87 87) u106 106),Z1995,Z1995⟩,⟨(R u117 Z2752 117),(R Z5710 u106 106),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3860,Z6726,(R u68 Z171 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z4641,(R Z7479 u46 46),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2219,(R Z5373 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2950 57),Z5797,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4047 u78 78) u127 127),(R Z6859 u46 46),(R u65 Z430 65)⟩,⟨(R Z1444 u91 91),(R Z4796 u78 78),(R Z7744 u46 46),(R Z1444 u91 91)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z5465 u91 91) u106 106),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3209,Z6010,Z3209,Z3209⟩⟩,⟨⟨Z660,(R Z4337 u91 91),Z7071,Z660⟩,⟨Z1805,(R Z4883 u78 78),Z1805,Z1805⟩,⟨Z2608,(R Z5556 u93 93),Z2608,Z2608⟩,⟨Z3495,Z6222,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R Z6520 u46 46),(R u65 Z29 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4545,(R Z7339 u46 46),(R (R Z969 u87 87) u91 91)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R (R Z5302 u87 87) u127 127),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u53 Z2818 53),Z5730,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3883,Z6749,(R u65 Z218 65)⟩,⟨Z1305,Z4681,Z7519,Z1305⟩,⟨Z2241,Z5392,Z2241,Z2241⟩,⟨(R u57 Z3001 57),(R Z5822 u127 127),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4224 u87 87),Z6904,(R (R Z491 u78 78) u106 106)⟩,⟨(R u22 Z1520 22),(R (R Z4815 u78 78) u93 93),(R Z7843 u46 46),(R u22 Z1520 22)⟩,⟨(R Z2424 u15 15),(R Z5486 u91 91),(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3325,Z6054,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4366 u91 91) u127 127),Z7107,(R u79 Z740 79)⟩,⟨(R u68 Z1853 68),(R (R Z5194 u87 87) u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2663,(R Z5575 u93 93),Z2663,Z2663⟩,⟨Z3542,Z6300,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,Z6557,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4577 u106 106),Z7400,(R u68 Z1008 68)⟩,⟨(R u57 Z2091 57),(R Z5324 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2914 57),(R Z5754 u106 106),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z3990 u78 78) u91 91),Z6782,(R Z330 u87 87)⟩,⟨Z1331,Z4724,Z7585,Z1331⟩,⟨Z2278,Z5415,Z2278,Z2278⟩,⟨(R u64 Z3065 64),Z5850,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4258 u93 93),Z6952,(R u4 Z557 4)⟩,⟨(R u65 Z1692 65),(R Z4847 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2473 64),(R (R Z5508 u91 91) u127 127),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3376,Z6094,Z3376,Z3376⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4393 u93 93),(R Z7163 u46 46),(R (R Z779 u15 15) u32 32)⟩,⟨Z1893,(R (R Z5216 u87 87) u91 91),Z1893,Z1893⟩,⟨(R u120 Z2704 120),(R Z5665 u106 106),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3575,Z6350,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3801,(R Z6676 u46 46),(R u4 Z155 4)⟩,⟨(R u22 Z1093 22),Z4600,Z7434,(R u22 Z1093 22)⟩,⟨(R Z2161 u46 46),Z5354,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2934 121),(R Z5774 u106 106),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4018 u78 78),Z6813,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1397,(R (R Z4777 u78 78) u87 87),Z7662,Z1397⟩,⟨Z2323,(R Z5445 u91 91),Z2323,Z2323⟩,⟨Z3105,Z5956,Z3105,Z3105⟩⟩,⟨⟨Z595,Z4292,Z7042,Z595⟩,⟨Z1761,(R (R Z4865 u78 78) u106 106),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5537 u93 93),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3428,Z6162,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z849 65),Z4470,Z7220,(R u65 Z849 65)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5255 u87 87),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u53 Z2735 53),Z5688,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3613,Z6406,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3686,Z6468,(R u1 Z14 1)⟩,⟨Z917,(R Z4510 u127 127),Z7296,Z917⟩,⟨(R u104 Z2005 104),(R Z5282 u87 87),(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u53 (R u22 Z2760 22) 53),(R Z5715 u106 106),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩⟩,⟨⟨Z175,Z3866,Z6733,Z175⟩,⟨(R u57 Z1244 57),(R Z4648 u127 127),(R Z7484 u46 46),(R u57 Z1244 57)⟩,⟨Z2223,(R Z5377 u106 106),Z2223,Z2223⟩,⟨(R u57 Z2954 57),Z5804,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z446,(R (R Z4193 u87 87) u91 91),Z6875,Z446⟩,⟨Z1472,(R (R Z4801 u78 78) u91 91),Z7760,Z1472⟩,⟨Z2401,(R (R Z5470 u91 91) u106 106),Z2401,Z2401⟩,⟨(R Z3237 u31 31),Z6018,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z669,(R Z4344 u91 91),Z7079,Z669⟩,⟨Z1815,(R (R Z4888 u78 78) u127 127),Z1815,Z1815⟩,⟨Z2613,(R Z5560 u93 93),Z2613,Z2613⟩,⟨Z3501,Z6238,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,Z6538,(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R Z4552 u127 127),Z7350,(R u4 Z978 4)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5310 u87 87),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u53 Z2822 53),Z5736,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u22 Z236 22),Z3887,Z6761,(R u22 Z236 22)⟩,⟨Z1313,Z4688,Z7541,Z1313⟩,⟨Z2247,Z5397,Z2247,Z2247⟩,⟨(R u57 Z3011 57),(R Z5827 u127 127),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4233 u87 87),Z6917,(R Z515 u15 15)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z4819 u78 78) u93 93),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2432,(R Z5491 u91 91),Z2432,Z2432⟩,⟨Z3335,Z6061,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z744 79),(R Z4376 u93 93),Z7115,(R u79 Z744 79)⟩,⟨(R u68 Z1860 68),(R Z5200 u87 87),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2680,(R (R Z5580 u93 93) u127 127),Z2680,Z2680⟩,⟨Z3547,Z6309,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3783,Z6602,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4582 u106 106),Z7411,(R u68 Z1015 68)⟩,⟨(R u121 Z2123 121),(R Z5329 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),(R (R Z5760 u106 106) u127 127),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3996 u78 78) u93 93),Z6788,(R u4 Z340 4)⟩,⟨Z1338,(R Z4729 u127 127),Z7609,Z1338⟩,⟨(R Z2290 u106 106),(R (R Z5420 u91 91) u93 93),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3072,Z5855,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z564 4),Z4268,(R Z6997 u46 46),(R u4 Z564 4)⟩,⟨Z1706,(R Z4851 u78 78),Z1706,Z1706⟩,⟨Z2484,(R Z5524 u93 93),Z2484,Z2484⟩,⟨Z3386,Z6114,Z3386,Z3386⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4400 u93 93),Z7170,(R (R Z783 u15 15) u32 32)⟩,⟨(R u117 Z1907 117),(R (R Z5224 u87 87) u93 93),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2709 120),(R (R Z5671 u106 106) u127 127),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3581,Z6361,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3808,Z6681,(R u68 Z159 68)⟩,⟨(R u22 Z1101 22),Z4613,Z7445,(R u22 Z1101 22)⟩,⟨Z2194,Z5358,Z2194,Z2194⟩,⟨(R u121 Z2938 121),(R Z5780 u106 106),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4026 u78 78),Z6824,(R u1 Z392 1)⟩,⟨Z1409,(R (R Z4782 u78 78) u87 87),Z7679,Z1409⟩,⟨Z2332,(R Z5451 u91 91),Z2332,Z2332⟩,⟨(R u57 (R u53 Z3123 53) 57),Z5966,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z609,Z4306,Z7053,Z609⟩,⟨Z1765,(R Z4869 u78 78),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5542 u93 93) u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3451,Z6184,Z3451,Z3451⟩⟩,⟨⟨Z864,Z4481,Z7243,Z864⟩,⟨(R u104 Z1954 104),(R Z5259 u87 87),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2739 117),Z5693,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3639,Z6412,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,Z6493,(R u65 Z21 65)⟩,⟨Z938,(R Z4514 u106 106),Z7304,Z938⟩,⟨(R u104 Z2010 104),(R Z5289 u87 87),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z5719,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u1 Z188 1),Z3875,Z6737,(R u1 Z188 1)⟩,⟨(R u57 Z1254 57),Z4653,Z7493,(R u57 Z1254 57)⟩,⟨Z2232,Z5382,Z2232,Z2232⟩,⟨(R u121 Z2974 121),Z5809,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z459,(R (R Z4198 u87 87) u93 93),Z6881,Z459⟩,⟨Z1506,(R (R Z4805 u78 78) u91 91),Z7800,Z1506⟩,⟨Z2406,(R Z5474 u91 91),Z2406,Z2406⟩,⟨(R u64 Z3276 64),Z6032,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4349 u91 91),Z7090,(R Z678 u46 46)⟩,⟨(R u4 Z1822 4),(R (R Z4893 u78 78) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,(R (R Z5565 u93 93) u127 127),Z2639,Z2639⟩,⟨Z3530,Z6262,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3741,Z6544,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z4559 u106 106),Z7380,(R u4 Z986 4)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5315 u91 91),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z5741,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z3915 u91 91),Z6768,(R (R Z275 u78 78) u86 86)⟩,⟨Z1317,Z4701,(R Z7557 u46 46),Z1317⟩,⟨Z2258,(R Z5402 u127 127),Z2258,Z2258⟩,⟨(R u57 Z3015 57),(R Z5836 u127 127),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4246 u87 87),Z6934,(R u79 Z526 79)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z4824 u78 78) u93 93),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u79 Z2440 79),(R Z5496 u91 91),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3351,Z6072,Z3351,Z3351⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R (R Z4381 u93 93) u106 106),Z7125,(R u95 (R u79 Z748 79) 95)⟩,⟨Z1871,(R (R Z5207 u87 87) u127 127),Z1871,Z1871⟩,⟨(R Z2692 u56 56),(R Z5653 u106 106),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3563,Z6322,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3789,Z6618,(R u4 Z145 4)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R (R Z4587 u106 106) u127 127),(R Z7419 u46 46),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z2138,(R Z5333 u93 93),Z2138,Z2138⟩,⟨(R u57 Z2926 57),(R Z5765 u106 106),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z358 u40 40),(R Z4005 u78 78),Z6793,(R Z358 u40 40)⟩,⟨Z1344,(R (R Z4768 u78 78) u87 87),(R Z7627 u46 46),Z1344⟩,⟨(R Z2294 u106 106),(R (R Z5424 u91 91) u93 93),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3094,(R Z5862 u127 127),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z580 68),(R Z4275 u106 106),Z7017,(R u68 Z580 68)⟩,⟨Z1726,(R Z4856 u78 78),Z1726,Z1726⟩,⟨Z2493,(R Z5529 u93 93),Z2493,Z2493⟩,⟨Z3413,Z6130,Z3413,Z3413⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4410 u93 93),Z7190,(R u96 (R u79 Z794 79) 96)⟩,⟨(R u117 Z1914 117),(R (R Z5228 u87 87) u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2723 53),Z5677,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3586,Z6372,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3833,(R Z6694 u46 46),(R u68 Z163 68)⟩,⟨(R Z1151 u31 31),Z4621,Z7451,(R Z1151 u31 31)⟩,⟨Z2202,(R Z5363 u106 106),Z2202,Z2202⟩,⟨(R u121 Z2942 121),(R (R Z5787 u106 106) u127 127),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4037 u78 78),Z6834,(R u1 Z402 1)⟩,⟨(R Z1420 u32 32),(R Z4787 u78 78),(R Z7708 u46 46),(R Z1420 u32 32)⟩,⟨Z2346,(R Z5455 u91 91),Z2346,Z2346⟩,⟨(R Z3183 u46 46),Z5980,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4311 u127 127),Z7058,(R u79 Z638 79)⟩,⟨Z1782,(R Z4874 u78 78),Z1782,Z1782⟩,⟨Z2581,(R (R Z5546 u93 93) u106 106),Z2581,Z2581⟩,⟨Z3469,Z6194,Z3469,Z3469⟩⟩,⟨⟨(R u22 Z877 22),Z4488,(R Z7253 u46 46),(R u22 Z877 22)⟩,⟨(R u104 Z1963 104),(R Z5266 u87 87),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2743 117),Z5699,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3645,Z6430,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,Z6508,(R u65 Z25 65)⟩,⟨(R (R Z964 u87 87) u91 91),Z4528,Z7327,(R (R Z964 u87 87) u91 91)⟩,⟨Z2021,(R Z5296 u87 87),Z2021,Z2021⟩,⟨(R u117 Z2785 117),Z5725,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3879,(R Z6744 u46 46),(R u65 Z208 65)⟩,⟨Z1288,(R Z4670 u127 127),Z7499,Z1288⟩,⟨Z2237,Z5388,Z2237,Z2237⟩,⟨(R u121 Z2981 121),(R Z5816 u127 127),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z466,(R Z4217 u87 87),Z6896,Z466⟩,⟨Z1510,(R (R Z4810 u78 78) u91 91),(R Z7823 u46 46),Z1510⟩,⟨Z2413,(R Z5479 u91 91),Z2413,Z2413⟩,⟨Z3317,Z6044,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z736 79),(R Z4360 u91 91),Z7099,(R u79 Z736 79)⟩,⟨(R u4 Z1834 4),(R Z4901 u78 78),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,(R Z5570 u93 93),Z2658,Z2658⟩,⟨Z3536,Z6284,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3758,(R Z6553 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z4566 u106 106),(R Z7392 u46 46),(R u68 Z999 68)⟩,⟨(R u104 Z2078 104),(R Z5319 u91 91),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u120 Z2898 120),Z5750,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z291,(R Z3985 u78 78),Z6776,Z291⟩,⟨Z1326,(R Z4706 u127 127),Z7573,Z1326⟩,⟨Z2273,(R Z5407 u127 127),Z2273,Z2273⟩,⟨(R (R Z3050 u91 91) u127 127),Z5841,(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4252 u87 87) u127 127),Z6943,(R u4 Z548 4)⟩,⟨(R u96 Z1649 96),(R Z4842 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2454,(R Z5501 u91 91),Z2454,Z2454⟩,⟨Z3357,(R Z6086 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),(R Z4388 u93 93),Z7134,(R u79 Z753 79)⟩,⟨(R u53 Z1881 53),(R (R (R Z5212 u87 87) u91 91) u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 Z2698 120),Z5661,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3569,(R Z6336 u46 46),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3795,Z6642,(R u4 Z151 4)⟩,⟨(R u22 Z1082 22),Z4593,Z7426,(R u22 Z1082 22)⟩,⟨(R Z2157 u46 46),(R Z5338 u93 93),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2930 121),(R Z5769 u106 106),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4010 u78 78) u106 106),(R Z6802 u46 46),(R u68 Z371 68)⟩,⟨(R Z1364 u31 31),(R (R Z4773 u78 78) u87 87),Z7641,(R Z1364 u31 31)⟩,⟨(R Z2319 u46 46),(R (R Z5429 u91 91) u93 93),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3101 u128 128),(R Z5872 u127 127),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4284,(R Z7031 u46 46),(R u68 Z587 68)⟩,⟨Z1736,(R (R Z4860 u78 78) u106 106),Z1736,Z1736⟩,⟨Z2507,(R Z5533 u93 93),Z2507,Z2507⟩,⟨Z3422,Z6150,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),(R Z4416 u93 93),(R Z7198 u46 46),(R u1 Z814 1)⟩,⟨Z1931,(R (R Z5233 u87 87) u93 93),Z1931,Z1931⟩,⟨(R u53 Z2728 53),Z5684,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3593,(R Z6386 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3840,Z6717,(R u68 Z167 68)⟩,⟨(R u22 Z1183 22),Z4628,Z7466,(R u22 Z1183 22)⟩,⟨Z2212,Z5367,Z2212,Z2212⟩,⟨Z2946,Z5793,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z422 65),(R Z4042 u78 78),Z6843,(R u65 Z422 65)⟩,⟨Z1435,(R Z4791 u78 78),Z7724,Z1435⟩,⟨Z2382,(R Z5461 u91 91),Z2382,Z2382⟩,⟨(R Z3205 u128 128),Z5990,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z654,(R Z4322 u91 91),Z7066,Z654⟩,⟨Z1790,(R Z4878 u78 78),Z1790,Z1790⟩,⟨Z2598,(R Z5551 u93 93),Z2598,Z2598⟩,⟨Z3473,Z6208,Z3473,Z3473⟩⟩,⟨⟨Z892,Z4494,(R Z7274 u46 46),Z892⟩,⟨Z1975,(R (R Z5270 u87 87) u106 106),Z1975,Z1975⟩,⟨(R u117 Z2748 117),(R Z5706 u127 127),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3665,Z6440,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3680,Z6456,(R u1 Z9 1)⟩,⟨Z914,Z4506,(R Z7288 u46 46),Z914⟩,⟨(R Z1998 u40 40),(R (R (R Z5276 u87 87) u106 106) u127 127),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2753,(R Z5711 u106 106),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z172 68),Z3861,(R Z6727 u46 46),(R u68 Z172 68)⟩,⟨Z1235,Z4642,Z7480,Z1235⟩,⟨Z2220,(R Z5374 u106 106),Z2220,Z2220⟩,⟨(R u57 Z2951 57),Z5800,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4048 u78 78) u127 127),Z6860,(R u65 Z431 65)⟩,⟨(R Z1469 u31 31),(R Z4797 u78 78),Z7749,(R Z1469 u31 31)⟩,⟨(R Z2398 u78 78),(R (R Z5466 u91 91) u106 106),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u64 Z3216 64),(R Z6013 u46 46),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z663,(R Z4340 u91 91),Z7072,Z663⟩,⟨Z1808,(R Z4884 u78 78),Z1808,Z1808⟩,⟨Z2609,(R Z5557 u93 93),Z2609,Z2609⟩,⟨Z3496,Z6224,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3730,Z6524,(R u65 Z30 65)⟩,⟨Z970,Z4546,Z7343,Z970⟩,⟨(R u104 Z2060 104),(R Z5304 u87 87),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u53 Z2819 53),(R Z5731 u127 127),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3884,Z6750,(R u65 Z219 65)⟩,⟨Z1310,Z4683,Z7523,Z1310⟩,⟨Z2242,Z5394,Z2242,Z2242⟩,⟨(R u57 Z3002 57),Z5823,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4228 u87 87),Z6910,(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1539 96),(R (R (R Z4816 u78 78) u93 93) u106 106),Z7846,(R u96 Z1539 96)⟩,⟨Z2428,(R (R Z5487 u91 91) u127 127),Z2428,Z2428⟩,⟨Z3327,Z6056,Z3327,Z3327⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R (R Z4368 u91 91) u127 127),Z7108,(R u95 (R u79 Z741 79) 95)⟩,⟨(R u68 Z1854 68),(R Z5197 u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2665,(R (R Z5576 u93 93) u127 127),Z2665,Z2665⟩,⟨Z3543,Z6302,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,Z6560,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4578 u106 106),Z7401,(R u68 Z1010 68)⟩,⟨(R u57 Z2093 57),(R Z5325 u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2916 57),(R Z5755 u106 106),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z334,(R (R Z3992 u78 78) u91 91),Z6783,Z334⟩,⟨Z1335,(R Z4725 u127 127),Z7586,Z1335⟩,⟨Z2285,(R Z5416 u127 127),Z2285,Z2285⟩,⟨(R u64 Z3069 64),(R Z5851 u127 127),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4260 u93 93),Z6977,(R u4 Z560 4)⟩,⟨(R u65 Z1694 65),(R (R Z4848 u78 78) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2476 u40 40) u46 46),(R Z5521 u93 93),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3382,Z6102,Z3382,Z3382⟩⟩,⟨⟨(R Z780 u15 15),(R Z4394 u93 93),Z7164,(R Z780 u15 15)⟩,⟨(R u117 Z1900 117),(R (R Z5219 u87 87) u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2705 120),(R Z5666 u106 106),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3577,Z6351,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,Z6677,(R u4 Z156 4)⟩,⟨(R u22 Z1095 22),Z4604,Z7439,(R u22 Z1095 22)⟩,⟨(R Z2162 u46 46),Z5355,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2935 121),(R Z5776 u106 106),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4021 u78 78),(R Z6814 u46 46),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1398,(R (R Z4778 u78 78) u87 87),Z7665,Z1398⟩,⟨Z2325,(R Z5446 u91 91),Z2325,Z2325⟩,⟨(R u57 (R u53 Z3110 53) 57),Z5957,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z599,Z4294,Z7048,Z599⟩,⟨(R Z1762 u106 106),(R (R Z4866 u78 78) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5539 u93 93),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3430,Z6174,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z851 65),(R Z4473 u106 106),Z7224,(R u65 Z851 65)⟩,⟨(R Z1949 u46 46),(R Z5256 u87 87),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2736 53),Z5690,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3620,Z6408,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R Z6478 u46 46),(R u1 Z15 1)⟩,⟨Z922,(R Z4511 u127 127),Z7297,Z922⟩,⟨(R u104 Z2007 104),(R Z5283 u87 87),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2761 53),(R (R Z5716 u106 106) u127 127),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3868,Z6734,(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),Z4649,Z7486,(R u57 Z1248 57)⟩,⟨Z2224,(R Z5379 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2955 57),Z5805,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z447,(R (R Z4194 u87 87) u91 91),Z6876,Z447⟩,⟨(R Z1473 u31 31),(R (R Z4802 u78 78) u91 91),(R Z7763 u46 46),(R Z1473 u31 31)⟩,⟨Z2402,(R (R Z5471 u91 91) u106 106),Z2402,Z2402⟩,⟨(R u64 Z3265 64),Z6020,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4345 u91 91),Z7080,(R Z675 u46 46)⟩,⟨Z1816,(R Z4889 u78 78),Z1816,Z1816⟩,⟨Z2623,(R Z5561 u93 93),Z2623,Z2623⟩,⟨Z3503,Z6246,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,Z6540,(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R Z4553 u106 106),Z7357,(R u4 Z980 4)⟩,⟨(R u104 Z2065 104),(R (R Z5311 u87 87) u127 127),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z5737 u127 127),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u22 Z242 22),Z3889,Z6764,(R u22 Z242 22)⟩,⟨Z1314,(R Z4690 u127 127),(R Z7542 u46 46),Z1314⟩,⟨Z2248,Z5398,Z2248,Z2248⟩,⟨(R u57 Z3012 57),Z5830,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z517,(R Z4241 u87 87),Z6921,Z517⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z4820 u78 78) u93 93),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u79 Z2434 79),(R Z5492 u91 91),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3337,Z6062,Z3337,Z3337⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R Z4377 u93 93),Z7118,(R u95 (R u79 Z745 79) 95)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5201 u87 87),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R Z2689 u56 56),(R Z5584 u93 93),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3548,Z6310,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,Z6610,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4584 u106 106),Z7412,(R u68 Z1016 68)⟩,⟨(R u121 Z2125 121),(R (R Z5330 u93 93) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),(R Z5761 u106 106),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4001 u78 78),(R Z6789 u46 46),(R u4 Z345 4)⟩,⟨Z1339,(R Z4730 u127 127),Z7615,Z1339⟩,⟨(R Z2291 u106 106),(R (R (R Z5421 u91 91) u93 93) u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3076,(R Z5856 u127 127),Z3076,Z3076⟩⟩,⟨⟨(R u4 Z566 4),Z4270,Z6998,(R u4 Z566 4)⟩,⟨Z1712,(R Z4852 u78 78),Z1712,Z1712⟩,⟨(R u104 Z2485 104),(R Z5525 u93 93),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3388,Z6118,Z3388,Z3388⟩⟩,⟨⟨(R Z784 u32 32),(R Z4402 u93 93),Z7173,(R Z784 u32 32)⟩,⟨(R u117 Z1909 117),(R (R (R Z5225 u87 87) u93 93) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2710 120),Z5672,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3582,Z6362,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3809,Z6682,(R u68 Z160 68)⟩,⟨Z1132,Z4614,Z7448,Z1132⟩,⟨Z2196,Z5360,Z2196,Z2196⟩,⟨(R u121 Z2939 121),(R Z5781 u106 106),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4028 u78 78),(R Z6825 u46 46),(R u1 Z395 1)⟩,⟨Z1410,(R (R (R Z4783 u78 78) u87 87) u127 127),(R Z7682 u46 46),Z1410⟩,⟨Z2342,(R Z5452 u91 91),Z2342,Z2342⟩,⟨(R u121 (R u117 Z3136 117) 121),Z5970,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z618,Z4308,Z7055,Z618⟩,⟨Z1770,(R Z4870 u78 78),Z1770,Z1770⟩,⟨Z2560,(R (R Z5543 u93 93) u106 106),Z2560,Z2560⟩,⟨Z3452,Z6188,Z3452,Z3452⟩⟩,⟨⟨(R u22 Z869 22),Z4482,Z7245,(R u22 Z869 22)⟩,⟨Z1959,(R Z5260 u87 87),Z1959,Z1959⟩,⟨(R u117 Z2740 117),Z5695,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3641,Z6418,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,Z6494,(R u65 Z22 65)⟩,⟨Z940,Z4517,Z7305,Z940⟩,⟨(R u104 Z2012 104),(R Z5290 u87 87),(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z5722,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u65 Z202 65),Z3876,Z6738,(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),Z4656,Z7494,(R u121 Z1270 121)⟩,⟨Z2233,Z5383,Z2233,Z2233⟩,⟨(R u121 Z2976 121),(R Z5810 u127 127),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z461,(R Z4206 u87 87),Z6886,Z461⟩,⟨Z1507,(R (R Z4806 u78 78) u91 91),(R Z7808 u46 46),Z1507⟩,⟨Z2407,(R Z5475 u91 91),Z2407,Z2407⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z6034,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4350 u91 91),(R Z7091 u46 46),(R u79 Z732 79)⟩,⟨(R u4 Z1827 4),(R Z4895 u78 78),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2645,(R Z5566 u93 93),Z2645,Z2645⟩,⟨Z3531,Z6274,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3750,Z6549,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z4561 u106 106),(R Z7388 u46 46),(R u4 Z987 4)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5316 u91 91),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u120 Z2892 120),(R Z5742 u127 127),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z277 u86 86),Z3966,Z6769,(R Z277 u86 86)⟩,⟨Z1319,Z4702,Z7558,Z1319⟩,⟨Z2264,Z5403,Z2264,Z2264⟩,⟨(R u121 Z3027 121),(R Z5837 u127 127),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4248 u87 87),Z6935,(R u79 Z532 79)⟩,⟨(R u96 Z1643 96),(R (R (R Z4825 u78 78) u93 93) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u79 Z2442 79),(R Z5497 u91 91),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3352,Z6074,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4382 u93 93) u106 106),Z7129,(R u79 Z749 79)⟩,⟨(R u53 Z1874 53),(R (R (R Z5208 u87 87) u91 91) u93 93),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2693 120),Z5654,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3564,Z6330,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3792,Z6622,(R u4 Z148 4)⟩,⟨(R u53 Z1038 53),(R (R Z4588 u106 106) u127 127),Z7420,(R u53 Z1038 53)⟩,⟨Z2140,(R Z5334 u93 93),Z2140,Z2140⟩,⟨(R u57 Z2927 57),(R Z5766 u106 106),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4006 u78 78),Z6798,(R u68 Z361 68)⟩,⟨Z1349,(R (R (R Z4769 u78 78) u87 87) u91 91),(R Z7628 u46 46),Z1349⟩,⟨Z2295,(R (R Z5425 u91 91) u93 93),Z2295,Z2295⟩,⟨Z3098,Z5866,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z581 68),(R Z4276 u106 106),Z7020,(R u68 Z581 68)⟩,⟨Z1729,(R Z4857 u78 78),Z1729,Z1729⟩,⟨(R u104 Z2495 104),(R Z5530 u93 93),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3417,Z6132,Z3417,Z3417⟩⟩,⟨⟨(R u96 Z803 96),(R Z4412 u93 93),Z7191,(R u96 Z803 96)⟩,⟨(R u117 Z1917 117),(R (R Z5229 u87 87) u93 93),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2724 53),Z5678,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3587,Z6374,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3835,Z6701,(R u68 Z164 68)⟩,⟨(R Z1153 u31 31),Z4624,Z7461,(R Z1153 u31 31)⟩,⟨Z2204,Z5364,Z2204,Z2204⟩,⟨(R u121 Z2943 121),(R (R Z5788 u106 106) u127 127),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4039 u78 78),(R Z6835 u46 46),(R u65 Z415 65)⟩,⟨(R u96 Z1431 96),(R Z4788 u78 78),Z7709,(R u96 Z1431 96)⟩,⟨Z2347,(R Z5456 u91 91),Z2347,Z2347⟩,⟨Z3202,Z5982,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z640 79),(R Z4312 u127 127),Z7063,(R u79 Z640 79)⟩,⟨Z1787,(R (R Z4875 u78 78) u127 127),Z1787,Z1787⟩,⟨Z2582,(R (R Z5548 u93 93) u106 106),Z2582,Z2582⟩,⟨Z3470,Z6196,Z3470,Z3470⟩⟩,⟨⟨Z879,Z4489,Z7254,Z879⟩,⟨(R u104 Z1965 104),(R (R Z5267 u87 87) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2744 117),Z5700,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3647,(R Z6434 u46 46),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,Z6513,(R u65 Z26 65)⟩,⟨(R Z966 u87 87),Z4529,(R Z7328 u46 46),(R Z966 u87 87)⟩,⟨Z2029,(R (R Z5297 u87 87) u127 127),Z2029,Z2029⟩,⟨(R u117 Z2787 117),Z5726,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3880,Z6745,(R u65 Z212 65)⟩,⟨Z1299,(R Z4672 u127 127),Z7504,Z1299⟩,⟨Z2238,(R Z5389 u127 127),Z2238,Z2238⟩,⟨(R Z2998 u106 106),Z5817,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4220 u87 87),(R Z6897 u46 46),(R Z487 u78 78)⟩,⟨(R u22 Z1517 22),(R (R Z4811 u78 78) u91 91),Z7825,(R u22 Z1517 22)⟩,⟨Z2415,(R (R Z5480 u91 91) u127 127),Z2415,Z2415⟩,⟨Z3319,Z6046,Z3319,Z3319⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R Z4361 u91 91),(R Z7103 u46 46),(R u95 (R u79 Z737 79) 95)⟩,⟨(R u4 Z1838 4),(R (R Z4902 u78 78) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2660,(R (R Z5571 u93 93) u127 127),Z2660,Z2660⟩,⟨Z3538,Z6294,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3762,(R Z6554 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4568 u106 106),(R Z7393 u46 46),(R u68 Z1002 68)⟩,⟨Z2083,(R Z5320 u91 91),Z2083,Z2083⟩,⟨(R u120 (R u104 Z2901 104) 120),(R Z5751 u127 127),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3986 u78 78),Z6777,(R Z302 u15 15)⟩,⟨Z1327,(R Z4708 u127 127),Z7575,Z1327⟩,⟨Z2274,Z5409,Z2274,Z2274⟩,⟨Z3052,(R Z5842 u127 127),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z551 4),(R Z4254 u91 91),Z6944,(R u4 Z551 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z4843 u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u64 Z2460 64),(R (R Z5502 u91 91) u127 127),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3359,(R Z6088 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z758,(R Z4389 u93 93),(R Z7148 u46 46),Z758⟩,⟨(R u53 Z1885 53),(R (R Z5213 u87 87) u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2699 120),(R Z5662 u127 127),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3570,Z6338,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3797,Z6646,(R u4 Z152 4)⟩,⟨(R u22 Z1087 22),Z4596,Z7429,(R u22 Z1087 22)⟩,⟨(R Z2158 u46 46),(R (R Z5339 u93 93) u127 127),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2931 121),(R Z5771 u106 106),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4012 u78 78) u106 106),Z6803,(R u68 Z372 68)⟩,⟨(R Z1367 u31 31),(R (R (R Z4774 u78 78) u87 87) u106 106),(R Z7648 u46 46),(R Z1367 u31 31)⟩,⟨(R Z2320 u46 46),(R (R (R Z5430 u91 91) u93 93) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3102,Z5914,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z589 68),Z4286,(R Z7032 u46 46),(R u68 Z589 68)⟩,⟨Z1738,(R (R Z4861 u78 78) u106 106),Z1738,Z1738⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5534 u93 93),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,(R Z6154 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4417 u93 93) u127 127),Z7199,(R u65 Z840 65)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R (R Z5234 u87 87) u93 93) u127 127),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u53 Z2729 53),Z5685,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3594,Z6392,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3841,Z6719,(R u68 Z168 68)⟩,⟨(R u22 Z1185 22),Z4629,(R Z7470 u46 46),(R u22 Z1185 22)⟩,⟨Z2213,Z5370,Z2213,Z2213⟩,⟨(R u57 Z2947 57),Z5794,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4044 u78 78),(R Z6844 u46 46),(R u65 Z424 65)⟩,⟨Z1436,(R Z4792 u78 78),(R Z7727 u46 46),Z1436⟩,⟨Z2388,(R Z5462 u91 91),Z2388,Z2388⟩,⟨(R Z3206 u128 128),Z5998,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z655,(R Z4325 u91 91),Z7068,Z655⟩,⟨Z1791,(R Z4880 u78 78),Z1791,Z1791⟩,⟨Z2601,(R Z5552 u93 93),Z2601,Z2601⟩,⟨Z3475,Z6214,Z3475,Z3475⟩⟩,⟨⟨Z899,Z4501,Z7275,Z899⟩,⟨Z1977,(R (R Z5271 u87 87) u106 106),Z1977,Z1977⟩,⟨(R u117 Z2749 117),(R Z5707 u127 127),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3671,Z6442,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3683,Z6462,(R u1 Z12 1)⟩,⟨(R Z915 u86 86),Z4508,Z7294,(R Z915 u86 86)⟩,⟨(R Z2001 u40 40),(R Z5277 u87 87),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2758 53),(R Z5712 u106 106),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3863,Z6731,(R u68 Z173 68)⟩,⟨(R u57 Z1239 57),Z4644,Z7481,(R u57 Z1239 57)⟩,⟨Z2221,(R Z5375 u106 106),Z2221,Z2221⟩,⟨(R u57 Z2952 57),(R Z5801 u127 127),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z436,(R Z4190 u87 87),(R Z6865 u46 46),Z436⟩,⟨(R Z1470 u31 31),(R (R Z4798 u78 78) u127 127),Z7751,(R Z1470 u31 31)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z5467 u91 91) u106 106),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u64 Z3219 64),(R Z6014 u46 46),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z664,(R Z4341 u91 91),Z7077,Z664⟩,⟨Z1813,(R Z4886 u78 78),Z1813,Z1813⟩,⟨Z2610,(R (R Z5558 u93 93) u127 127),Z2610,Z2610⟩,⟨Z3498,Z6226,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,Z6526,(R u65 Z31 65)⟩,⟨(R u4 Z973 4),Z4548,Z7348,(R u4 Z973 4)⟩,⟨(R u104 Z2061 104),(R Z5305 u87 87),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u53 Z2820 53),Z5732,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z225,Z3885,Z6759,Z225⟩,⟨Z1311,Z4685,(R Z7527 u46 46),Z1311⟩,⟨Z2243,Z5395,Z2243,Z2243⟩,⟨(R u57 Z3003 57),Z5825,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z493,(R Z4230 u87 87),(R Z6913 u46 46),Z493⟩,⟨(R (R (R Z1551 u78 78) u86 86) u93 93),(R (R Z4817 u78 78) u93 93),(R Z7849 u46 46),(R (R (R Z1551 u78 78) u86 86) u93 93)⟩,⟨Z2429,(R Z5488 u91 91),Z2429,Z2429⟩,⟨Z3331,Z6058,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z742 79),(R Z4373 u93 93),Z7113,(R u79 Z742 79)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z5198 u87 87) u106 106),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2666,(R Z5578 u93 93),Z2666,Z2666⟩,⟨Z3545,Z6304,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,Z6561,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4580 u106 106),(R Z7407 u46 46),(R u68 Z1012 68)⟩,⟨(R u57 Z2095 57),(R (R Z5326 u91 91) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),(R Z5758 u106 106),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3993 u78 78) u93 93),Z6785,(R u4 Z335 4)⟩,⟨Z1336,(R Z4726 u127 127),(R Z7593 u46 46),Z1336⟩,⟨Z2287,(R Z5417 u127 127),Z2287,Z2287⟩,⟨(R u64 Z3070 64),(R Z5852 u127 127),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4265,(R Z6978 u46 46),(R u4 Z561 4)⟩,⟨(R u65 Z1698 65),(R (R Z4849 u78 78) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2481,(R (R Z5522 u93 93) u106 106),Z2481,Z2481⟩,⟨Z3384,Z6106,Z3384,Z3384⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4396 u93 93),(R Z7167 u46 46),(R (R Z781 u15 15) u32 32)⟩,⟨(R u117 Z1903 117),(R (R Z5220 u87 87) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2706,(R Z5669 u106 106),Z2706,Z2706⟩,⟨Z3578,Z6354,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3805,Z6678,(R u4 Z157 4)⟩,⟨(R u22 Z1098 22),Z4609,(R Z7440 u46 46),(R u22 Z1098 22)⟩,⟨Z2189,Z5356,Z2189,Z2189⟩,⟨(R u121 Z2936 121),(R Z5777 u106 106),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z387,(R Z4023 u78 78),Z6818,Z387⟩,⟨Z1403,(R (R Z4779 u78 78) u87 87),Z7671,Z1403⟩,⟨Z2328,(R Z5447 u91 91),Z2328,Z2328⟩,⟨(R u57 (R u53 Z3116 53) 57),Z5958,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z605,Z4301,(R Z7049 u46 46),Z605⟩,⟨(R Z1763 u106 106),(R (R (R Z4867 u78 78) u106 106) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5540 u93 93),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3441,Z6178,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z854 65),(R Z4474 u106 106),Z7233,(R u65 Z854 65)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5257 u87 87) u127 127),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u117 Z2737 117),Z5691,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3632,Z6409,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R Z6480 u46 46),(R u1 Z18 1)⟩,⟨Z926,(R Z4512 u127 127),Z7302,Z926⟩,⟨(R u104 Z2008 104),(R (R Z5284 u87 87) u127 127),(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u53 (R u22 Z2762 22) 53),Z5717,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3873,Z6735,(R u1 Z180 1)⟩,⟨(R u57 Z1250 57),Z4650,Z7490,(R u57 Z1250 57)⟩,⟨Z2225,(R Z5380 u106 106),Z2225,Z2225⟩,⟨(R u57 Z2956 57),(R Z5806 u127 127),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z453,(R (R Z4196 u87 87) u91 91),(R Z6878 u46 46),Z453⟩,⟨Z1500,(R (R (R Z4803 u78 78) u91 91) u106 106),(R Z7764 u46 46),Z1500⟩,⟨Z2403,(R (R (R Z5472 u91 91) u106 106) u127 127),Z2403,Z2403⟩,⟨(R u64 Z3267 64),Z6022,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4346 u91 91),Z7082,(R Z676 u46 46)⟩,⟨Z1817,(R Z4891 u78 78),Z1817,Z1817⟩,⟨Z2634,(R Z5563 u93 93),Z2634,Z2634⟩,⟨Z3505,Z6253,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3738,Z6541,Z35⟩,⟨(R u4 Z982 4),(R Z4557 u106 106),(R Z7358 u46 46),(R u4 Z982 4)⟩,⟨(R u120 (R u104 Z2066 104) 120),(R (R Z5312 u87 87) u127 127),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z5738,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u22 Z248 22),Z3891,Z6766,(R u22 Z248 22)⟩,⟨Z1315,(R Z4692 u127 127),Z7543,Z1315⟩,⟨Z2254,Z5400,Z2254,Z2254⟩,⟨(R u57 Z3013 57),(R Z5831 u127 127),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4242 u87 87),Z6927,(R Z518 u15 15)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z4821 u78 78) u93 93),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u79 Z2436 79),(R (R Z5493 u91 91) u127 127),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3339,Z6064,Z3339,Z3339⟩⟩,⟨⟨(R u79 Z746 79),(R Z4378 u93 93),Z7123,(R u79 Z746 79)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z5205 u87 87),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2690,(R (R Z5585 u93 93) u127 127),Z2690,Z2690⟩,⟨Z3550,Z6312,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,(R Z6614 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R (R Z4585 u106 106) u127 127),Z7413,Z1023⟩,⟨(R u121 Z2126 121),(R Z5331 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),(R Z5762 u106 106),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4002 u78 78),Z6790,(R u4 Z346 4)⟩,⟨Z1340,(R Z4731 u127 127),(R Z7623 u46 46),Z1340⟩,⟨(R Z2292 u106 106),(R (R Z5422 u91 91) u93 93),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3086,Z5860,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z574 68),(R Z4273 u106 106),Z7009,(R u68 Z574 68)⟩,⟨Z1720,(R Z4853 u78 78),Z1720,Z1720⟩,⟨(R u104 Z2489 104),(R Z5526 u93 93),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3390,Z6126,Z3390,Z3390⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4404 u93 93),(R Z7184 u46 46),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u117 Z1911 117),(R (R Z5226 u87 87) u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2716,Z5673,Z2716,Z2716⟩,⟨Z3583,Z6364,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3823,(R Z6690 u46 46),(R u68 Z161 68)⟩,⟨Z1135,Z4616,(R Z7449 u46 46),Z1135⟩,⟨Z2198,Z5361,Z2198,Z2198⟩,⟨(R u121 Z2940 121),(R (R Z5782 u106 106) u127 127),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4029 u78 78),Z6826,(R u1 Z396 1)⟩,⟨(R Z1415 u32 32),(R (R Z4784 u78 78) u91 91),(R Z7683 u46 46),(R Z1415 u32 32)⟩,⟨Z2344,(R (R Z5453 u91 91) u127 127),Z2344,Z2344⟩,⟨(R u121 (R u117 Z3148 117) 121),Z5974,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z619,(R Z4309 u127 127),Z7056,Z619⟩,⟨Z1773,(R Z4871 u78 78),Z1773,Z1773⟩,⟨Z2576,(R (R Z5544 u93 93) u106 106),Z2576,Z2576⟩,⟨Z3454,Z6190,Z3454,Z3454⟩⟩,⟨⟨(R u22 Z871 22),Z4485,Z7250,(R u22 Z871 22)⟩,⟨(R u104 Z1961 104),(R Z5261 u87 87),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2741 117),Z5696,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3642,Z6422,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,Z6502,(R u65 Z23 65)⟩,⟨Z941,Z4520,(R Z7316 u46 46),Z941⟩,⟨(R u104 Z2013 104),(R (R Z5291 u87 87) u127 127),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z5723,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3877,Z6740,(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),Z4666,Z7496,(R u121 Z1271 121)⟩,⟨Z2235,Z5384,Z2235,Z2235⟩,⟨(R u121 Z2977 121),Z5814,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z462,(R Z4212 u87 87),Z6887,Z462⟩,⟨(R u22 Z1508 22),(R (R Z4807 u78 78) u91 91),(R Z7812 u46 46),(R u22 Z1508 22)⟩,⟨Z2409,(R Z5476 u91 91),Z2409,Z2409⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),Z6036,(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z4352 u91 91),Z7092,(R u95 (R u79 Z734 79) 95)⟩,⟨(R u4 Z1828 4),(R Z4896 u78 78),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2648,(R Z5567 u93 93),Z2648,Z2648⟩,⟨Z3533,(R Z6278 u46 46),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3754,Z6550,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z4564 u106 106),Z7389,(R u4 Z989 4)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5317 u91 91) u106 106),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z5745,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z3982 u78 78) u87 87),Z6774,(R (R Z279 u78 78) u86 86)⟩,⟨Z1320,Z4704,Z7564,Z1320⟩,⟨Z2267,Z5405,Z2267,Z2267⟩,⟨(R u121 Z3028 121),Z5838,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4249 u87 87) u127 127),Z6941,(R Z543 u91 91)⟩,⟨(R u96 Z1644 96),(R (R Z4839 u78 78) u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u79 Z2445 79),(R (R Z5498 u91 91) u127 127),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3353,Z6076,Z3353,Z3353⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R (R Z4384 u93 93) u106 106),Z7132,(R u95 (R u79 Z750 79) 95)⟩,⟨(R u53 Z1877 53),(R (R Z5210 u87 87) u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2694,Z5655,Z2694,Z2694⟩,⟨Z3566,(R Z6333 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3793,Z6634,(R u4 Z149 4)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),Z4589,Z7423,(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z2145,(R Z5335 u93 93),Z2145,Z2145⟩,⟨(R u57 Z2928 57),(R (R Z5767 u106 106) u127 127),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4008 u78 78),Z6799,(R u68 Z365 68)⟩,⟨Z1355,(R (R (R Z4770 u78 78) u87 87) u93 93),Z7630,Z1355⟩,⟨(R Z2316 u46 46),(R (R Z5426 u91 91) u93 93),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3099 u128 128),(R Z5867 u127 127),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4281,(R Z7027 u46 46),(R u68 Z583 68)⟩,⟨Z1734,(R (R Z4858 u78 78) u127 127),Z1734,Z1734⟩,⟨(R u104 Z2498 104),(R (R Z5531 u93 93) u127 127),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3418,Z6138,Z3418,Z3418⟩⟩,⟨⟨(R u96 Z804 96),(R Z4413 u93 93),Z7192,(R u96 Z804 96)⟩,⟨Z1919,(R (R Z5230 u87 87) u93 93),Z1919,Z1919⟩,⟨(R u53 Z2725 53),(R Z5679 u127 127),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3589,Z6382,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3837,Z6702,(R u68 Z165 68)⟩,⟨(R Z1155 u31 31),Z4625,Z7463,(R Z1155 u31 31)⟩,⟨Z2207,Z5365,Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z5789,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4040 u78 78),Z6836,(R u65 Z418 65)⟩,⟨(R u96 Z1432 96),(R (R Z4789 u78 78) u106 106),Z7715,(R u96 Z1432 96)⟩,⟨Z2376,(R Z5457 u91 91),Z2376,Z2376⟩,⟨Z3203,Z5986,Z3203,Z3203⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4313 u91 91) u93 93),(R Z7064 u46 46),(R (R Z650 u78 78) u93 93)⟩,⟨Z1788,(R Z4876 u78 78),Z1788,Z1788⟩,⟨Z2583,(R (R Z5549 u93 93) u106 106),Z2583,Z2583⟩,⟨Z3471,Z6202,Z3471,Z3471⟩⟩,⟨⟨(R u22 Z882 22),Z4490,(R Z7268 u46 46),(R u22 Z882 22)⟩,⟨(R u104 Z1966 104),(R (R Z5268 u87 87) u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2745 117),(R Z5701 u127 127),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3649,(R Z6436 u46 46),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3725,Z6514,(R u65 Z27 65)⟩,⟨(R Z967 u91 91),Z4530,Z7332,(R Z967 u91 91)⟩,⟨(R u104 Z2057 104),(R Z5300 u87 87),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2806,Z5727,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z213 65),Z3881,Z6746,(R u65 Z213 65)⟩,⟨Z1300,Z4674,Z7509,Z1300⟩,⟨Z2239,Z5390,Z2239,Z2239⟩,⟨Z2999,Z5820,Z2999,Z2999⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4221 u87 87),Z6898,(R (R Z488 u78 78) u106 106)⟩,⟨(R u22 Z1518 22),(R (R (R Z4812 u78 78) u91 91) u127 127),(R Z7827 u46 46),(R u22 Z1518 22)⟩,⟨Z2418,(R Z5481 u91 91),Z2418,Z2418⟩,⟨Z3321,Z6050,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z738 79),(R Z4362 u91 91),Z7104,(R u79 Z738 79)⟩,⟨(R u68 Z1848 68),(R (R Z4903 u78 78) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2661,(R Z5572 u93 93),Z2661,Z2661⟩,⟨Z3539,Z6296,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3763,(R Z6555 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4569 u106 106),Z7398,(R u68 Z1004 68)⟩,⟨(R u57 Z2086 57),(R Z5321 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R u104 Z2904 104) 120),(R Z5752 u127 127),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R Z303 u15 15),(R Z3987 u78 78),Z6780,(R Z303 u15 15)⟩,⟨Z1328,Z4721,Z7576,Z1328⟩,⟨Z2275,Z5410,Z2275,Z2275⟩,⟨Z3061,Z5845,Z3061,Z3061⟩⟩,⟨⟨(R u4 Z554 4),(R Z4256 u91 91),Z6946,(R u4 Z554 4)⟩,⟨(R u1 Z1663 1),(R Z4844 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,(R Z5506 u91 91),Z2461,Z2461⟩,⟨Z3373,Z6090,Z3373,Z3373⟩⟩,⟨⟨Z771,(R Z4390 u93 93),Z7149,Z771⟩,⟨(R u53 Z1887 53),(R (R Z5214 u87 87) u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2701,(R Z5663 u106 106),Z2701,Z2701⟩,⟨Z3572,Z6340,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3799,(R Z6673 u46 46),(R u4 Z153 4)⟩,⟨(R u22 Z1088 22),Z4597,(R Z7430 u46 46),(R u22 Z1088 22)⟩,⟨(R Z2159 u46 46),Z5352,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2932 121),(R Z5772 u106 106),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z4016 u78 78),Z6808,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1394,(R (R Z4775 u78 78) u87 87),Z7649,Z1394⟩,⟨Z2321,(R Z5443 u91 91),Z2321,Z2321⟩,⟨(R Z3103 u128 128),Z5923,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4289,Z7037,(R u68 Z590 68)⟩,⟨Z1744,(R (R Z4862 u78 78) u106 106),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5535 u93 93),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,Z6158,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4418 u93 93) u127 127),Z7200,(R u65 Z843 65)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5247 u87 87),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u53 Z2731 53),(R Z5686 u127 127),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3595,Z6394,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3854,Z6720,(R u68 Z169 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z4632,Z7471,(R (R Z1207 u32 32) u56 56)⟩,⟨Z2216,Z5371,Z2216,Z2216⟩,⟨(R u57 Z2948 57),(R Z5795 u127 127),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4045 u78 78) u127 127),Z6845,(R u65 Z427 65)⟩,⟨(R u96 Z1438 96),(R Z4793 u78 78),(R Z7728 u46 46),(R u96 Z1438 96)⟩,⟨(R Z2395 u106 106),(R (R Z5463 u91 91) u127 127),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3207 u128 128),Z6000,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z657,(R (R Z4330 u91 91) u106 106),Z7069,Z657⟩,⟨Z1799,(R Z4881 u78 78),Z1799,Z1799⟩,⟨Z2602,(R Z5553 u93 93),Z2602,Z2602⟩,⟨Z3488,(R Z6218 u46 46),Z3488,Z3488⟩⟩,⟨⟨Z905,Z4502,(R Z7283 u46 46),Z905⟩,⟨Z1990,(R (R Z5272 u87 87) u106 106),Z1990,Z1990⟩,⟨(R u117 Z2750 117),(R Z5708 u106 106),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3674,Z6450,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3684,Z6464,(R u1 Z13 1)⟩,⟨(R Z916 u86 86),(R Z4509 u127 127),Z7295,(R Z916 u86 86)⟩,⟨(R u104 Z2004 104),(R Z5278 u87 87),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2759 53),(R Z5714 u106 106),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3864,Z6732,(R u68 Z174 68)⟩,⟨(R u57 Z1242 57),(R Z4646 u127 127),(R Z7483 u46 46),(R u57 Z1242 57)⟩,⟨Z2222,(R Z5376 u106 106),Z2222,Z2222⟩,⟨(R u57 Z2953 57),Z5802,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z440,(R Z4192 u87 87),(R Z6874 u46 46),Z440⟩,⟨(R Z1471 u31 31),(R (R (R Z4799 u78 78) u91 91) u93 93),(R Z7759 u46 46),(R Z1471 u31 31)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z5468 u91 91) u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3228,(R Z6016 u46 46),Z3228,Z3228⟩⟩,⟨⟨Z666,(R Z4343 u91 91),(R Z7078 u46 46),Z666⟩,⟨Z1814,(R Z4887 u78 78),Z1814,Z1814⟩,⟨Z2611,(R Z5559 u93 93),Z2611,Z2611⟩,⟨Z3500,Z6234,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,Z6537,(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R Z4549 u127 127),(R Z7349 u46 46),(R u4 Z976 4)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5306 u87 87) u127 127),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u53 Z2821 53),Z5735,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z228,Z3886,(R Z6760 u46 46),Z228⟩,⟨Z1312,Z4686,Z7529,Z1312⟩,⟨Z2245,(R Z5396 u127 127),Z2245,Z2245⟩,⟨(R u57 Z3010 57),Z5826,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4232 u87 87),Z6914,(R Z514 u15 15)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z4818 u78 78) u93 93),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u79 Z2431 79),(R Z5489 u91 91),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3333,Z6060,Z3333,Z3333⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R Z4374 u93 93),(R Z7114 u46 46),(R u95 (R u79 Z743 79) 95)⟩,⟨(R u68 Z1859 68),(R Z5199 u87 87),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2668,(R Z5579 u93 93),Z2668,Z2668⟩,⟨Z3546,Z6306,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,Z6562,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4581 u106 106),Z7408,(R u68 Z1013 68)⟩,⟨(R u121 Z2121 121),(R Z5328 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),(R Z5759 u106 106),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3994 u78 78) u93 93),Z6786,(R u4 Z339 4)⟩,⟨Z1337,(R Z4728 u127 127),Z7594,Z1337⟩,⟨(R Z2289 u106 106),(R (R Z5419 u91 91) u93 93),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u64 Z3071 64),Z5854,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4266,Z6985,(R u4 Z563 4)⟩,⟨(R u65 Z1700 65),(R Z4850 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2482 104),(R Z5523 u93 93),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3385,Z6110,Z3385,Z3385⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4398 u93 93),(R Z7168 u46 46),(R (R Z782 u15 15) u32 32)⟩,⟨(R u117 Z1905 117),(R (R (R Z5221 u87 87) u91 91) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2707,(R Z5670 u106 106),Z2707,Z2707⟩,⟨Z3579,Z6358,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,Z6679,(R u4 Z158 4)⟩,⟨(R u22 Z1100 22),Z4612,Z7441,(R u22 Z1100 22)⟩,⟨Z2193,Z5357,Z2193,Z2193⟩,⟨(R u121 Z2937 121),(R (R Z5778 u106 106) u127 127),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4024 u78 78),Z6819,(R u1 Z389 1)⟩,⟨Z1404,(R (R Z4781 u78 78) u87 87),(R Z7678 u46 46),Z1404⟩,⟨Z2330,(R Z5449 u91 91),Z2330,Z2330⟩,⟨(R u57 (R u53 Z3122 53) 57),Z5962,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z607,Z4305,Z7050,Z607⟩,⟨(R Z1764 u106 106),(R Z4868 u78 78),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5541 u93 93) u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3445,Z6182,Z3445,Z3445⟩⟩,⟨⟨Z859,Z4477,Z7235,Z859⟩,⟨(R u104 Z1952 104),(R (R Z5258 u87 87) u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2738 117),(R Z5692 u127 127),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3633,Z6410,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,Z6484,(R u65 Z20 65)⟩,⟨Z935,(R Z4513 u106 106),(R Z7303 u46 46),Z935⟩,⟨(R u104 Z2009 104),(R Z5285 u87 87),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 (R u22 Z2763 22) 53),Z5718,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3874,Z6736,(R u1 Z186 1)⟩,⟨(R u57 Z1253 57),Z4652,Z7491,(R u57 Z1253 57)⟩,⟨Z2230,(R (R Z5381 u106 106) u127 127),Z2230,Z2230⟩,⟨(R u121 Z2973 121),Z5808,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z456,(R (R Z4197 u87 87) u93 93),(R Z6879 u46 46),Z456⟩,⟨(R u22 Z1505 22),(R (R Z4804 u78 78) u91 91),(R Z7799 u46 46),(R u22 Z1505 22)⟩,⟨Z2404,(R Z5473 u91 91),Z2404,Z2404⟩,⟨(R u64 Z3270 64),Z6030,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4348 u91 91),Z7087,(R Z677 u46 46)⟩,⟨Z1818,(R Z4892 u78 78),Z1818,Z1818⟩,⟨Z2635,(R Z5564 u93 93),Z2635,Z2635⟩,⟨Z3527,Z6254,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3739,Z6542,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z4558 u106 106),Z7374,(R u4 Z984 4)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z5313 u91 91) u93 93),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u117 Z2844 117),Z5740,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z250,Z3892,Z6767,Z250⟩,⟨Z1316,Z4697,Z7549,Z1316⟩,⟨Z2256,Z5401,Z2256,Z2256⟩,⟨(R u57 Z3014 57),Z5835,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z523,(R Z4245 u87 87),(R Z6928 u46 46),Z523⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z4823 u78 78) u93 93),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2438,(R Z5494 u91 91),Z2438,Z2438⟩,⟨Z3341,Z6070,Z3341,Z3341⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),(R Z4380 u93 93),(R Z7124 u46 46),(R u95 (R u79 Z747 79) 95)⟩,⟨(R u68 Z1864 68),(R Z5206 u87 87),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2691 u56 56),(R (R Z5586 u93 93) u127 127),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3551,Z6318,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3787,(R Z6616 u46 46),(R u4 Z144 4)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R (R Z4586 u106 106) u127 127),Z7418,(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u121 Z2128 121),(R Z5332 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2924 57),(R Z5763 u106 106),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4004 u78 78),Z6791,(R u4 Z351 4)⟩,⟨Z1343,(R Z4732 u127 127),Z7624,Z1343⟩,⟨Z2293,(R (R Z5423 u91 91) u93 93),Z2293,Z2293⟩,⟨Z3092,(R Z5861 u127 127),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z577 68),(R Z4274 u106 106),Z7014,(R u68 Z577 68)⟩,⟨Z1723,(R Z4854 u78 78),Z1723,Z1723⟩,⟨(R u104 Z2491 104),(R Z5527 u93 93),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3399,Z6129,Z3399,Z3399⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4409 u93 93),Z7189,(R u96 (R u79 Z792 79) 96)⟩,⟨(R u117 Z1913 117),(R (R Z5227 u87 87) u93 93),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2722 53),Z5675,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3585,Z6370,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3830,(R Z6692 u46 46),(R u68 Z162 68)⟩,⟨Z1139,(R Z4620 u127 127),Z7450,Z1139⟩,⟨Z2200,(R Z5362 u127 127),Z2200,Z2200⟩,⟨(R u121 Z2941 121),(R Z5786 u106 106),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4032 u78 78),Z6829,(R u1 Z398 1)⟩,⟨(R Z1419 u32 32),(R (R Z4785 u78 78) u93 93),(R Z7693 u46 46),(R Z1419 u32 32)⟩,⟨Z2345,(R (R Z5454 u91 91) u106 106),Z2345,Z2345⟩,⟨Z3158,Z5978,Z3158,Z3158⟩⟩,⟨⟨(R Z621 u15 15),(R Z4310 u127 127),Z7057,(R Z621 u15 15)⟩,⟨Z1776,(R Z4873 u78 78),Z1776,Z1776⟩,⟨Z2579,(R (R Z5545 u93 93) u106 106),Z2579,Z2579⟩,⟨Z3456,Z6193,Z3456,Z3456⟩⟩,⟨⟨(R u22 Z875 22),Z4486,Z7252,(R u22 Z875 22)⟩,⟨(R u104 Z1962 104),(R Z5265 u87 87),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2742 117),(R Z5697 u127 127),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3644,Z6424,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z6506,(R u65 Z24 65)⟩,⟨Z947,Z4522,Z7317,Z947⟩,⟨Z2014,(R Z5292 u87 87),Z2014,Z2014⟩,⟨(R u117 Z2784 117),(R Z5724 u127 127),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3878,Z6743,(R u65 Z207 65)⟩,⟨(R (R Z1282 u91 91) u93 93),Z4668,Z7498,(R (R Z1282 u91 91) u93 93)⟩,⟨Z2236,Z5387,Z2236,Z2236⟩,⟨(R u121 Z2979 121),(R Z5815 u127 127),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z464,(R (R Z4214 u87 87) u106 106),Z6890,Z464⟩,⟨(R u22 Z1509 22),(R (R Z4808 u78 78) u91 91),(R Z7813 u46 46),(R u22 Z1509 22)⟩,⟨Z2412,(R Z5478 u91 91),Z2412,Z2412⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z6042,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4358 u91 91),Z7097,(R u79 Z735 79)⟩,⟨(R u4 Z1833 4),(R (R Z4897 u78 78) u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,(R Z5569 u93 93),Z2649,Z2649⟩,⟨Z3534,(R Z6280 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,Z6552,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z4565 u106 106),Z7390,(R u4 Z990 4)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5318 u91 91),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z5746 u127 127),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z3984 u78 78) u87 87),(R Z6775 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨Z1322,(R Z4705 u127 127),Z7567,Z1322⟩,⟨Z2268,Z5406,Z2268,Z2268⟩,⟨(R u121 Z3039 121),Z5840,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z546,(R (R Z4250 u87 87) u127 127),(R Z6942 u46 46),Z546⟩,⟨(R u96 Z1646 96),(R Z4840 u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2448 u127 127),(R Z5500 u91 91),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3355,Z6082,Z3355,Z3355⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R Z4385 u93 93),(R Z7133 u46 46),(R u95 (R u79 Z751 79) 95)⟩,⟨(R u53 Z1879 53),(R (R Z5211 u87 87) u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2697 120),Z5660,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3568,(R Z6334 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3794,(R Z6638 u46 46),(R u4 Z150 4)⟩,⟨(R u22 Z1079 22),Z4592,Z7424,(R u22 Z1079 22)⟩,⟨Z2151,(R Z5337 u93 93),Z2151,Z2151⟩,⟨(R u57 Z2929 57),(R Z5768 u106 106),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z4009 u78 78) u106 106),Z6801,(R u104 (R u68 Z367 68) 104)⟩,⟨(R Z1363 u31 31),(R (R Z4772 u78 78) u87 87),Z7640,(R Z1363 u31 31)⟩,⟨(R Z2318 u46 46),(R (R Z5428 u91 91) u93 93),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3100 u128 128),(R Z5868 u127 127),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4282,Z7028,(R u68 Z586 68)⟩,⟨Z1735,(R (R Z4859 u78 78) u106 106),Z1735,Z1735⟩,⟨(R Z2503 u128 128),(R (R Z5532 u93 93) u106 106),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3420,Z6142,Z3420,Z3420⟩⟩,⟨⟨Z811,(R Z4414 u93 93),Z7197,Z811⟩,⟨Z1924,(R (R Z5232 u87 87) u93 93),Z1924,Z1924⟩,⟨(R u53 Z2726 53),Z5681,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3591,Z6384,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3839,Z6716,(R u68 Z166 68)⟩,⟨Z1182,Z4626,Z7465,Z1182⟩,⟨Z2210,Z5366,Z2210,Z2210⟩,⟨(R u121 Z2945 121),Z5790,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4041 u78 78),Z6840,(R u65 Z421 65)⟩,⟨(R u96 Z1433 96),(R Z4790 u78 78),(R Z7723 u46 46),(R u96 Z1433 96)⟩,⟨Z2377,(R Z5458 u91 91),Z2377,Z2377⟩,⟨Z3204,Z5989,Z3204,Z3204⟩⟩,⟨⟨Z653,(R (R Z4314 u91 91) u93 93),Z7065,Z653⟩,⟨Z1789,(R Z4877 u78 78),Z1789,Z1789⟩,⟨Z2585,(R (R (R Z5550 u93 93) u106 106) u127 127),Z2585,Z2585⟩,⟨Z3472,Z6206,Z3472,Z3472⟩⟩,⟨⟨Z888,Z4493,Z7269,Z888⟩,⟨Z1968,(R (R Z5269 u87 87) u106 106),Z1968,Z1968⟩,⟨(R u117 Z2747 117),Z5705,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3651,Z6438,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3727,(R Z6518 u46 46),(R u65 Z28 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z4541,Z7338,(R (R Z968 u87 87) u91 91)⟩,⟨(R u104 Z2058 104),(R Z5301 u87 87),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u53 Z2817 53),Z5729,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3882,Z6748,(R u65 Z214 65)⟩,⟨Z1302,Z4676,Z7512,Z1302⟩,⟨Z2240,Z5391,Z2240,Z2240⟩,⟨(R u57 Z3000 57),Z5821,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4222 u87 87),Z6902,(R Z490 u106 106)⟩,⟨Z1519,(R (R Z4814 u78 78) u93 93),Z7830,Z1519⟩,⟨(R Z2423 u15 15),(R Z5485 u91 91),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3323,Z6052,Z3323,Z3323⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),(R Z4364 u91 91),Z7105,(R u95 (R u79 Z739 79) 95)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5193 u87 87) u91 91),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2662,(R Z5574 u93 93),Z2662,Z2662⟩,⟨Z3540,Z6298,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R Z6556 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4570 u106 106),Z7399,(R u68 Z1006 68)⟩,⟨(R u57 Z2089 57),(R Z5322 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z5753 u106 106),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u79 Z322 79),(R Z3988 u78 78),Z6781,(R u79 Z322 79)⟩,⟨Z1330,Z4722,Z7578,Z1330⟩,⟨Z2276,(R Z5411 u127 127),Z2276,Z2276⟩,⟨Z3062,(R Z5846 u127 127),Z3062,Z3062⟩⟩,⟨⟨(R u4 Z555 4),(R Z4257 u93 93),Z6949,(R u4 Z555 4)⟩,⟨(R u65 Z1689 65),(R Z4846 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2464 64),(R (R Z5507 u91 91) u127 127),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3375,Z6092,Z3375,Z3375⟩⟩,⟨⟨Z773,(R Z4392 u93 93),(R Z7154 u46 46),Z773⟩,⟨(R u53 Z1891 53),(R (R Z5215 u87 87) u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 Z2703 120),(R Z5664 u106 106),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3574,Z6342,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3800,(R Z6674 u46 46),(R u4 Z154 4)⟩,⟨(R u22 Z1090 22),Z4598,Z7431,(R u22 Z1090 22)⟩,⟨Z2160,(R Z5353 u106 106),Z2160,Z2160⟩,⟨(R u121 Z2933 121),(R (R Z5773 u106 106) u127 127),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4017 u78 78),Z6810,(R u68 Z377 68)⟩,⟨Z1396,(R (R Z4776 u78 78) u87 87),Z7660,Z1396⟩,⟨Z2322,(R (R Z5444 u91 91) u106 106),Z2322,Z2322⟩,⟨(R Z3104 u128 128),Z5954,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4290,Z7038,(R u68 Z592 68)⟩,⟨(R Z1760 u106 106),(R (R Z4863 u78 78) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5536 u93 93),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3427,Z6160,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4420 u93 93) u127 127),Z7212,(R u65 Z845 65)⟩,⟨(R Z1947 u40 40),(R (R Z5248 u87 87) u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u53 Z2732 53),Z5687,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3596,Z6404,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3859,Z6721,(R u68 Z170 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z4637,Z7472,(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2217,(R Z5372 u127 127),Z2217,Z2217⟩,⟨(R u57 Z2949 57),Z5796,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4046 u78 78) u127 127),Z6858,(R u65 Z428 65)⟩,⟨(R u96 Z1439 96),(R Z4794 u78 78),Z7730,(R u96 Z1439 96)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z5464 u91 91) u106 106),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3208 u128 128),Z6002,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z658,(R Z4333 u91 91),Z7070,Z658⟩,⟨Z1802,(R (R Z4882 u78 78) u127 127),Z1802,Z1802⟩,⟨Z2607,(R Z5554 u93 93),Z2607,Z2607⟩,⟨Z3489,(R Z6220 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R Z911 u86 86),Z4504,Z7284,(R Z911 u86 86)⟩,⟨Z1992,(R (R Z5274 u87 87) u106 106),Z1992,Z1992⟩,⟨(R u117 Z2751 117),(R Z5709 u106 106),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3675,Z6452,Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37736 ok37736)
