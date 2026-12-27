import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s27269 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375437) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 1080958476085461020) (lf 15503532199) (lf 15503532199)) (node (lf 13893198019) (lf 8265123247394833252438) (lf 13893198019) (lf 13893198019)) (node (lf 811051) (lf 6936696432321592819738) (lf 811051) (lf 811051))) (node (node (lf 1384601) (lf 3375485) (lf 1384601) (lf 1384601)) (node (lf 103915460010125) (lf 1135033558256893980) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858317001) (lf 1130511268005314572) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129454063665) (lf 14765391920) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812111379) (lf 12482723845) (lf 1812111379) (lf 1812111379)) (node (lf 16577405079) (lf 9150620984139798331438) (lf 16577405079) (lf 16577405079)) (node (lf 8120901705) (lf 1022435875017654328) (lf 8120901705) (lf 8120901705)) (lf 2089207)) (node (node (lf 120409073868939) (lf 1135020364721520718) (lf 120409073868939) (lf 120409073868939)) (node (lf 6778626117) (lf 139654620758136) (lf 6778626117) (lf 6778626117)) (node (lf 1892579) (lf 118756651761676) (lf 1892579) (lf 1892579)) (lf 3244301))) (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 16643981340) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301387) (lf 9372026971011221946454) (lf 121510062301387) (lf 121510062301387)) (node (lf 1663147) (lf 103364830920736) (lf 1663147) (lf 1663147))) (node (node (lf 13624369291) (lf 131950455947269) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 126455380754476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8855446076609906966728) (lf 1022413882368851988) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 958515) (lf 118759872987196) (lf 958515) (lf 958515))) (node (node (lf 83572884127876) (lf 15301640197) (lf 83572884127876) (lf 83572884127876)) (node (lf 16711622809) (lf 117661435084876) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 15235416144) (lf 1794139) (lf 1794139)) (lf 1121531563521802424)) (node (node (lf 10805797007) (lf 1080981567373705302) (lf 10805797007) (lf 10805797007)) (node (lf 98531217821732469624815622) (lf 8855419042361449857082) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 103363622961166) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326231))) (node (node (node (lf 1613957) (lf 3391845) (lf 1613957) (lf 1613957)) (node (lf 3959775267) (lf 1080976068271767580) (lf 3959775267) (lf 3959775267)) (node (lf 1695823) (lf 9372063002007264231514) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 103365099356196) (lf 16175177901) (lf 16175177901))) (node (node (lf 9961593089371192508422) (lf 123154362794012) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62125695688749) (lf 113261375242286) (lf 62125695688749) (lf 62125695688749)) (node (lf 981902380672499858) (lf 1022408385615937568) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023635) (lf 1044956073117417542) (lf 2023635) (lf 2023635))) (node (node (lf 1761431) (lf 927843786745823290) (lf 1761431) (lf 1761431)) (node (lf 1126002723126591642) (lf 125358687682646) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232520908) (lf 7231790286609372577804) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 1711436586065756220)) (node (node (lf 1319057) (lf 1117012563281772634) (lf 1319057) (lf 1319057)) (node (lf 5436416071) (lf 9298122895628379537484) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 720657308400746516) (lf 66527500755045) (lf 66527500755045)) (lf 3211559))) (node (node (node (lf 204817) (lf 3408241) (lf 204817) (lf 204817)) (node (lf 33538393350157) (lf 1135024762163740700) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071971074416656526) (lf 9372026979807314968678) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523735087) (lf 7674674293757002055728) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288604689) (lf 1026915279751708677) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 9371873826633658515502) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748119) (lf 15235055652) (lf 119311441748119) (lf 119311441748119)) (lf 16980582645)) (node (node (lf 10805780629) (lf 1144026463994478597) (lf 10805780629) (lf 10805780629)) (node (lf 103366442483872) (lf 136354475212896) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510288929) (lf 90169349013516) (lf 6510288929) (lf 6510288929)) (lf 140204511772910)) (node (node (lf 95119098552483) (lf 1144039658738401380) (lf 95119098552483) (lf 95119098552483)) (node (lf 14564335817) (lf 8486484171881704013902) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388489) (lf 107762072190996) (lf 132506789388489) (lf 132506789388489)) (lf 3277113)))) (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 15503581351) (lf 11677319196) (lf 15503581351) (lf 15503581351)) (node (lf 14698504331) (lf 9298140915524447191126) (lf 14698504331) (lf 14698504331)) (node (lf 1941731) (lf 990895282449776666) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 1144046255204073500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085573321) (lf 1044959917515800588) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191877809) (lf 12348538936) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 13691314252) (lf 10134659219) (lf 10134659219)) (node (lf 135252279705766) (lf 9372080992216517935150) (lf 135252279705766) (lf 135252279705766)) (node (lf 136904298930391) (lf 1022435875286089788) (lf 136904298930391) (lf 136904298930391)) (lf 2039929)) (node (node (lf 33537319477275) (lf 981902375437156438) (lf 33537319477275) (lf 33537319477275)) (node (lf 125907840344261) (lf 7896134307331279798330) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 81373390077966) (lf 57731139018789) (lf 57731139018789)) (lf 3244303))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 927843783054671900) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 8855446081551400173658) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389533805) (lf 107762877497376) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000833945388945089052676) (lf 139647037456389) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524510351) (lf 7896044227642150830124) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855446076609906933904) (lf 1022405086409916438) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1007667) (lf 972891874627551294) (lf 1007667) (lf 1007667))) (node (node (lf 1237015) (lf 15435874309) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 139651667968076) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126020867820241098) (lf 14496325720) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 2056315)) (node (node (lf 87971266216078) (lf 1135024762768031830) (lf 87971266216078) (lf 87971266216078)) (node (lf 127007486189767) (lf 9371954898024021098554) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563297027211302) (lf 108861181181966) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440925))) (node (node (node (lf 581639) (lf 3359079) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 981897974504865820) (lf 12550774955) (lf 12550774955)) (node (lf 5436465167) (lf 8855473106447699329120) (lf 5436465167) (lf 5436465167)) (node (lf 16980484301) (lf 118758262374436) (lf 16980484301) (lf 16980484301))) (node (node (lf 11745222795) (lf 138547391594524) (lf 11745222795) (lf 11745222795)) (node (lf 11215841098488869093392) (lf 131953073193006) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531272257321074708) (lf 1022424878290599968) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 2056371) (lf 14765654096) (lf 2056371) (lf 2056371))) (node (node (lf 3825410071) (lf 1116994971095728186) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860061) (lf 138552827412566) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510305359) (lf 5903651734897633214476) (lf 6510305359) (lf 6510305359)) (lf 139104127525053)) (node (node (lf 15100813457) (lf 1144034161180262490) (lf 15100813457) (lf 15100813457)) (node (lf 5973286981) (lf 9298239989218691383372) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 990882087907393556) (lf 66528037642341) (lf 66528037642341)) (lf 3391789))) (node (node (node (lf 79791760605869320014184452) (lf 3539313) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 1135026961187029020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412365) (lf 9298276037806919712880) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 103365904662576) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715087) (lf 1144008871808172037) (lf 10805715087) (lf 10805715087)) (node (lf 8855234388183685070992) (lf 8855401021365870575662) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804116066455) (lf 15235072038) (lf 135804116066455) (lf 135804116066455)) (lf 8523817079)) (node (node (lf 14563942553) (lf 963883575726948359) (lf 14563942553) (lf 14563942553)) (node (lf 12349472928) (lf 131956697071716) (lf 12349472928) (lf 12349472928)) (node (lf 123709890961617) (lf 96766418878476) (lf 123709890961617) (lf 123709890961617)) (lf 3293443)) (node (node (lf 8412490009117514285188) (lf 1144040758115811430) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 9371927887421373104206) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 14765162516) (lf 136905372803273) (lf 136905372803273)) (lf 3473723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 13690830876) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 9371954913417183887446) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958115) (lf 14765211674) (lf 1958115) (lf 1958115))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 95669054717996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178595473) (lf 1022413881966198798) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919587504) (lf 14765457464) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403111059) (lf 14362402902) (lf 10403111059) (lf 10403111059)) (node (lf 135251876954262) (lf 123157785346106) (lf 135251876954262) (lf 135251876954262)) (node (lf 136904298930377) (lf 16845865020) (lf 136904298930377) (lf 136904298930377)) (lf 13872496543863466033208)) (node (node (lf 18143888187405) (lf 1008923973335646294) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878448541828) (lf 9371873833230728282170) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076771388835266596) (lf 87970459942926) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227925))) (node (node (node (lf 1089541) (lf 3473755) (lf 1089541) (lf 1089541)) (node (lf 12416589993) (lf 1080966172666970140) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 9150612001129799385178) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 118757993938976) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552868493) (lf 229383) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384938639) (lf 8855401020266358947884) (lf 131403384938639) (lf 131403384938639)) (node (lf 745555) (lf 124809334931478) (lf 745555) (lf 745555)) (node (lf 111830139851395718072385586) (lf 7674737355146901635140) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1252047976952643590) (lf 16644087928) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 94905178115550791936065562) (lf 125358150811726) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020317460381850) (lf 15571116136) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1007675)) (node (node (lf 10335993998) (lf 1144031961552699399) (lf 10335993998) (lf 10335993998)) (node (lf 127008023109831) (lf 9372062984415078187066) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 127552879132686) (lf 131407143297191) (lf 131407143297191)) (lf 3178785))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (node (lf 11745452171) (lf 1135020364117164060) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967751) (lf 9372063005305799114848) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 990888686185218086) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 11543085061) (lf 1187857) (lf 1187857)) (node (lf 11879702697) (lf 7600896323561772761134) (lf 11879702697) (lf 11879702697)) (node (lf 1531287650886516756) (lf 1022435873407041568) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 9224480056518695862450) (lf 15571058792) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893717) (lf 927853682350473292) (lf 5972893717) (lf 5972893717)) (node (lf 139100906021037) (lf 126458467762266) (lf 139100906021037) (lf 139100906021037)) (node (lf 8523620431) (lf 84671790792716) (lf 8523620431) (lf 8523620431)) (lf 1139548160517701820)) (node (node (lf 12013838499) (lf 1144037459580928096) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 8412679181188222074958) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404901) (lf 96766955749396) (lf 132506789404901) (lf 132506789404901)) (lf 3522861))) (node (node (node (lf 1646727) (lf 3252619) (lf 1646727) (lf 1646727)) (node (lf 103915460059301) (lf 1144037459110920220) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434513) (lf 1022398488668962828) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 7305793455477668479024) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456909) (lf 927837189676056622) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 8265123225404600696878) (lf 1532083) (lf 1532083)) (node (lf 9076770979996205891734) (lf 1022425978875985968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523800663)) (node (node (lf 10404224881745549475850) (lf 1008919575154917454) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 13356277955) (lf 131956831289446) (lf 13356277955) (lf 13356277955)) (node (lf 123709823844560) (lf 972854491232059404) (lf 123709823844560) (lf 123709823844560)) (lf 3383707)) (node (node (lf 1368103) (lf 1135043453861691397) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 8855473096552094679118) (lf 6107553867) (lf 6107553867)) (node (lf 8855486620552901755048) (lf 990895282181341206) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 15033171996) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386380) (lf 9298194958719975735382) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859787) (lf 96767761055776) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 113258757996549) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 117659287601196) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556881) (lf 15234875406) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085497268139327664) (lf 108864268189756) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7748434236364146507923) (lf 14630838362) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515689) (lf 136351925076026) (lf 1515689) (lf 1515689)) (node (lf 1117015867454570648) (lf 15235334214) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 136905641107641)) (node (node (lf 10478020867438799962124) (lf 1035945570965700694) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 56630687899719) (lf 9150548933142830039098) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229124) (lf 7674638246268285353998) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211543))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 927853678659469340) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 9298194960918998990938) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 6789194542823244169252) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 112159246352412) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071953480082866318) (lf 8855446056262632734764) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14430134467) (lf 1022420479841370138) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 118760409858116) (lf 2007251) (lf 2007251))) (node (node (lf 14429659287) (lf 17046683653) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450858) (lf 138552290541646) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103322218701) (lf 5903624713299868942348) (lf 139103322218701) (lf 139103322218701)) (lf 2056379)) (node (node (lf 1297089471455625232) (lf 1035947769988956250) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8486466157489772093574) (lf 8043744298613848326220) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076843046387410583718) (lf 693635710636474388) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326241))) (node (node (node (lf 139269) (lf 3506539) (lf 139269) (lf 139269)) (node (lf 1417261) (lf 1026938369496236060) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 9298240002412830916708) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735143) (lf 101166210285606) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 927836090164428844) (lf 5435957263) (lf 5435957263)) (node (lf 132503030849681) (lf 8043699246124900122670) (lf 132503030849681) (lf 132503030849681)) (node (lf 48934106488855) (lf 1022413883442593828) (lf 48934106488855) (lf 48934106488855)) (lf 991349)) (node (node (lf 10268893333) (lf 1026932874152804428) (lf 10268893333) (lf 10268893333)) (node (lf 12685090993) (lf 139652607492186) (lf 12685090993) (lf 12685090993)) (node (lf 8523538511) (lf 7674566187574735667212) (lf 8523538511) (lf 8523538511)) (lf 140204511772910)) (node (node (lf 55528357437477) (lf 1117018059967332357) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638012103) (lf 9298122896727891165262) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404841) (lf 103364025614356) (lf 132506789404841) (lf 132506789404841)) (lf 3309873))) (node (node (node (lf 1646725) (lf 3449251) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 1135032458745249820) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 1022407284762116108) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762097385646) (lf 108863462883376) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14027202705) (lf 1035923578652311559) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 9150566940944269787182) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 11811971120) (lf 6510288983) (lf 6510288983)) (lf 16712130775)) (node (node (lf 12550627467) (lf 1080977169192976462) (lf 12550627467) (lf 12550627467)) (node (lf 14161600707) (lf 136355548954736) (lf 14161600707) (lf 14161600707)) (node (lf 123709555343520) (lf 990899679556829196) (lf 123709555343520) (lf 123709555343520)) (lf 3260681)) (node (node (lf 10847144907794660253702) (lf 1144052852743716988) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13893214411) (lf 9372026966613175435342) (lf 13893214411) (lf 13893214411)) (node (lf 893003) (lf 114359276273686) (lf 893003) (lf 893003)) (lf 3227975))))) (node (node (node (node (node (lf 548869) (lf 3391821) (lf 548869) (lf 548869)) (node (lf 11745419427) (lf 1116987273641295900) (lf 11745419427) (lf 11745419427)) (node (lf 14698537163) (lf 8486484176279750525014) (lf 14698537163) (lf 14698537163)) (node (lf 614443) (lf 720660606935629850) (lf 614443) (lf 614443))) (node (node (lf 1646745) (lf 3391869) (lf 1646745) (lf 1646745)) (node (lf 130304812884133) (lf 1144040757645852700) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085573325) (lf 1022425976460066828) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510992464) (lf 127555160834096) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422724115) (lf 12483338298) (lf 3422724115) (lf 3422724115)) (node (lf 12013854871) (lf 9298194936729743179822) (lf 12013854871) (lf 12013854871)) (node (lf 8120901657) (lf 15235219512) (lf 8120901657) (lf 8120901657)) (lf 16577781975)) (node (node (lf 981886983751221386) (lf 1144027563506122757) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97926681079912863791333380) (lf 139654889193596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 1044956069225103372) (lf 1859779) (lf 1859779)) (lf 3260685))) (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 16912449564) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082829) (lf 9298276023513268551766) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 10737926176) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 42333143965709) (lf 136348502523909) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957880799342247591950) (lf 131952938975276) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8265082710607389065360) (lf 1022420479438716948) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974947) (lf 1044956072446328892) (lf 974947) (lf 974947))) (node (node (lf 83572884127876) (lf 15301910628) (lf 83572884127876) (lf 83572884127876)) (node (lf 16711622825) (lf 119860458373196) (lf 16711622825) (lf 16711622825)) (node (lf 12765696388194831515674) (lf 16846028880) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 9187586568371679461560)) (node (node (lf 10805764239) (lf 1117010363385823237) (lf 10805764239) (lf 10805764239)) (node (lf 98531217821735768226848774) (lf 9150566947541339553850) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273252903) (lf 120955809021966) (lf 57731273252903) (lf 57731273252903)) (lf 3195163))) (node (node (node (lf 122887) (lf 3424613) (lf 122887) (lf 122887)) (node (lf 3959775243) (lf 1135019264605519900) (lf 3959775243) (lf 3959775243)) (node (lf 44535523139655) (lf 9372081016405773746266) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484325) (lf 11006361636) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961593105863934074886) (lf 125353386082332) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 62125695688745) (lf 117659421818926) (lf 62125695688745) (lf 62125695688745)) (node (lf 5973368901) (lf 1022413883174158368) (lf 5973368901) (lf 5973368901)) (node (lf 2023603) (lf 14765572166) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 963872583764852794) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 126458199326806) (lf 1548349) (lf 1548349)) (node (lf 138553297944780) (lf 990873291277369356) (lf 138553297944780) (lf 138553297944780)) (lf 14020088513050675347516)) (node (node (lf 15100813457) (lf 1135026961187028997) (lf 15100813457) (lf 15100813457)) (node (lf 5973286983) (lf 9371909871923351961676) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642343) (lf 990879888884105236) (lf 66528037642343) (lf 66528037642343)) (lf 3260711))) (node (node (node (lf 335889) (lf 3441009) (lf 335889) (lf 335889)) (node (lf 33538124849165) (lf 1144031961552699420) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071971074416623758) (lf 9298276032309361573990) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7449731119) (lf 8560118009296671146032) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436088337) (lf 1035922481221517356) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 8043744282121173909550) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441649815) (lf 16845668388) (lf 119311441649815) (lf 119311441649815)) (lf 16712114405)) (node (node (lf 12416393365) (lf 1144026464464650316) (lf 12416393365) (lf 12416393365)) (node (lf 12617973936) (lf 138553498501216) (lf 12617973936) (lf 12617973936)) (node (lf 6510223393) (lf 91268860657676) (lf 6510223393) (lf 6510223393)) (lf 3195139)) (node (node (lf 125905692565667) (lf 1080990363332509798) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 8855419053356566134862) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388457) (lf 108861583835156) (lf 132506789388457) (lf 132506789388457)) (lf 3309881)))) (node (node (node (node (lf 548875) (lf 3178833) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 963865983540641820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 9371927891819419615318) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 103364428267546) (lf 2056429) (lf 2056429))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 1135043453861691420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178595529) (lf 15234859020) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057660081) (lf 107764488110136) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403094675) (lf 13825515598) (lf 10403094675) (lf 10403094675)) (node (lf 135252279705750) (lf 113262180548666) (lf 135252279705750) (lf 135252279705750)) (node (lf 123709622509721) (lf 120958896332860) (lf 123709622509721) (lf 123709622509721)) (lf 66527500640313)) (node (node (lf 15944730714125) (lf 981902375571374166) (lf 15944730714125) (lf 15944730714125)) (node (lf 918844288368394372) (lf 8043708259921224646714) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280644) (lf 82472901722126) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260687))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 963872580610506780) (lf 11879653541) (lf 11879653541)) (node (lf 130306960662733) (lf 9298167939321234718810) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194637) (lf 8560181050895361425440) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017446539126980612) (lf 94566925828124) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 9371783753541599313964) (lf 97318524477583) (lf 97318524477583)) (node (lf 8855446076609772716176) (lf 1022413882503069718) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 811091) (lf 14496235582) (lf 811091) (lf 811091))) (node (node (lf 1252013892092182534) (lf 16107044869) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 34638576115739) (lf 117661569302606) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126020867820241050) (lf 15235481688) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1024123)) (node (node (lf 10738679958) (lf 1135024762902249558) (lf 10738679958) (lf 10738679958)) (node (lf 118211393151171) (lf 9298239979323086733370) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407277777095) (lf 114358739402766) (lf 131407277777095) (lf 131407277777095)) (lf 3473693))) (node (node (node (lf 1171591) (lf 3408231) (lf 1171591) (lf 1171591)) (node (lf 11611234443) (lf 1008919572671741980) (lf 11611234443) (lf 11611234443)) (node (lf 5302214727) (lf 9298194964217533874272) (lf 5302214727) (lf 5302214727)) (node (lf 16980484269) (lf 14765293604) (lf 16980484269) (lf 16980484269))) (node (node (lf 13892706443) (lf 139646432673797) (lf 13892706443) (lf 13892706443)) (node (lf 11216124826914660876304) (lf 136351119769646) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1531287650886631444) (lf 891800693793931296) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 1859795) (lf 127557308317776) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 1135009369605242938) (lf 5972893719) (lf 5972893719)) (node (lf 68723570745373) (lf 139652339056726) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523620443) (lf 6936669403027247153164) (lf 8523620443) (lf 8523620443)) (lf 1139548161054703836)) (node (node (lf 2617548835) (lf 1080987064931844192) (lf 2617548835) (lf 2617548835)) (node (lf 7047028805) (lf 9372081008709192351820) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227497) (lf 90169885884436) (lf 62129454227497) (lf 62129454227497)) (lf 3440941))) (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 1144034160575987740) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434573) (lf 9372081028500401651824) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194287) (lf 891809487940730928) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456911) (lf 1144008872278605868) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 9150548926545760272430) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068102) (lf 1022418282294476848) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 8121147495)) (node (node (lf 14564139161) (lf 981897974504865797) (lf 14564139161) (lf 14564139161)) (node (lf 103366442483872) (lf 136354743648356) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890961569) (lf 828739301411323916) (lf 123709890961569) (lf 123709890961569)) (lf 3326211)) (node (node (lf 1026913085091496068) (lf 1135039055815114757) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 8486511193479468286030) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803241) (lf 127553281785876) (lf 136905372803241) (lf 136905372803241)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 13825064988) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531386436) (lf 8486529212276024311894) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056431) (lf 127553684439066) (lf 2056431) (lf 2056431))) (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 102266124582956) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 1022425976594284558) (lf 123709085556937) (lf 123709085556937)) (node (lf 8892402629997261095088) (lf 127555697705016) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161207443) (lf 14630469637) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 125356808634426) (lf 1515577) (lf 1515577)) (node (lf 136904298930329) (lf 15235317828) (lf 136904298930329) (lf 136904298930329)) (lf 113643491687329514818043960)) (node (node (lf 33537319477269) (lf 1026938369496236037) (lf 33537319477269) (lf 33537319477269)) (node (lf 1026932878649892996) (lf 8043744288718243676218) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134705812644037) (lf 90169483231246) (lf 134705812644037) (lf 134705812644037)) (lf 3277077))) (node (node (node (lf 106501) (lf 3490139) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 1116994970222805020) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629901) (lf 9371972930014716657754) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693613) (lf 14765260832) (lf 7315693613) (lf 7315693613))) (node (node (lf 774698310208405636) (lf 1105948) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 792729753094504590) (lf 9150548925446248644652) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 680003) (lf 15234940950) (lf 680003) (lf 680003)) (node (lf 2023669) (lf 108864805060676) (lf 2023669) (lf 2023669))) (node (node (lf 118207768879251) (lf 16643981319) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124557991190806554) (lf 126457662455886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890977997) (lf 5903597691702104670220) (lf 123709890977997) (lf 123709890977997)) (lf 2072827)) (node (node (lf 1318945) (lf 1008926172224684122) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 7896134317226884448332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 82473304375316) (lf 135805189808295) (lf 135805189808295)) (lf 3211553))) (node (node (node (lf 139271) (lf 3391851) (lf 139271) (lf 139271)) (node (lf 12550758563) (lf 1144027563506122780) (lf 12550758563) (lf 12550758563)) (node (lf 114912858267791) (lf 9150621013826612281444) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 8560081975002093977638) (lf 8523751535) (lf 8523751535))) (node (node (lf 1140973581) (lf 11543814188) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849705) (lf 7896044228741662457902) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 124809335013408) (lf 1761367) (lf 1761367)) (lf 2007157)) (node (node (lf 3825475609) (lf 963882479369502796) (lf 3825475609) (lf 3825475609)) (node (lf 16980091053) (lf 131956025983066) (lf 16980091053) (lf 16980091053)) (node (lf 6107619407) (lf 6493974566855176880140) (lf 6107619407) (lf 6107619407)) (lf 9335178535360133824700)) (node (node (lf 11476983971) (lf 1035953267547095140) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 8486466157483194499150) (lf 13490512069) (lf 13490512069)) (node (lf 136904835916005) (lf 990893083023835156) (lf 136904835916005) (lf 136904835916005)) (lf 3408175))) (node (node (node (lf 1187973) (lf 3375481) (lf 1187973) (lf 1187973)) (node (lf 95119232770189) (lf 1035953265466703900) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 1022399588180606988) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718415) (lf 8560172052492199690288) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940557) (lf 963865986829303854) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 8412697177994545545262) (lf 1466531) (lf 1466531)) (node (lf 1108004270018969750) (lf 1022431476434206768) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 7986798679)) (node (node (lf 10404368996933625331722) (lf 1026933973664432206) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 13624713411) (lf 136354877866086) (lf 13624713411) (lf 13624713411)) (node (lf 1013430876934635680) (lf 9395748876) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3178761)) (node (node (lf 10846892702916925472774) (lf 1144050653250650117) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5302214667) (lf 9150621001731984375886) (lf 5302214667) (lf 5302214667)) (node (lf 9150634525732254580904) (lf 103364159832086) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 15301640220) (lf 7046766629) (lf 7046766629)) (node (lf 12249124496039062568972) (lf 9371981935014948159574) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859755) (lf 101165807632416) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 117656804573189) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 119858310889516) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178579089) (lf 16845488142) (lf 132505178579089) (lf 132505178579089)) (node (lf 974965) (lf 7969930291925018607676) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 15033171973) (lf 1220629) (lf 1220629)) (node (lf 1515673) (lf 138550948364346) (lf 1515673) (lf 1515673)) (node (lf 1117012018962432152) (lf 16845946950) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 136904835801273)) (node (node (lf 10478020865789331144716) (lf 1035945571099918422) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 56630687948871) (lf 9298122885732774887482) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229092) (lf 990888684574605326) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227927))) (node (node (node (lf 1155205) (lf 3408225) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 963882476215304220) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 9298239996915272777818) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177957) (lf 8560081973902582349860) (lf 16175177957) (lf 16175177957))) (node (node (lf 918828891648401540) (lf 119855693643804) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071953480082833550) (lf 9150620983040286703660) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430134419) (lf 1022435873004388378) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 14765555780) (lf 2007219) (lf 2007219))) (node (node (lf 1237139) (lf 17046741118) (lf 1237139) (lf 1237139)) (node (lf 1126003273486450842) (lf 139651802185806) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135030266232520908) (lf 6051198665889813790732) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 2072701)) (node (node (lf 10625756950164750401552) (lf 1080983764853276677) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466157489704943750) (lf 8265105227498765598796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 990876590349172756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178789))) (node (node (node (lf 204805) (lf 3539307) (lf 204805) (lf 204805)) (node (lf 24741897609229) (lf 1035945568885194780) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071971074416656582) (lf 9298276031209849946212) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7449927759) (lf 103365233573926) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 963864887183458348) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 8486421103894734667822) (lf 11879686313) (lf 11879686313)) (node (lf 5839052823) (lf 1022420480512458788) (lf 5839052823) (lf 5839052823)) (lf 8389566565)) (node (node (lf 10805780631) (lf 1117004865827602437) (lf 10805780631) (lf 10805780631)) (node (lf 12685090977) (lf 125359358771296) (lf 12685090977) (lf 12685090977)) (node (lf 1576312652178309198) (lf 990879888347234316) (lf 1576312652178309198) (lf 1576312652178309198)) (lf 140204511772910)) (node (node (lf 10773096719422698307588) (lf 1135032458745249797) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027399365) (lf 9371909873022863589454) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915977) (lf 882786895388983316) (lf 136904835915977) (lf 136904835915977)) (lf 3326257))) (node (node (node (lf 1253521) (lf 3473785) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 1144039658134208540) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 1022408384273760268) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 990906279042613296) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252850316) (lf 1116988373152940037) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416606375) (lf 9371927869829187059758) (lf 12416606375) (lf 12416606375)) (node (lf 8120901719) (lf 15235153968) (lf 8120901719) (lf 8120901719)) (lf 2040055)) (node (node (lf 14698111115) (lf 1117005965339246597) (lf 14698111115) (lf 14698111115)) (node (lf 8338874188302428700867) (lf 138554572243056) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 107761535320076) (lf 827491) (lf 827491)) (lf 3293449)) (node (node (lf 11342766243) (lf 11543085084) (lf 11342766243) (lf 11342766243)) (node (lf 13758980291) (lf 9298276019115222040654) (lf 13758980291) (lf 13758980291)) (node (lf 892971) (lf 118757322850326) (lf 892971) (lf 892971)) (lf 3260743))))) (node (node (node (node (node (lf 90119) (lf 3440973) (lf 90119) (lf 90119)) (node (lf 127005338427555) (lf 1135001672419213340) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893197963) (lf 8855419057754612645974) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 87971265249306) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646761) (lf 3416479) (lf 1646761) (lf 1646761)) (node (lf 130304812884109) (lf 1117024657037197340) (lf 130304812884109) (lf 130304812884109)) (node (lf 132505178595533) (lf 1022431474018287628) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992432) (lf 990895284463042616) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5570207763) (lf 13690830853) (lf 5570207763) (lf 5570207763)) (node (lf 16577257623) (lf 9298239972726016966702) (lf 16577257623) (lf 16577257623)) (node (lf 103972048137830297584074776) (lf 1022425979681292348) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2023655)) (node (node (lf 18143888236565) (lf 1144027563976278094) (lf 18143888236565) (lf 18143888236565)) (node (lf 112713432342723) (lf 7896125300132025040954) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859747) (lf 14765096972) (lf 1859747) (lf 1859747)) (lf 3162383))) (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 17046683676) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849485) (lf 9372062999808240975958) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 7305793446681575456800) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 136348368306183) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 138550008840236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8855378520966094717072) (lf 15234924564) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974931) (lf 14765490236) (lf 974931) (lf 974931))) (node (node (lf 10000416900) (lf 15301640199) (lf 10000416900) (lf 10000416900)) (node (lf 16711622809) (lf 123158993305676) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439131) (lf 124809335472216) (lf 121510733439131) (lf 121510733439131)) (lf 1121531562716496056)) (node (node (lf 10403111055) (lf 1117010364392734806) (lf 10403111055) (lf 10403111055)) (node (lf 113812943986883) (lf 9371927876426256826426) (lf 113812943986883) (lf 113812943986883)) (node (lf 108203214782563847118798918) (lf 107761669537806) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277083))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 1144026463994478620) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 8486529217773582450784) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 107763145932836) (lf 15906676941) (lf 15906676941))) (node (node (lf 11745239183) (lf 126452763508764) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688721) (lf 119858445107246) (lf 62125695688721) (lf 62125695688721)) (node (lf 5973254165) (lf 1022418281220735008) (lf 5973254165) (lf 5973254165)) (node (lf 2056419) (lf 127556637229126) (lf 2056419) (lf 2056419))) (node (node (lf 1677910037) (lf 963872583899070522) (lf 1677910037) (lf 1677910037)) (node (lf 33539064438813) (lf 131955757547606) (lf 33539064438813) (lf 33539064438813)) (node (lf 138553499295948) (lf 81373255860236) (lf 138553499295948) (lf 138553499295948)) (lf 1711436585663037500)) (node (node (lf 1843361) (lf 1135026961791287386) (lf 1843361) (lf 1843361)) (node (lf 7047028807) (lf 9371927886321861476428) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243913) (lf 87970862596116) (lf 62129454243913) (lf 62129454243913)) (lf 3309863))) (node (node (node (lf 598033) (lf 3457393) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651620) (lf 1008926169741606940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071970524325265550) (lf 9372063008604333998182) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194343) (lf 101166881374256) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219409) (lf 1116987273641295877) (lf 5436219409) (lf 5436219409)) (node (lf 16174686377) (lf 8265105211006091182126) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415255) (lf 1022420480646676518) (lf 135804250415255) (lf 135804250415255)) (lf 16980549861)) (node (node (lf 14563877013) (lf 963883575726948357) (lf 14563877013) (lf 14563877013)) (node (lf 12617973920) (lf 139653010145376) (lf 12617973920) (lf 12617973920)) (node (lf 53332287299617) (lf 7674638245168773726220) (lf 53332287299617) (lf 53332287299617)) (lf 3227907)) (node (node (lf 125905692598437) (lf 1080990363466727526) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638143177) (lf 9150566958536455831630) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899593) (lf 114359142055956) (lf 136904835899593) (lf 136904835899593)) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 1135002771930857500) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 8486511197877514797142) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941707) (lf 114359544709146) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 3539325) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486540) (lf 1144050653250650140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353743) (lf 16845471756) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506789224625) (lf 108863999754296) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 14362001413) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675349635222) (lf 117660227125306) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136903762043081) (lf 1044959920737026108) (lf 136903762043081) (lf 136903762043081)) (lf 13872496543863466164312)) (node (node (lf 33537051025429) (lf 1008923973201428566) (lf 33537051025429) (lf 33537051025429)) (node (lf 8412634141899923931268) (lf 8265069188806141919290) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 6493974567954688507918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326223))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 981886979388424220) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301325) (lf 9371954915616207143002) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194605) (lf 108862389141536) (lf 7584194605) (lf 7584194605))) (node (node (lf 81000834017453136398098436) (lf 229381) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403519221903) (lf 9298077842039919706156) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 1022425977131155478) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 1802302) (lf 811059) (lf 811059))) (node (node (lf 10256777027746147745798) (lf 16107217008) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550665770) (lf 119860592590926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126020867820175514) (lf 1859804) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 1040507)) (node (node (lf 10738679950) (lf 1144031961552699397) (lf 10738679950) (lf 10738679950)) (node (lf 127007486173379) (lf 9372026955618059157562) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777063) (lf 118756785979406) (lf 131407277777063) (lf 131407277777063)) (lf 3490077))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 1080977167783411740) (lf 11745452195) (lf 11745452195)) (node (lf 5302181903) (lf 9298240000213807661152) (lf 5302181903) (lf 5302181903)) (node (lf 15906480301) (lf 127554355527716) (lf 15906480301) (lf 15906480301))) (node (node (lf 13892968591) (lf 139646903238684) (lf 13892968591) (lf 13892968591)) (node (lf 11879702701) (lf 138550143057966) (lf 11879702701) (lf 11879702701)) (node (lf 12544308436063285182484) (lf 1022425977802244128) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 1859763) (lf 14765719640) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 1144016568860000314) (lf 2214797333) (lf 2214797333)) (node (lf 12685107373) (lf 123159932829786) (lf 12685107373) (lf 12685107373)) (node (lf 6510272591) (lf 693631312589963276) (lf 6510272591) (lf 6510272591)) (lf 1139548161054703804)) (node (node (lf 11208532131) (lf 1117015860944044039) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 8043744299713359953998) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642313) (lf 91269397528596) (lf 66528037642313) (lf 66528037642313)) (lf 3457325))) (node (node (node (lf 1253511) (lf 3424627) (lf 1253511) (lf 1253511)) (node (lf 103915728511147) (lf 1026943867054456860) (lf 103915728511147) (lf 103915728511147)) (node (lf 62127843434569) (lf 9372081032898448162936) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718439) (lf 120958090723376) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940559) (lf 11678031918) (lf 14026940559) (lf 14026940559)) (node (lf 3959840803) (lf 9298122879135705120814) (lf 3959840803) (lf 3959840803)) (node (lf 972895731106496662) (lf 882802290632196144) (lf 972895731106496662) (lf 972895731106496662)) (lf 8121147479)) (node (node (lf 1269787) (lf 981897977390645326) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 138553766936676) (lf 1597507) (lf 1597507)) (node (lf 123709890896033) (lf 990895281510252556) (lf 123709890896033) (lf 123709890896033)) (lf 3416479)) (node (node (lf 1026915284114751620) (lf 1144046255204073477) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107537483) (lf 9371954909019137376334) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579048063176) (lf 87970996813846) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 14362001436) (lf 7046766631) (lf 7046766631)) (node (lf 12248998395249496195084) (lf 9298185951520720978006) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958091) (lf 90170691190816) (lf 1958091) (lf 1958091))) (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349415) (lf 112161729380396) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178579145) (lf 1022431474152505358) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919390896) (lf 12616974396) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013756563) (lf 14630821978) (lf 12013756563) (lf 12013756563)) (node (lf 171527639466008) (lf 126456320278586) (lf 171527639466008) (lf 171527639466008)) (node (lf 1117015867454570696) (lf 16845930564) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775456473)) (node (node (lf 33537319477261) (lf 1026938371710943318) (lf 33537319477261) (lf 33537319477261)) (node (lf 1630279) (lf 8265105217603160948794) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 990883187016384526) (lf 134705812644005) (lf 134705812644005)) (lf 3293461))) (node (node (node (lf 172037) (lf 3539291) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 1135009369000722460) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 8855473103149164445786) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501005) (lf 127554087092256) (lf 8389501005) (lf 8389501005))) (node (node (lf 918813498284261508) (lf 102263507337244) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071953480082866342) (lf 9298122878036193493036) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 679955) (lf 1022405086678351898) (lf 679955) (lf 679955)) (node (lf 2056437) (lf 990906280384790596) (lf 2056437) (lf 2056437))) (node (node (lf 1253527) (lf 16912449541) (lf 1253527) (lf 1253527)) (node (lf 103916399648923) (lf 131955220676686) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 6493893502061884063756) (lf 139103322218715) (lf 139103322218715)) (lf 2089211)) (node (node (lf 1297054836503805968) (lf 1026940568519524357) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8486430125394151096454) (lf 8043708269816829296716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 5903651739295679725588) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244321))) (node (node (node (lf 204807) (lf 3441003) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 981902372551442460) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 9298194966416557129828) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 96768163708966) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731791) (lf 11543830572) (lf 2214731791) (lf 2214731791)) (node (lf 11879702673) (lf 9371783754641110941742) (lf 11879702673) (lf 11879702673)) (node (lf 5973401671) (lf 1044959918857977888) (lf 5973401671) (lf 5973401671)) (lf 8389599349)) (node (node (lf 5972959257) (lf 981896877879017548) (lf 5972959257) (lf 5972959257)) (node (lf 138551150198956) (lf 136354072559706) (lf 138551150198956) (lf 138551150198956)) (node (lf 8523571287) (lf 6936696424625011425292) (lf 8523571287) (lf 8523571287)) (lf 2089087)) (node (node (lf 8338730055520019054755) (lf 1035953267681312868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 8855401038958056620110) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659657) (lf 101165002326036) (lf 128108608659657) (lf 128108608659657)) (lf 3457327))) (node (node (node (lf 1253509) (lf 3408249) (lf 1253509) (lf 1253509)) (node (lf 103915460059277) (lf 1080989262411497500) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192781) (lf 1022401787203895308) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718383) (lf 107763951239216) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879587985) (lf 981880385204600878) (lf 11879587985) (lf 11879587985)) (node (lf 1466515) (lf 8486484154289517969454) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 1022435874480783408) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114800375)) (node (node (lf 12550627475) (lf 1026933973798649934) (lf 12550627475) (lf 12550627475)) (node (lf 14161584323) (lf 138553901154406) (lf 14161584323) (lf 14161584323)) (node (lf 123709823844512) (lf 7305793435686459179020) (lf 123709823844512) (lf 123709823844512)) (lf 3211529)) (node (node (lf 88859811084653856798556166) (lf 1144050653720461432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107521091) (lf 9298194954321929224270) (lf 6107521091) (lf 6107521091)) (node (lf 9150666052579047833768) (lf 107762206408726) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 15435874332) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531337228) (lf 9150666042126304673878) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056395) (lf 7969840204539308245024) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 117656670355463) (lf 13624270987) (lf 13624270987)) (node (lf 34637770743847) (lf 123156845821996) (lf 34637770743847) (lf 34637770743847)) (node (lf 132506252353737) (lf 1022401787740766228) (lf 132506252353737) (lf 132506252353737)) (node (lf 958563) (lf 114361826410556) (lf 958563) (lf 958563))) (node (node (lf 1946361877) (lf 15033475168) (lf 1946361877) (lf 1946361877)) (node (lf 2039993) (lf 139650460008506) (lf 2039993) (lf 2039993)) (node (lf 9150593986187843141784) (lf 1044959922079203408) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1121531563521933528)) (node (node (lf 10478020867438799912972) (lf 1080981565829988357) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 98530627489893313900199942) (lf 9371909862027747311674) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8707908163813707907236) (lf 96766553096206) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277079))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 1008918473160097820) (lf 3959791659) (lf 3959791659)) (node (lf 8707854107422429315212) (lf 9372026973210245202010) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980517101) (lf 96768029491236) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 123154228576284) (lf 1171471) (lf 1171471)) (node (lf 1071952929991475342) (lf 9298194935630231552044) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14698569923) (lf 15234973722) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 127556503011396) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 17046683655) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486385306) (lf 119861129461846) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123160135155916) (lf 6936642381429482881036) (lf 123160135155916) (lf 123160135155916)) (lf 1711436586065756268)) (node (node (lf 1319065) (lf 1080983766262743130) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 8486466156383682871372) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 84672327663636) (lf 1908841) (lf 1908841)) (lf 3309861))) (node (node (node (lf 335877) (lf 3285391) (lf 335877) (lf 335877)) (node (lf 33538393350181) (lf 1080981565829988380) (lf 33538393350181) (lf 33538393350181)) (node (lf 936862535504150670) (lf 9372063007504822370404) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449927727) (lf 120957419634726) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 981879285692973100) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833321) (lf 7896134300734210031662) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511405016791359471638) (lf 1022424878559035428) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1024117)) (node (node (lf 12416393367) (lf 1135019264605519877) (lf 12416393367) (lf 12416393367)) (node (lf 12685025441) (lf 126458870415456) (lf 12685025441) (lf 12685025441)) (node (lf 1843297) (lf 87970325725196) (lf 1843297) (lf 1843297)) (lf 17114808566)) (node (node (lf 88255274378863047984037892) (lf 1144039658134208517) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 8265123242996786741326) (lf 14564270277) (lf 14564270277)) (node (lf 136904835915945) (lf 120956211675156) (lf 136904835915945) (lf 136904835915945)) (lf 3178809))) (node (node (node (lf 1384593) (lf 3187075) (lf 1384593) (lf 1384593)) (node (lf 130304812916909) (lf 1080990361923141660) (lf 130304812916909) (lf 130304812916909)) (node (lf 101553901350691461298454544) (lf 1022420478901846028) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856913489) (lf 114361021104176) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 1135002772535476270) (lf 1204243) (lf 1204243)) (node (lf 12416606359) (lf 8855446057362144362542) (lf 12416606359) (lf 12416606359)) (node (lf 66526963769431) (lf 11812167728) (lf 66526963769431) (lf 66526963769431)) (lf 17114783975)) (node (node (lf 14698373275) (lf 1117005966212005966) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 139654083887216) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 108861046964236) (lf 843875) (lf 843875)) (lf 3326217)) (node (node (lf 11745435815) (lf 918828887084204060) (lf 11745435815) (lf 11745435815)) (node (lf 14698520779) (lf 9372062995410194464846) (lf 14698520779) (lf 14698520779)) (node (lf 909411) (lf 14765178902) (lf 909411) (lf 909411)) (lf 3293511))))) (node (node (node (node (node (lf 155655) (lf 3457357) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 1144008871808172060) (lf 15503515811) (lf 15503515811)) (node (lf 14698504387) (lf 9150566962934502342742) (lf 14698504387) (lf 14698504387)) (node (lf 1958125) (lf 96767358402586) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 3441021) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 6936768500368374268044) (lf 1135039055815114780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858316945) (lf 1022435872064864268) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510795824) (lf 103366441533496) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812127763) (lf 13691297868) (lf 1812127763) (lf 1812127763)) (node (lf 101167016493206) (lf 9298276001523035996206) (lf 101167016493206) (lf 101167016493206)) (node (lf 123709622509769) (lf 1022431477239513148) (lf 123709622509769) (lf 123709622509769)) (lf 2023639)) (node (node (lf 18143888236557) (lf 1144027563506122759) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 9371864826031473524794) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 127552744914956) (lf 1876069) (lf 1876069)) (lf 3211535))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 918836583665713180) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301381) (lf 9372081014206750490710) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194661) (lf 8560172043696106668064) (lf 7584194661) (lf 7584194661))) (node (node (lf 80999653353768227677749252) (lf 138547525812229) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524510375) (lf 139649520484396) (lf 97318524510375) (lf 97318524510375)) (node (lf 8855446076609906966672) (lf 16845537300) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974899) (lf 127555966140476) (lf 974899) (lf 974899))) (node (node (lf 10201768068) (lf 15301927012) (lf 10201768068) (lf 10201768068)) (node (lf 34638710399003) (lf 131955086458956) (lf 34638710399003) (lf 34638710399003)) (node (lf 121510733373595) (lf 1044959922616074328) (lf 121510733373595) (lf 121510733373595)) (lf 1121530463204868280)) (node (node (lf 87971266216078) (lf 1135024762163740677) (lf 87971266216078) (lf 87971266216078)) (node (lf 118211393167559) (lf 8855446063959214129210) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798886) (lf 990900779202691086) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375389))) (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 963883575726948380) (lf 11611234467) (lf 11611234467)) (node (lf 44535523106831) (lf 8855464099248444571744) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676909) (lf 108862657576996) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892722831) (lf 136347495137285) (lf 13892722831) (lf 13892722831)) (node (lf 62125695672361) (lf 123156980039726) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531287650886631492) (lf 1022420480244023328) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 2056403) (lf 118761215164496) (lf 2056403) (lf 2056403))) (node (node (lf 2214797335) (lf 1116994970222804997) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860077) (lf 136353804124246) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510305367) (lf 82472767504396) (lf 6510305367) (lf 6510305367)) (lf 139104664395965)) (node (node (lf 15100813465) (lf 1144034161046044762) (lf 15100813465) (lf 15100813465)) (node (lf 5436416069) (lf 9298194953222417596492) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243881) (lf 7231862348601457147924) (lf 62129454243881) (lf 62129454243881)) (lf 3375405))) (node (node (node (lf 598057) (lf 3482023) (lf 598057) (lf 598057)) (node (lf 90673421184014633310388236) (lf 1117012562409111580) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1712209) (lf 9372081023002843512934) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 8560136023695180660784) (lf 17114734831) (lf 17114734831))) (node (node (lf 9731956877) (lf 1135001673023848492) (lf 9731956877) (lf 9731956877)) (node (lf 16174686353) (lf 8486466139891008454702) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 1022425978204897318) (lf 118211661586583) (lf 118211661586583)) (lf 138555110105316)) (node (node (lf 12416458905) (lf 963883578881130574) (lf 12416458905) (lf 12416458905)) (node (lf 12617908384) (lf 126459138850916) (lf 12617908384) (lf 12617908384)) (node (lf 1585320401054597152) (lf 8560081960708442816524) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260675)) (node (node (lf 774711505958748292) (lf 1135033558861054054) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8560262142083443769540) (lf 9298140911126400680014) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899561) (lf 118757188632596) (lf 136904835899561) (lf 136904835899561)) (lf 3391803)))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 12482723868) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 8855446079352376918102) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941675) (lf 118757591285786) (lf 1941675) (lf 1941675))) (node (node (lf 1812062219) (lf 3359103) (lf 1812062219) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 1144052852273938460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573265) (lf 1022405085873045518) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919587536) (lf 118759604551736) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161191059) (lf 14362386518) (lf 14161191059) (lf 14161191059)) (node (lf 135252279607446) (lf 119859250413626) (lf 135252279607446) (lf 135252279607446)) (node (lf 136903762043033) (lf 15235252284) (lf 136903762043033) (lf 136903762043033)) (lf 13872496543863466164280)) (node (node (lf 33537051025421) (lf 1008923970718318599) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026930679425286276) (lf 9150512904345811009594) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598382910851810972958756) (lf 7674566188674247294990) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3195157))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1026922976333217820) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 8855464095949909688410) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 114359947362336) (lf 8389501029) (lf 8389501029))) (node (node (lf 112711552835723) (lf 1089564) (lf 112711552835723) (lf 112711552835723)) (node (lf 96218744414351) (lf 8043744281021662281772) (lf 96218744414351) (lf 96218744414351)) (node (lf 712787) (lf 1022435872735952918) (lf 712787) (lf 712787)) (node (lf 679987) (lf 15570108478) (lf 679987) (lf 679987))) (node (node (lf 1252047977019793414) (lf 16643981317) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 94905178124558541550600218) (lf 123159127523406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224362949183415074970) (lf 2056412) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1007707)) (node (node (lf 10738647182) (lf 1144031962022789206) (lf 10738647182) (lf 10738647182)) (node (lf 127008023044291) (lf 9298276008120105762874) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 14765113358) (lf 128108608413863) (lf 128108608413863)) (lf 3522845))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 1117005965339246620) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300559) (lf 9372026976508780085344) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 6789194543922755797030) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 139646432673799) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030849709) (lf 139649654702126) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531287650483863572) (lf 1022431475360464928) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 1728691) (lf 127557845188696) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 927853678659469317) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 125358956118106) (lf 16980091067) (lf 16980091067)) (node (lf 8523620439) (lf 990876589812301836) (lf 8523620439) (lf 8523620439)) (lf 1139548161054572732)) (node (node (lf 11476967587) (lf 1135030260326170720) (lf 11476967587) (lf 11476967587)) (node (lf 7047094345) (lf 8265105228598277226574) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642281) (lf 7674638249566820237332) (lf 66528037642281) (lf 66528037642281)) (lf 3506477))) (node (node (node (lf 1384583) (lf 3506547) (lf 1384583) (lf 1384583)) (node (lf 97318390292621) (lf 1080987063388209180) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 1022395190134030348) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 11811668016) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 918829990421299246) (lf 10805715085) (lf 10805715085)) (node (lf 3959840787) (lf 9371909855430677545006) (lf 3959840787) (lf 3959840787)) (node (lf 1108004270019068054) (lf 1022424879364341808) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 8523800679)) (node (node (lf 50031738724379) (lf 981897977524863054) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 139653278580836) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 103363488743436) (lf 123709622460577) (lf 123709622460577)) (lf 3514795)) (node (node (lf 1026915284316102788) (lf 1144046255673950320) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5302214723) (lf 9150611994532729618510) (lf 5302214723) (lf 5302214723)) (node (lf 9150666052579048063144) (lf 96767089967126) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 14630469660) (lf 3288670245) (lf 3288670245)) (node (lf 100344827885064449117683724) (lf 8855473100950141190230) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958059) (lf 7674638256163890004000) (lf 1958059) (lf 1958059))) (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994343) (lf 113261241024556) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353741) (lf 124809334865934) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367650955440) (lf 107764756545596) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161240211) (lf 14630469639) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058262794264) (lf 131953878499386) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1008925627905540248) (lf 1022435875957178438) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 136905641238745)) (node (node (lf 33537050976269) (lf 1026938371845161046) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630151028807) (lf 8855401027962940342330) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474179749) (lf 91268994875406) (lf 128108474179749) (lf 128108474179749)) (lf 3162391))) (node (node (node (lf 303109) (lf 3162463) (lf 303109) (lf 303109)) (node (lf 8560118009301034123428) (lf 1144016568389681180) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8117504253868195217548) (lf 9150621008329054142554) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389500973) (lf 91270471270436) (lf 8389500973) (lf 8389500973))) (node (node (lf 7527046280383705464964) (lf 112159112134684) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 9371909854331165917228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698602707) (lf 1022413882771505178) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 114362363281476) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 16912523388) (lf 14429659287) (lf 14429659287)) (node (lf 103916399583387) (lf 136353267253326) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766861) (lf 5682263784414951669772) (lf 139103053766861) (lf 139103053766861)) (lf 2056411)) (node (node (lf 10625756950164750401552) (lf 1026940570734198874) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466154191170060422) (lf 9371873843126332932172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 6936669407425293664276) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277089))) (node (node (node (lf 335879) (lf 3457387) (lf 335879) (lf 335879)) (node (lf 6862972516324592599178) (lf 1008923970718318620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813078204559) (lf 9371981942711529554020) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 8560118003799113007142) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473615) (lf 837764097616855084) (lf 3288473615) (lf 3288473615)) (node (lf 16174686383) (lf 7896125293534955274286) (lf 16174686383) (lf 16174686383)) (node (lf 5973401623) (lf 15235022880) (lf 5973401623) (lf 5973401623)) (lf 8121131109)) (node (node (lf 5973155865) (lf 1008918475643289676) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705583) (lf 138553095848026) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523571279) (lf 720652910354235404) (lf 8523571279) (lf 8523571279)) (lf 14093884496544902529086)) (node (node (lf 1351717) (lf 1080989262411497477) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 9150548944137946316878) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803303) (lf 990895282047123476) (lf 136905372803303) (lf 136905372803303)) (lf 3244337))) (node (node (node (lf 1384581) (lf 3424633) (lf 1384581) (lf 1384581)) (node (lf 103915728511141) (lf 1117018059967332380) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843418129) (lf 1022405085738827788) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040714415) (lf 8560181059691454447664) (lf 16040714415) (lf 16040714415))) (node (node (lf 14027071633) (lf 1026916379263352837) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 8855419035764380090414) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 124809335144496) (lf 1777753) (lf 1777753)) (lf 16712130791)) (node (node (lf 14698111123) (lf 1035941172919189582) (lf 14698111123) (lf 14698111123)) (node (lf 13624729795) (lf 139653412798566) (lf 13624729795) (lf 13624729795)) (node (lf 123709823778976) (lf 7674728317161321299980) (lf 123709823778976) (lf 123709823778976)) (lf 3227913)) (node (node (lf 10847144904496058220550) (lf 1144052852273938437) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107521035) (lf 9371981930616901648462) (lf 6107521035) (lf 6107521035)) (node (lf 9150666052578913616040) (lf 108861718052886) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 16107044892) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082885) (lf 9298239994716249522262) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056363) (lf 990895282852429856) (lf 2056363) (lf 2056363))) (node (node (lf 11476885643) (lf 125353386082309) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 125355869110316) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353681) (lf 1022405086275698708) (lf 132506252353681) (lf 132506252353681)) (node (lf 958547) (lf 990910677894496316) (lf 958547) (lf 958547))) (node (node (lf 10182728842672787832836) (lf 15033491552) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622825) (lf 113263388508236) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454455960) (lf 13959454800) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 1121531563521933496)) (node (node (lf 10805797015) (lf 1080981567239487574) (lf 10805797015) (lf 10805797015)) (node (lf 98531217785703672605851654) (lf 8265123232001670463546) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003056068993060733092) (lf 101164599672846) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293463))) (node (node (node (lf 1351813) (lf 3375461) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 1026932871938015260) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898083468) (lf 9298276025712291807322) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177933) (lf 8560118002699601379364) (lf 16175177933) (lf 16175177933))) (node (node (lf 9961448974183116652550) (lf 123151744991239) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1450033) (lf 9372026947921477763116) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1022407286104293408) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 114362497499206) (lf 2023651) (lf 2023651))) (node (node (lf 14429642899) (lf 17046757502) (lf 14429642899) (lf 14429642899)) (node (lf 9224218816401005428890) (lf 123159664394326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138553499295962) (lf 666609714825691148) (lf 138553499295962) (lf 138553499295962)) (lf 14020088513050675347516)) (node (node (lf 15100813465) (lf 1117012562409111557) (lf 15100813465) (lf 15100813465)) (node (lf 4899528773) (lf 9150548943038434689100) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 6936696429023057936404) (lf 62129454243941) (lf 62129454243941)) (lf 3162407))) (node (node (node (lf 598021) (lf 3375473) (lf 598021) (lf 598021)) (node (lf 26941055082509) (lf 1117010363385823260) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781587041621250719886) (lf 9298240003512342544486) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 14765309990) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957261) (lf 1008900883457245228) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 8043708253324154880046) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748167) (lf 1130511269615927332) (lf 119311441748167) (lf 119311441748167)) (lf 958565)) (node (node (lf 14563877015) (lf 1135019265209892940) (lf 14563877015) (lf 14563877015)) (node (lf 12416589985) (lf 131956428636256) (lf 12416589985) (lf 12416589985)) (node (lf 6510288977) (lf 990882087370522636) (lf 6510288977) (lf 6510288977)) (lf 17114808558)) (node (node (lf 10773348923201055662084) (lf 1144039658604183652) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 15638012101) (lf 8412697195586731589710) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803301) (lf 9932619796) (lf 136905372803301) (lf 136905372803301)) (lf 3227961))) (node (node (node (lf 1646737) (lf 3219847) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 1117019159478976540) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461164236816) (lf 124803965501452) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856716849) (lf 118759067680816) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 1144009971319816197) (lf 1543675923) (lf 1543675923)) (node (lf 12416508055) (lf 8486529190285791756334) (lf 12416508055) (lf 12416508055)) (node (lf 8120967257) (lf 16845766704) (lf 8120967257) (lf 8120967257)) (lf 17114783959)) (node (node (lf 120409073868947) (lf 1135020364117164037) (lf 120409073868947) (lf 120409073868947)) (node (lf 5167980613) (lf 138555109113976) (lf 5167980613) (lf 5167980613)) (node (lf 1876195) (lf 114358605185036) (lf 1876195) (lf 1876195)) (lf 3195149)) (node (node (lf 127005338443943) (lf 927836086473162780) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 9372081009808703979598) (lf 13758980235) (lf 13758980235)) (node (lf 909387) (lf 127553416003606) (lf 909387) (lf 909387)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p27269 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6dc4128c0990e21ed25f3cbe71fa630225f3c5550ab22f9a7f0cfe10d7a1ad47f3c31d0e413f9642787e89fc721fc3bf4fe18d8a1af4364871b12ea1b144ea871b0d921af47908fdf82be0c2a7ecc16916db03d40434975809a013c1864959868e234a362c6b50d7a0c7438f401f93aa1b1435e86130d6a25d44ac85df0d221a3c2cc871f0b3608c407c8041010e007c11882e103cd275635e86130d6a17a434783e10e3925664ac87391a22275458949e181ee021a4eacb6d0692286a4bac9590d7a1ce435a89750bbe3444192872102d22db4589836b068e0b8454f49758d7a1ad438e816b0e3d256635a86bd063a1c7c2eb85e90bd61c847ec861313c23f847f1869512b214247ef495992b218743098fe5010e3cb402589d5132e346c22f839b12e93f9669187370c3a184c0758c9b08c211247ee8bde9fc71cdc69785690a7d3f8635a86bd063a1c842898fdf9a5e1cdc29f49e18d7a1ad418e87210e6e2784289853f1a5d278639a8fd90d6a1af418e871f0bd617a47ed873713c2277c39086131fbe3c8434a849b0a7634ba7efc73513c2277c30985131fb63c8424f86949fbb15542ab8bd09a2b1ddc438880e92b3348c30e8041007610e468a8c8d082225627edc9df13c2021a7ecc6bd0c261ad42ef869106b21c7a7ebc0ed010d3f560b580869fa7155c5ec4f2185ce0b9404347ed896e0de41d9475b8e6a3c8237ec7ed0fe220d2336c7350dfa19b43ad4fb78c1e182c3038fb70eb5208643c88209fa303e40434f1f8e6205bc78f488f8fe21fb2427c867109d1f9644787e50eaf1cb43ab86a706593f3e4f188809f9b1a1415f82b49077221441d4f618afa3d827e5c39b0b493f261278fa49f8f18f43a64fc585e23d727e1c48508bd3f061ef80869f7f1edc3bcc77900d13ef63da87df90e21f7a3f1c8390fc53eee2d785f29f7304d40434fb78d860ce27dac66b0d29215e42b86048eb3199c3ac4fb38c82100c7ce474f8a6a1d3c35c85289f631bfc3ac4f918e721b3c17b82f91f2214c23b6c76d11053ebe23586869f5b0bc47b74fab819a1182415c89110553ea61d88ed28ebf199c3af4eeb8e723baa7d3c25502f23e127d2c34f1ddd3b9618982bf06c1146639c8ee48a2b1454041851886831ce41a04fa3828206aa7b6c7391ed93e86383814106213e7e31a873c89e70504276c4f30d8213b27cec6690c453e6e2028401005d1cf6396873d1ed63e6639686ef0cb21d5a2d4c57d0b513e5e2c0866f07621c0c2dd4f3987f23ce23a2c6dd0e893e5611482230b353e4e2c085850415071e0e3831b06c9214635587718ee2214430248338e861814440889110a11dbe3b78832905b22144164f91880e00ba7c7c2491ddd3e361ff83fb005d3e2e1a68eee9f1316fc2d34f878b0616140174f858e720bc41a0480790ce201a7c1c5390c921d427c0c62d08d60fac05284189eff1a147bec883110a21827bdced910bd3ce63268f389ef3194c7bbc72d0ead3dd67118ddf032235ca7b9c0cd049e0ae27b8c1c506d13dbe383814106153db60be8ee09ed73d344474f698d9e13d27b3c2f1069e3d727b2c87910990a8611d82c105413b7e76f86049ec70d4c78e4f61873616a27afc6051062219c42b4f5d8c2e184c19c4f5b85c20a227acc6291eaf1cac39e4f55896e1c1c0a084f49ea7119c3414f518ad606ba7a7c82b1e9b224444047d590ce1f527a5c10902453d2637d831d0e453d1e18b80690fc21de642e877882270bd4368811306153d1601f8223039a07aa059c03b04f602ca7a1c87f0f653d0625b852a9e7f036c0da410f821e04343684ed38e0a3b4a79ec03d02c6021a715c1cd03d1389e028837707f20eca712ce251c560efc7134e25878a0f2c7124f3b87a60f5421a4f398e7209243114f378cde3cd61fc86229e67013c11380868243042c0904f31843a0c52797c10b02c60482796c05107b2021a795ce350d0238ba794c2811e493c9e79280b50c9a0a22792c03b01651fde43e87f69e47124c0434f218cea1d6a78fc3310d5e148a78ec7330c861b943a64f1b86460c940434f19863a0d9278bc3e3010d3c2e0be8f089e0f04240924ef38e6e3bca771c7cb100a09ac301841a9daf01ec28b4c35901218143b78858982f19dc2324bf182ee05ec01749e5896e1cdc7718531080e0ed24f1c8910fc9129e7838c350e6e157463089e513c63c2c0bb817b17e2129c76b85250a9e305c383814109de13d41eb83ab005e0bcc2c286d106161c6418d851e9e2b0bcc18c81fb83f60c22789c1fd05a20aea788c1bd026a06ba76bc7371dad3c3e0e080fa97e3100c253c55117e11286250807f094d3c360a081b09dcf0d3c7734ed59daa14c2785c7370aa2153c5f88ee3182d3c2639c8249069a0cf2135c63904d53c1e2a58c609e0b0bc4781c739069e1d3430783389e0305042774eff8afe166277ec79b10e21e2277dc7070da13be61ee871c9def1ccc3a74ef58e6e12dc779c4030a513bc639b8ee29ddf1ce417883389ddb224c3f3c8850fcd09ae052826a9dd70bc412783389dd30f7c2fa480b8f0a21f44054ee78e7205f4772c2f106753b8e2018ee1896e14c276fc88510a53b7639a875e9db70dc41e986e3071d3b66448888e9daf153c29484b7182d3b5625e84bf005d3b4e2c08671041216ea2f7c377077517b62f680850bdd) (q (ReplayFast.packedGroup 6 0x7de02381f683e7011c0f941df806e077a0fcc04703f10e7e024839e874301241d0439d80920e721d1c0490745169e2be85a68f9322143e44803910a200a40bc885102d20f644288408efb22443be481f91222122408c891103d1d9e42e87668f8721743e1478390ba1e0a3c5c85d0f151fee42e88108ff321743fd476590e21d923fac8710fe91e6e438879a8f2321c43c847f190e21fe23e8c7f10fa11ebe3f887ae903b20f440e4809907a20223d6c83d0f59215e43388569087219c432483990f221da40cc879103120a643c88428fdf1fbc41448138fde204a3ffc7ef0ffd1f6641c87d88f8b20e43e247bd90721ef23b1c87f0ec51fce43f87f28f4721fc3d1483790fa20da3dfc87d0f7d1ac643786b08efb21ac358460590b618123bdc8590c0901a63be80688eeb1dec03447738eea01a23b5c77300d100463b580108ecf1d9c00847698ed200423b2c76500211d8e3b180109f1319442be8f88865b1cc419643338e620cca198c7310661148e39785228b1b15ec2c6458f8af6163a2c8c57b0b21402e3209016a007160c80747298b021ca27e3c48520153d3631f90028fdb18fc7a6475f80a21fb239ac7350ebd3ec63998fc68eb31cd43ac4f958e6a3ec2059c0f101653e4e2bf8f949e9700f47a54f738cee3dca7c1c7331f053b8639b8ee09e831cdc7a04e2b844638aa797c03d1e5d048601e81208417013c10543b780a20eda1ddc05107750ed602883b4876701441d943b980a20ee22f7c0510bdd1d7639a875c8ec31cd43b041e9807e07a2296c7370a5914ae39b852a8a631cdc29845298e6e14a2297c7370a5d02e601d80b8816b00ec05a41d58b0a07521bdc58306f5049601e8124819f012c06745bb8b0216ea783c03d1e0d02de01d80b6817700ec05d4123807a048a093c03d024d166e2bf859a8b3f15fc2cf45b98b0216e22dbc5810b6d16d62c085b483cf00fc0f341ef807e07ba0f5c03f03d507b601f81ec871b01041c6438b80820e2a1c8c04107210e3e020838e872701041c943398e720ce219dc73906750cf639c833c867f1ce419f459d8afe16722d0c57f0b411d4e39987528ea31ccc3a8474d8e661d323a5c7330e953b6e395901a854b18ec15248fd8c8223f26b0c04f1f2509860208eda84bb098412e8d60a0530edc2c183790da1409e30d825504a61b44812c4b9097600ba811ce211d3a159475050218cb2169a80fc6b70d7e1c7215bc04b009e0ada6aac5810412355280ec2f11f41406e397872d1885406602884eca02f0b8c7fe50158dde1bc460c45998dc63be42cc50139c0e061c6b450118df213bc35c87208e4f198432c8b028e4b1c943598726a01f0f5c1ee837a9fe714447f94d4f830a06446a7415d82be0574390500d8a2615e2805c66907f21182804cfed005204441058310a00f1bec2f5831f0e3d400e33484850d293ff633484910d290c8637d8321026a0c2a441c6690bd2122c347483b9db220fa00fc01f05ae220c47e831d1075220e16b824f05e21bec18e8f85061601ae0cf8368803f007c49b806b00820a944ac8ffd11da248c481893b0c5e1b6c11f8882909b1bec426488386ae400a41dc35506c5159e2b3883b1105256601d803f068640144ac8902a00b0b8414850038cc2279e39589e69fff1ae4270872080d701ac03b801700f2006403a8ffea0031b6c317873f8e561cfa7ffc6fb063a0bc4426830b1f26082c2eb86650d1e1c942da84e30a2e12341d94ffd8dea1d623e6c8670f993d3601d8041092e10fa700c669091a118a3a0c72b0e8135562eb86f70e51352e136862299c737146ae818b1c09337e334848d0d2932062eb86650d21279e39f87e59e9a1f924e7c95f1aaa062c700495f830a06446a5494b85ae1d0a47ec03b007e0b3c122828a91cf185c34a48558cd212343474853890a1a3a426c31d06111d0e18e83688e5319942db46c58cd60b5c34846b5863a1bec38f42a58afe0a9230fc31d05e20c22152c6e30bbe166200fc6b5007600fc362801f0e6a187c152868d05161ca42428743109a23aa3a1c737109a23642ab88dc8e531cdc39a87290e8627144fc8853091a155c4c048538a96273a3a1c5bd0e85213601d803f109921164338844909b33fc671825f19191ca64b189550a96255c246855712a10a9635a803b00821b142eb85bd003e1cdc39a87290c3a184c39c869508720a9417089070e871b6c317803b007e01042bd87290702162c6408cdf108621e4443874308bf098c46942a5857e15ec4e289f91296279c4af86ef0cb20b8416b863107da239c47e823d06ae181442a885310f2221442687d31ff60a941ca8557017a117c4c04ffb8cb216923bbc8710eee01a23dcc813036e1fbc3dc4d1588fa34540344ff9908621e44434ff789c606ba7fac8230f2f21f43cb4ff38a26021a5b6c16716d93f860db8c0998121e6a3c7c87f0f1d06ee3da81ba9e8f054c7a34f4381fe04b25f6cbed0a8e15242a58bda97db3d0c5f6855318213d0e2aa8557179d2f765ee855918012fa6605854d17d127562a7855117991ad636285eb13aa184c7f08695063a1ad23bfcf430efd3fbe2898fdf893e021a35ac6bd0d6a1c8436486bd1fde3fc47ef80869fe303dc1b44fef8d921af47f6c04d009e0c42436c87910da1ac27f5c789104b21c44124fe98f621e1643e87849fa7) (ReplayFast.packedGroup 6 0x81c18641bb8eee06ea8c5c5bd0d0546267b6817d0c420d028c3c5c90e190cf6049833ca30b05f419d5183840e00ba79bc5811e6d4606178917f863a3dba8bec89510721c328bdc3fd1dc13e2e1248f8aa2f305f487251778806116a8bac8690e1945ce41c8862a2e31744332868e9fef3fdc22e516f837e142c2bc4f958cce3e528b6c6ff0eb945ae8688f76a09f070c8275169838a15e28b3c845106145962c5841322c720244234ef987260f7c77c5161845e07ba8afc3df072545762de82bf0d09456e38286d09ef7194c37485c91ef63dda8a9d153112d20f641e88609d373a6c44a51598b921634434870ea2af17242c54869907a21d23e8c7d110d145562df858aa2a7210c34251518d821c8a8a7c62922993dee7bd8682a29b1b747ab44a7894e31228a5c5eb003e021a8a4c4a1095603b423251478e2e1c5436841338052008c09990d4a28b03540da50bd876e0ecc71390bca2871c14179820706111e363ff878ca28319c415a508d8c0e185421c443f8be242342fb4437887e183421b47b981c61ee423d4795823e0c543f18794a27f058409142b18562446a89ec5a303e944ee0f186470b353cd61c7838b0c8a3cd289cc797025544de01980df0ed544d63078621087544ce0148025030614dc1aa5131832202b2897c71b222a44b631d85f2a25715a434a44638ffe1e8222ec45d08c544a673c844d1b39449e07c84aaa24b01ec28e5123885a12aa890c0f30951447e2e18ecea23b181c30a843a956713fc27c8ab2a237193484c511982d2147288bc5bf0705445638d85f4a2271b747bfc6291efd44461e28776a21f1c043ae4f698e0e05047b48fa0a21b1c1433882090b6d442e211842f0c450c3e10c8037008a05243bc4307861e1b0c183510989b204b219ac453019d045608a8093066a060a883c1150da144162b485168b2b16540f5510389a6145a180c30105fa1b42880c3030da143fe213838aa1fb024c05a50fb8f7e1eea87cc5150bbe12aa87bc37112be174c1c750f58116030405490f39fc61e1a85fc11f217e04b2878c2f5005d1ef63de879ea1b343643c447579db2278c3ab50ef8d9a1afc18650ed8e6243ac42b87e9112e1d5a875c6a30d5a43a67bb832d9dda0cb2873c09501e602d2872c4030a61438e11581ea9eff3dfc7ab50e18df60c227e0c0411f8134561e6856501c6345274dc8390e1d387627c8e9b0ac6387286fc0d701aa385a86ec08f0181436e07180d91b1943663cd812aa1af1b645c050d5a04a13ba869c6cf09dd257e1e9895ea1a320e444a41db8396076a867c27903d14336020803b0871432e39c82f11df543260b28126a18f12bc26550c581de02ea861c66f040e16ea860c11f217f1e3c3cc50bd8cde188a85dc0e7017542e63a48622a16f086c3bc50b5869e1462859c6d50e8142c61a5903d8dba40f2857c631212d42b61f6841aa15720ac3d34c1d89f213fc60e5027a04e0ce2854c2090621429e32590a586a61d32851c66f0e060ec42da5079869a41e27dbc6dd0e813d761a78f5d1f6e1d32850c31d0dc21c8284fc6eb10d94276179820a8bf717ec3a2509b848a0ae284cc2450c45425e1c08590a12b3e6c311509389060fe4836c66f20d91bd637a875ca1230244017508f8c6e3d5a846c6f70b75422e27d84c6a1131c0c2db49e58cc62792843c255067942163be88809f7f3efc0da5083810a020428f50818daa40aa7aec6b30d763d743b04b7b96f60d2c551507f80f612aa141c2830c4541f62fc8f56a0f712bc263507984920ce283bc76d1ead41d631786db1ead41ce04a8f24a0e3059c043500587fa4012837c4830a6615da836c3b108b541ae1ba838aa0d31fc44074f6b9ed61cfa0e8c1d103cd222e40e888aa0cf0dc41d950658a7240d2831c3e50b69418636e902aa0bf190c372874aa0bb21c482dc70d20b3207c43945998bca166282bc64507123bfa82ac24f057940de3219036a0a71b847ff83e50e4141463b6887490670fac419504f891e15e2826c1c91e35412e36b85c10e1d412611a85f48fb31f643ba5047842a1dda822c1630245410e1278338a0831704793c6311e4d40fe24185390aed3d3e7a7873ea07b18dc39f503b8442084c43550398f2e1daa81bc6e51dfd40d6324874aa06718343a5503185aa0b4404346758cea3b72817c58b205b131c40e8846a05718d47ab50218c9214dc3a5500f847e403a80dc34f1e39405e20185350a51403e1a4873f1f9f3f3c19750098c921d32802c5330a5120ce395823f069220ca7ffc6e10e3d3fee11985f09fdf0b7c16d80869f971b6427f870c9e8712dc2944f278702162a78fc4fd0e193c0611f83329dab08cc2fa4b6d8ce61d824f2c23b10ad117630a845c92bf0dc41db489189f61c32442c2f5201121fe24e8fee90fb0fb478f48798e6e3b5243bc03b1e4d16662bf859890e31bcc7e5474f8e6e1d3a437c05113c921ae2be902090cf1c1c78048658d823ffa42ec19312bd216e0228f4290b315f47fd48498c824012420c23116d90a8632b82a0865f1cc4197458b8af6162a08fc035023d16962be85a483bb00dc0ee41db806e076a1c1c039070502ae01980aa814f00cc05340a9806602a2056c033015904b6022812c82630114098412f808a04ba095c045025502fe02180be8183010c06040c38086030a0fac04703e9))) (q (q (ReplayFast.packedGroup 6 0x49e636086b91fcd49de18e830aa4eb19347928436a4570f1c1b78445245520369108445101949ce3bc88270a0949c622e895f248a389c3378460a4df0e2c922837308b5441e1d99213076d045e08b9106a4db022c936410d821a3dba936c0d3015149ae322859aa47f0dbc91f5269888a48fa933c3cb0ef1499688580b4a4c700e41e387789e973d2c054526187ae021a905c08f2415497e3db81b6997303cc65c525d8ad605a428f429187ca495a143c2870c1e0a421bfc08b032201947f1837f0151496e096925988c60e8292bc1692409456e014820b05ea456a92acc090371494e0c59224a4a30f7c1c7524f87b20eda926c0ef249710c405a524982d61c6c1f2851aa48f03bc05a524586e20f4c1c552438852128a920c3dd0a2d489604680a8901b203c40687f11fc6489491fc3c107393f860a38fe1025948f611a8086a4770524110923982560c5c91bc7e30f3d48d604580d3018148ce2ef863b0d2148c60da8fbd062d48be1eb83b2a45b024407380b4a457136c1ce5229845e3cb2913c3c708f5489600580a8a22301248884015802a007404352238026006c04352218782111423d521f80f601fc28f521d808a3efa90dc0090151486637c86f7076d485e11a85f2a42b123c7f952138cde16da908c095012e188a907c4490181483614f80bea35f088c8d7520b888e0302904c36f0b460e7a8dac6412369481e0738f24a40b00ec0778086a407113c22a862290231bb425786d90e2221cc40884dc90ab18ec42a42ad88ae116431142a985520ab431152018202047a8ffc25f015547f601683ad041547ee04080830b5e17d28fcc213062947de3ba91f58fc60c520fbc7c503ed47ce10c83149daf01fc76b40038ff21de4001839c9e2f03e478b51f18556082c01280cea1ff0f6c87f4d37811e02fa42ec85d1a6e062469e513181b644c2693c5611a4d47be04c8f86a14b192c35b90a4a3db1fdc1cf51eb829e047a8f4c14501fe04aa8f3c6bf0d9a068c18851e58afe16045b5cb6716d6170c5b451e3807e00ec14750e38afe161487151e182ca147a8efc0e501ae32528eec6bf0d9a3c1c18551dba1de2dca66ec0ed012232e621680b4994700e401b8cdc993b328c0c981891939328e65181851971321606d80e31909474e8e98c7d0322328a8e9c19323a547664e68288a3af024406751d58d6e1d328e9c19518e147460b583d70a3d473e3ce812ca39b215c3f48330a39729f46984f7b8c4e3dea53ec57f0b0229f28e4c19f0615471e0b081268fd71eb43f54a858216049253eca8514fa29ce2e185c914e543be2df8b789e971dfc0db4c498b0a3d140f580811e9643ba4e6c57f0b0a2732623cc47188a17246244c478b82170c6234cc98b1233228e2c1470259470e02480451959470635f86cb09dd46fe6988d2b0e16340a8dec3e50be529f62bf858114fa170453a51bb818e11828dcc3310c06148a186c6bf0d9a0c32817c631070240ba8dbcd13098a34aa8dac2e30d2946ce2bf8583071d46c645788b3010d448e6958d210aca335a880c42707b60e327ddc229061125d635f86cd12e9369635f86cd06152a162bf858114ef29dc54285bf14fd367e0b181269b2f0f6c07984290955364e2bf858100e201bc2f84d8981e6448a3ecc7d905910c3609f830c993703cc2514bdd82f605dc7c349cd845a07aa4c7c75517da2f72499c57f0b02020c04085f0924b03e425448a58ca61ba47bb489d8aaa152c5ca45b19726153c5cf437987b20de202ac04500aa362a2c9c7750fc63cc2273c6070c1e0ae2260cf45235e191c77f430382be138c02bc3d70a3501560238d9700aa01246d483031b5a057c27183d70a36098437187171b4a3d1402b8db086073c1c6c480491b5213146d283d300aa01246d48261060a164c1818db086f308a47dd430586e20e3a181c0471b2e0bfc6cf870b1265015e6c98589124901560238d97009236a464d805502be138c1eb851b009a0c1418182ff0e3e16bc8144055808e365c0248da9009a326c64c8055010a0c14181820100ae40a202ac0471b2e015417f8d9e80ab0c4c02a8d91008e365c0248da919363264273807f01ee013418283030226015c368902906f213042d883b309d3100c23044e780aa36440ad8dad008e365c0248da9009a326c64c8303139a015c2738087113a13ec45244e780aa36446d680491b520f546d5855f038a263a02bc4e709d21b4202ac0471b2e01246d48c9b1932015427384e9220101566d685610366011c6cb80491b52014c02a8057131e46c42d78db105fe367c38583170fbe1ed40dc51b1808e365c0248da919360134182830320520f542bc49cd860a0bfc390498f9b5a011c6cb80491b52263c27d89cd0b66257c6d284c51e0e36222d9c5af0b661c728d7c1cd03cd46b60788f24a35716841178efea353193414751a782ca04828abc6d722ad1a2e07880f908711a2634586890c45468e026804b03613e460be8f91234546961fe85330a59468e0be91a106813e463678f90a3431884129825510f1467e1fe8528a33b08b40f7519b8f161e928ccc6fb06151a6679086978d32181c34b48718afa21c28cbcf5722e74144386505da2e61a0a76ec6550afa170c82e46738ce63b728cac81f1101464e44488430d053e4629884091f2146461298eeea31f0ec438184eaa31b) (ReplayFast.packedGroup 6 0x18d43318832a717198c42b538982de4cea9abc9e3105612c40b79356a70f06142655385809e01442dd532b8ca24caa9c1c6510b861bac2d35381908a4d52323c6470b394dfe23b80db0d0e17fc20c537d807200cc20e537b9fd206da7a5c08d01b6061c7a550c1a18204aa9bcc0350072133a407c80f0fea0e0a9bbd1e909b94dd62e186eb0e1d4dce08781248ed31f143b452e185e64b829b8c4030a594dbe128824d005d4db6235928ca63f100c7d5467d8dbe18ac98f8f2688270e0436f857b07da18ac422880710ae3c9c33e8412a6930ff49a440fb818a03ea9b5c6330b154da60a081a89f7306b40d580c51f714d9e8b190aca6cb08f49995363898e1ac640e86b0a6c305bc9a686fd8dfa0cba9afc4b70da14d7617583131edd0e1e016838725e14d6e175816d0661224636c8890a6b346bc1798fa0a6af148c301832ea61b1b64986508b895e422a9a1c65526854d561c09156a6a7024c0c1535184120c229a7d2490ae54d360b79324a5d744349758ed2a37320ac4f191b8a697203c9105349890619dc22d48918dda22423e8c7d10d0d4d1e04085f6a68b469496c8bf0a1574c94855819aa68711ac34152bfa57e4c929a0cf0703550cce2588657047e1cc431593251bae1a8c3568332a67f13ec26543338e6220bc41a886d111e1804199533d87ba0e2a99dc4b107e2148a6ebc3ed1bad4ca61fc9328a67300fc01d8286a66f0f7c1c5443b87f210ea99ac6ad10ad4cce052863904d14cc61f5841a816f03c405b4dd79ebe4c926b6cdd71ada064470f532f8c72215a996c1971c3d3ebe32a8faea657170c342532989061182634cc6918bf31642e08c5ea64f172463151678dbe0e048b3932589624c8a8acc62722b14c8e1f68522a643484405a4f8f86a23e3a98fc83d0d09459e8b38590a63b0fe47d5531b81e202ea98cc6070c2a10d298bc6df0c4e1724258838107da162c8b38522a62b195c34253138dee16da988d2f125ea0e2a987c069102611ea2cdc59b0b3e0f4c1b8864507154c3637684fb0e214c2e02883af005d4c261788f6f203a4c1e113820aa0c7146c02b9062a28308248a050a98e0a42a262bc5c318ad4c162588522a6070134980c04b035d4bfe9228eff07b246aa97ecc4117fa154c61252fb8bea166a8d5d1ab0bea3bfa97cc51b02be05ac18352f5a5e202141ef92f4a5ef082c18352f583ce166a824c6eb0ca2170c2d390590e1d3ba67c9859b1dd216827ddc59b0b420f7c77490491f753b7636c8edca5e703340d652f18b4246ac0f352ef8c7e19a41fc8fc708b6481c18284389f5719dc7d5487d849e0d02302c3ed0c0a215c447883110f94bb604980b8a5d708d41ec85f6a5d30b84973c6410d294b961048705221a0c242de83130e1d457633882b522ba16da971c0c708b94b86126820303a94b7e15f86968b1b18bc36d858ca5bb14ac29684bf25b7102401752d9897a101c2944f2389323c8a96bc64104920a2274dc5c91d3622928e6c73123994b5611a85f6a2a7194c31388a50b92454a7e6c671221a08242de8fcca5a719ac12282cf0c820ad47a28288a5a31424967c4b710cd1fa6769910d07b20eca3a7c4b720091abe3a8860d0e9d0cf63968661047e0d5c42b87e910620ccc3578522812b02e404a833ca1a343444524f6b9ed63dda7efc49d1fbd4b060e28366a43b051c90e514b8bd2452a813c739204d43e61f290f8901b037c4065239829248e2001c04900051e560a787949a2b055468a502980a240a2957c64525814a960ab92aea2b70f34952507b8dba41ea7f0c1071fc145166b0915a902313ec40845b1913a16c2099c075026543ae0a991448bfb17f487549e1809a27823a9c5370ea54b360a79200a417036490551ff81ba47fa907c0d9241d48261e59208a213052c88451f181d647c287ac0d321e944f610a913ca25f0f948975115846a445287bc3df21ed412e375904aa5970f7428d52ab87b24aaa2cac22f0b29076e10781daa2af189c8ab48718cb621c28b8c63b22e1430e38290c2a19f08ac86750df81b2437a86dc0e521b540ee377903a90d71bbc435485b828a216a42cc6ef10b1187e37d861ea40f024490352c982c2048202ac04300a90c161e98304a3af039c8eb52c787ba46ca833c3d320cd38ae01f8e2aa58b19dc06682bca587178482b52c18ba245c42138efea57f1bf419852bd8bbe4aee37186b4a5730f9428f4fd584623f5295bc3e30d1a49ae11985f6871f0e2c935838ea56b0f34072876aa56703cc05d52b187c2146a957c70b062d077610a858903960772956c6e30b35460e0279182a55716bc1da52a98c1a1182953c50909d94a962af844908f54a8e078927aa543034c04584490ac6483c405c80b08f5185e30b862108c94a7e079842d21f94a76303861705110dce1b9838aa5371be427a4f1784663c5a94cc0a1013e188a94bc0f904661a34174529581ee12aa949c37121fd4a4607684a2a51f19a41fc863f0c4527860ad89e0a51b0fac209528b9efa1a1a944c6e120c94a1e35c86c10e41219627686f910ca13aa942c3d507694a0e86e810721b144963c287970182002409542bb80fe4492159c2bb0c2e0aca940c5d322191d4e1fe86490a521ae43a95275a4ea10d293fc889108a164293bc2f124ed45563139154a4fb03bc93dc0931e493b7637984fb1db9)) (q (ReplayFast.packedGroup 6 0x13dc96d870d0a6e21ec9c08b24a7d33bb445253d38b0217b4698539b8a6e10d27b1d16d16c935c65ad8d711ec6112a8cfc70527353e4e04992469ae32d6c54e844b0e12075c5a686e50c8628647c98d71233d4e2e15f831306d1467e3848515164a2cfc05284fb27e236027c9c44b0dca40845a64f7b9e3a112a6b8c67b1ef50bee6b881e708120d6417d80c90565079e0a08d71060e0bcc7c9820903cd35c60a087071f4242a48d78fba83af35c49f48b4d03ae112c7738b10a01714dc1fe9021056f1ae429441d7a33e2d7c2258353214a192c396857b0e661b641708fb127161acc35c8537056e2c94563863103ae198411f883f0ee246841f48b2f0cd2402c29886230d2243f412385951091467e5af844b0c7a4f4c9c5874b06861aec50c919f0db21c2454e8b25047a0e0497f881b27964faa8cfc44b0c7a1d2c35c919ea7a728649e9834515394f4e22585370b0e1b643848a9d164a08f41c092ff10364f4c9f5d08b167d4bfe05283810c66211440387cd1e4e107499985bd25bf119c96f4d71a5fe4fa45a68b5f08960d3c6b88b10a7cf0b5c7da4d7188960d4c9f585370e8e35c45ad53d3a59e3d540a093cb07ae4744179925d0a3e0c1c1b481ab035e020403d837905ae05ec06790a304151fae3f5819a9ae3112c31e870914324f9c28a8b3f09f62a7459280a527a62b1c1ab8d7127e34bb486293efa45a06b29e9c66b27a636029f6c5bd06261c4a9f3c44b0c7a15fc39993e6a7d7112c82f8b5aa7d34fa48878c4ea7d31cd45b253e78e0e12dc36882f325e249147aa50e986ae198411f90e8a5ff2d6c22586e51f622d7a7bdd2cf1eaa050492292ff23a23bfc2d783069d373dbc0a093da912b172437486d9114a3a6c8a98f7b112e225410e80e5108a20e48ab93550e1a0f240ab83150aae1f849f2c7fb08f54f8e0668677212f3eac31082b883af18c484b8f2703ae16f494e8690a71718f43a853778662278c41f535784a20af28f8c5d10d21468633183eb0ee122f60d983688f830fc49c5476385c20d9a0c0d0a905ae3b4c17982f503024502225c44b16c5132e06681ae889722f4225939302fa247448f91a08897409c45e844b0ec62c4436c835709964f5450c44cb89f612bc37486d9110e20644108839261a22442ac82210996053c5638b2f062a033420187dd182e1e5c1ca93768ec71c2422584fb23e24d5a225d1f1167d0fce320828a87df19642be8357109e0ca417782ed10ae0fcc1f7844b0ec6300442c87c1042a07ca9f0c6cf0812101c29853df910e2064265410382061e529abc5151d5547c645e9357117a1c248f853c1859a0a2a96dd2d925b614a28f8c7371eaa4b3c0a093cb00a247441eb83070d9a0bcc17a851f010201d478881bd035605ec204930b080e4b641d5820b0a8a47c4158836186aa0d829ddc5c110d54d5e1789188a04f443c5b24f138c820a3245ed10f117a2d34608cb651777155459f48bd97760bc488787090e0e3fb45b2901d02823dbc0f893db0d723e2c6088343204e237c1a588bc98230c4c37486d90e822224443884f10721c4438784f70b7a13b41ca8c012776428c5ae4c018cb216a25ddd10f27be16c436c8c111802263c2aa8991131a295c1a4816f0e8222044159357269a4c141ab8bbb07d22b947d58677019a121c2408f111e26021a600c7090a2a4f046004c11a21e4f7c384851518224f0627d93c08b6316c45d453df96222d34887853f0db22d9437493e127be28641a4938f028206bc41589e3260a180c19882eb1d4a0d6c7b753e182de28629efd07d11264eec06693df158d41f6416876d20fa4c129efc35727854f76775919104153f3e7e78740a7b713bc8e884f4a7b308fc1984c458b9231129ebc2391f994f561a48740a5f70ff47a14ee58b864dd47728684a5eb0914166914083cf079c97a92faa5a7089417450f1a7aa2c92204c2f321e10ade3258737048a19ac1679099056e0a2496990a50c961cdc37281e30da20bd431084070812478c01753d596be11ac59753d3a5664c6c34a53d182fa3d029e7c63d0e954f3632f83eb21d94f2e25b870702823dbc7aa91d109dd3e1605c92ed04aa3e1241dc8a510764d528afc0cd05650e4e8af839307b61a3a9e4cde91d9a131475d53c79c2206146f453c58cd2121434953c38cc23dda9e0c53f1d994efe76c88a48e531c1439450598ca63dfa2fec6010bf9412e2e0904b20b221aa9dec1af0356026406753bb969a2d942ab8b2ea7733a8474b84c51bb14ede04580d301554ed61ee851ea76713bc27684b907694ec60139250a6df13bc27686c70d9612ec25c805126dd0606128930a82ff06040bf8f86a75f38cc6f481911b094dbe9b78622a75b18fc242843aa75712141fc8438a18303fc0a290c09a93065c6a45347a5720f949a3528d82520c4c40850998c96429484c4c3587ba0e4a3adcc3525191bfe37f875aa753010401f85a0a05b1b641c0902d26a94cfe257933ea74f073414547698ed207ca9d2c7050611427e2be909ea7471afc1788f8502f23fb40ba8f86a74313dc263539f8c321b429cec17d23494cd699a8330a68b14cc9a2539b8cde16d29ccc4670ae54576102915ca72f16241c151518d7245429cac3cf0eed4e4e0be8f84a63b120c98e53918dee16d2361c6bb0d861c8a9c7c8810e814e361f588569067) (ReplayFast.packedGroup 6 0x389e03f8e270d1521be9678f5507ae21ba868c6e921a13d4e7a98faa91170e04830888b20f543468689186a8d74d54a34cff920c147d68fa879ea8cf07141b2546587fa2fc477054618da61aec35c9460a8c71b4c35d92e4a8c33dbc189871110cf13dc433545f89fe026a568c65f0cc22b422c9c0e50b254bfe3788a5ea18f13e486350b1a1624bfc444460384c63a5a12dc60304b54bfe1a592fea0db0ec49cc906d218604fc7cd44578c42115c15e545d857e0ae23e0c23f0f81514e1c0863128a5516e2f98696a8b312c41c084cea8af1ae435984f4a8ab4bbc7b1545388d21d6a9b3c38126ce42ba834d23f20d24882a28c4f91845513e2a28ef2a89b3c9c7fc873ea89713e473f544987fa14c2a23c4390a894d4635d86b326a1511685483031da51f96330823f06ae0d243f293d4a88701240238c00a88300d401c84d0a87f0eac27a5051a0a24182a1ec403091a3eaaa1dc6eb20b621aaa1cc6eb0c52170c8cb51958c524e0c8ca8f56a86f195432b8ae098b7170c2df8c5a84b7096c20d54358a124282a19c45b28630f5c1db4f1385c23c4a91ec3e3247950be2019402a85b1b8c18e86fb0e4150ae09a831b0615425e1a98fb090830dec1ed914881eb060c0d5409f82821c1c33b80cd1e1a06bc07a9097040607f4a1490d509e613bc04f83a70d9e0ae4420830aa85305a404383d7284f0f8422e50979ed23e8496283ab04a2102207ac0cd0cee03dc07a9096a84b12ec0c15423804a00a40c14f338db218a47998890a84312dc80b40bf811602faa0fc27b2545045e36881170a4a060aa0ec6e10e95506e38c84e10da1506673f8dd1098a39d2771c0a50c723b8aa0bc02300f6048a2c6c58d1ff241d2a05c63f28154f4e2bf93d2a7ab1b749ea539787964e5a996c19126590e1e3228386a2b703648ad52a584424a92099c06d026543ae0c490eaa15f1b7c8574c018dde30029d5c63f27554e8e30d93a29e4f1b7c793511587ca4452850c6fb21415056796808700961172a09c07d0bed504631f8690a81f4ef407581aea81b0d14553540b892e1a52300c82f106a21b4447860106615026242845a9ebf15ec3198f5ea80f020ca005405814a36029bfc0e126fd3f2e32193a890d317040eb88691f95463e25b84031dea463c2b4906ca807033460b475b87d61d6aa00c07b0949417632885c320b94ffe3288682a0bb41747e553fd88ce15e285fc0ff217d3ebe3158faea7331c0c9cc438d86e20e329fdc54526e14fe63298682955b18ac5564a978aa22a5a51fc6350c5e28fa84ac66921294e3631a938ca7ef15ec31893f58e62198411f8856a30f1b5c8c3529d81c23efa84cc733213144be2468576a1cf08d489742898c820b84143929d0512439c97446af8a6a1aba84dc0cd059a19dc84d53f3838a4bca9f8c2d71ee14d6624b9358a7d7170c43853cb8c7a337a9ddd05f0e9618f45b4539b8f2e47129ccc3b109e9214e334863f10a540ce31e86c48a5b14ac29686b920654e066ec8dc5031206546de90fd1a894cbe299932ea6df4cfc0b58574a6c7183430a8690a6bb1c0c33885b6a6b318fc9f3533f8aea4ac42bb52c1859a4b0299ac4970d2d45be8b785790a0e3c82997c4970aed4c2616b92c0a55f15ec1c0936285931f5c16451f18e1a1a0c27b93989dcb194477250998cee426215bc2b70e9541de00e9076a2eb19043484e9b8cca3a6a44ac6d9070222523a8c64b0ea145762de85b88b774c2c2dd51578db24cfa83bc06d02453cf61188f3ca08301ec174502d87560dea813c25f1b093ed625784fb20593dee25b85311ef63d02126c24d22b93dee1fe85449e6741dc43a4e9b8c7647c2608c6690d2922562e4917522ad112e542812505f20cea17dc3eb265d075e36c90408137026c8138bbb03ad026e22587090e0e026c7d28f67216a0bc41a7904304aa094c7f6814102ea3dbc984831b123a409498584f1257216d204dc09b1621079e2e185a483031b942d0935925e1026e0eb809b221e304204dc1d7143205bc258872f08961b648878b650dd2247404d8b5b0af60bec5af81e706860d4c54e823d02822254418882f106a213c436888f05d60cbc7d0835703e22b1c9dd818116b922560b7933b269a2cbc7b18b2485f7075c3978a19221e2d94374809b16b615ec0b784b108961b6438488950b924c5c1ab8b25158e192417d882f107221b49ae870e85f7050448e870709624cec2918b2f07d219dc0668fab26de3c44240851e83cf1c1c3848fb10d721aec74d409b83ae443c5b286e9123e2474290844b0e121b943218f7b06860d4c54e809b16be079c1ac905f0a7a0e1c17d8ac706ae0b0473741e79ede079c17590e9158d026e0eb872f1432443c5b284b102de3dec1a1844b06a62a7411e86430dca15fc48e85210e661b6482f853d255e0e1c9618b5d013620bc41a909f111e0bac1978f6f1f420d5c18d83591e662b1c24d8fb48137247c48e933b165e4a3c7a68fc701360d642048f6ea5df0b847a64f63890a4bba6b8c345047a18b499a41d783ae4e043298d71169a112c7b185c90c4e224443d884510864d548ab8683164a0df4233864907fa4e6a7b1cf63167d4e067b181d71ae217242c3867b0e12145459f8b6509f63b3c33685ec9ec7112c5a68d71123e24740eb8f630dd212dc2e486d90e124f2c96782f505e6)))) (q (q (q (ReplayFast.packedGroup 6 0x21ec43a884f105a30041ca84f50d7212b481281cd0e8230ec62c93231f7619145e443d18dde2224443884f10721c4427b87d2871f46041c48b7905460bc480e8fad044e094c0bc93dd06861b9c3838fed231205047c5942b06b60e3c0d780c7010e0e9c27983370a0e2d8429f88c8871f46bc42886ef03e205043838f611112213c600886b1f120e542de84f50d7212e48128203277a01fc1c7859f1862155c5f7438985461c9c1e88fad203a089c9ee82f104a63cbc1a191810dce07c43838fed231205047c5942b06b20d6c8d787d507121a5c2de90e7257221ac66f884b0eda1d04428cbfb0aae30fa3eac4d31bce39fc2778e491bf638c401a814510b6085c07086b9097201143ce87d50ef23b3c1de83cb071e3ae21e8c2f10e0e50ac7d6901d044e4f743738707028213dc277835906b612e41e887d589da06bc79680c725550f467d6901d044e4f7417882531e5e1b9c3838fed231205042698f8b06b646bc34b8fdf0a7e3b447408de91bfa38cc72583d1042e038401a814510b6011481c472785460bc480e8fad044e4f7437383130e0e3fb4393942b06b21bbc38785bd0e221a5c7ef945e8e4f0a8c178901d1f5a089c9ee91810dce07c43838fed028221ec427886b0fa616f40b5838906b21a5a1c4c3e11fbe147a19bc3e11fad0a8e39682f1203a3eb4113825302da4f7419b91810dce4e8c18987071fda46240a0873905461f546318c391f1650ac1ac835b0dd22af41c4887510e620b42ab8bf5013e4a3c5818727178e08ec1f693230c7221423eac2a305e240747d6822704a64f7419b834323021b9c9d183130e0e3fb48c481410e723e2ca15835906b61d0444388390faa30dc53f855717e64a3c97688ba8fab1ba41c4c1af0e221c3c27b85bd09da1a5c07683d5010d0a8e5b88b671f5a407411393dd05e2094c797834323021b9c18981f10e0e3fb48c481411f1650ac1ac835b235e0a8c3ea8abd028206bc9038a811872155c2a58bf51896027c0638b03010e22ec1608507071250623eac6e91ec2221c41c87110e1e13dc2de84ef09da1ae42cd42a38ca605046318abb1ec222247af87d5013e06bc58080bd04760a8a5b3d1810bda2dc45b986531f5a407411393dd062605043748f8b06b606bc5508b7516ce481c2e491591b0e097c7bf4f5f97e6155c61b4f059c2a357412f8e189a17026c5b047d398020e5427647c98f921f4a464ce330ac63b22129c87d04a6082a37fc60725511b9e0188eeb0686050417890a90dfe3eb4189901d03e2462437388c9138a26e44e386ef1a161b743a08889110e213c41c8c01072a13b495384f70e222702685c2f1231200c437f88c9138e3bac7d689b30aa225b41ac8f72919300c47758fad06b2232251fcc8b194a064466b48c980623dcc37f893b0aae242a45dc54329463612373cfc9006300c44764181838a4ef2018cf8b11a63eb47c58017203a089c105866d295605b403a8073008201e41789189028208ec01883431dde183c1bc89371e0a0604a2b83b1122a242c49d89230e5e197c1f88f5f26750de61a591b08063005c80e8fad044e082c33680310dce24ea018cfad063a3e2c00b901d044e082c020814109a60d3c7d2860f03023c14a2b8379076201cc01e803b0062004c01f8041019e01546d08dd91be6390474b8d6f1d4e034c0a2885b043622de1e590388dcf1984396823b1f5a0c747c5901d05e246240a088b7002e089c1058073007e010437394570b5e1674322863b0a860ba446448b7802e40747d68227041601cc1789189028252bc45b8359119214fc45d8542919300ec01f8e4b204e3a0245dd093277922de80e8fad044e0c7400b820b295605b4039807905e246240a08eef0c1e1884a5693a925aa22dc29f8543092e433245bc03d007601046b6843d1a16232445d88b7147e375aa57c35b038a14fc75254ada1464ef2a55cfad05e252a60a0833b06b606aa77dc4091df5529e0e080faa32718d436a85c3232640aaa52c5e90bd6021aa51ce330322061c6f481211c21528635986b92929527e6d5844d1d7d527636a9438a93701c403685169f8719a4028804b07f23f0a81ac6e1206952661eb83e108b5525e7d5939f28054b7696c8bf125b94e462eb9390a45300fc9144c0f981e153c2aa8c28981f303c2a58c048d5f0d3c35748698dd621a2a4ac04d00a213d2a49c533090610daa48cb1702fa468c4968f908da31c1c17986d0a91f02d405d86412421523622490f4a4c3014493052af8dbe4abaa45c5151d9952261a3823d06ae521e330832ca90b4cfca41c6c10d9e50aaa00c577267e0f84a0054818d821d72420c4bd075a21023e8c62b0cae0b043e893328fd71fac198539f87aa0eda32dc6f30cb517e639b939f0a61101620280cb08c910761608fae882b10742fc841493cf16042bf85f28d3741847fc90ae865b279c34d86a106591a6e7bb869b13cd3d86314873e8ef715ec31883eb0ef50bde11781e884a70bdc12983408cb7196c7b042a385820a8aa3fc40706f551f6049802ea6bf1cdc9af475186a61d42628d45f18a213e4612547b835602640d75479890e46ea5f4cbed17d1514e2bd9452a8130fe4a044f1f8dda3c7aa3bc3d9076951d632e85a4a8e718fc24b843587fa14cc21a54719722154c5ce5469a8d23c9aa37c88720c151b673a85891c79) (ReplayFast.packedGroup 6 0x424c63a8ceb01aa31bc6b08c7b190a3fec64490cb1906168c02583390afe160485f81e918f2162400889d302763e1a008d09301b633ac06a8c6f1ac231ec63c81cb067232147fd8c8918e204040c290cb1906168c1b7805300ca00e404480110ece1ffc3d292090742154c0b950bf98ea31c40c28d6118f63fec644861b0d9a31f419f90cd18fe16041938b150b46032c85f8c82a19b358463d8ffb1912012c2c08c7f064e22d458a8f870b4604f47678c82a03b0184032901ca12703548498c98a197114c85f5093a1261afc8138ceb0d9a358418850bf8b02160c94250938122012c01d8f87036604ec0d54ffb87c63fea80ed01d025941261b7839ca03b1e743fc839c99d7038467d4cd9843e088410d8cd919d53fb61e2877899b3273466c4fe1830e3f827afc7731fc634660c392249a2701347af4ce78092011c6734d0182a63402677cd6123cd2dc62c091e5212633bc2e48b708723358435f86cd06210ce66899049203a0e4496386bf0c221864365857f060a13ac22d8d191a4234ac222833887234b1c2b88fed072119f633e8d30823316142c1804b01220462824cd13258e412208cc02f0d961b340d181a1023141266898fed203a4122849c58123b647921c8c6090c221a3c80f8d31072242466238b60a03b407468950498c22182482450758d7e18443b0505b828a42fa4c7c4410aa2263a625cc4b13354126347901f23953fee2bf85810d1a3fea81cc4af099d32be8df8b79194734c433e8d20867313542af833893ab0d5c107458b93aa263a1c8cd210abe34aa19ccd1319464b1c5e783910c361b345ec858b06920d0c19c8b88995b32bc26a84d7195932be68b84db195d162e308857f0c1216045e88bd317b218bc36d873f111221142c585bd0b7e1704347901f16f1409e02681111bf540761ed91b29fdb15fc2c192509faf43cc0534fc9a33605ca5e4c3d7179113c635f86cb009a01442784fbb809642427d6c3e10a2d2fbe1ad8bee9f1310b42a24c478afe16046234f5f82123e1a3f0c6091ebd1f0e0a48d05062e1f0c3f04f7d885a4aca7afc6b70e953d6e04081208217012c0854ecf8b02160c9cf4eb9a8be1412724c6bf0d9a47226fdc5850b0600eca3e4d61844a0aac6b04d158f6a1f7c686c14f23e5342631891649a0f0a049034d05842607ca677c5c121dd33a63428f7d1ec1339635f86b70e3e1c840b294a499b71864304868b0872488c05948518d7e15fc2c086b710a21c7a085c03d0b0a160c04c810b005d33263d881b4872315fc2c186b720ca0e42650cca11999328e2bf85832201328666085a319a9312e6258d3098bb18bc36d927f20e9312e67485a31a3130ee6988d130b1233825b9cb7319a92c060ba81791f0d2a0636f8c3a905b2c0467a420f8d6e20b41078fb118962a0411a831d07a23282540c82d041e1adc7d88c4b0d7e1b345e3836906121f4c5404c4b8c2218243488c5d178d2fee07892231e4917ce1f2838e87bf08d41e8438f8466279a107cbfb071e08d4416867b0c22186c2bf86090b020c742f983d107be27341ec83e51946328462b8eef1706312c66d8d071a12341402493e70d2a2a041af8ce5198e083c2228d149943184430483590d290e3e5c18bfb071e20b430d8ca118ba34347778c4a99432fec416861b0c120b8462e91d898c73f8c8984c5d8c2218241ac869098b32e0c625cc4b154d315e30d86091eb5312e1a38b1c87bf15fc2c0823507bd30fe30886090d290f7e1ef85f2987718bca264c39a36e329261bc8fd11d530c663b8cc304be32fa105c22904152fee4168bc717f625d441686bf0d9a0c2c184815b0c2215fc30485810d2a1a441f180f70452452c2f94bfb8b0220b435f86cd0b0a0c241b482e505ae082a5fac2d706d12fbe35f86b70e412f262c0858309c60eda5e3c6bf0d9a0b9416b8d6106112dfe35f86cd1ede50ac28e438f8afe16041c785bd16e92dce6648cbe90e718248ea443f845e48a41f2843e905b21cc5b9882c90e721cc5bac6b70d6921ce4398b7c96e72df418e887390e64f4a5b3c6510caa2fda580cca1098a33ba55ecce119f6097c6454a818452358253fc57f0b0201fc03e85f0917716042c1947690e7160443985c90b7e3192439c57f0b02315c62e467d8d0233ea13bc5bf0cf907a62bf858504ee08ac0f447d38c22186c3e98da490a31c841f28ffa905b1afc366874106111f5608891ee8daf1bac36b85c120b6169a3e9c1a305711d0635f857f0b021adc2f682290e421c9e1f285f08b37487c279c3e109510f461f189e6871f2e045b785c116ed0e2606d814d032206d2129cfa705e23eb412994a885470d6c7d1425384a605d437393a3203a081c38382f11fda409486581412616515a129d01d1f5a089c9ee834f071e0e241518fad203a089c9ee82f104a605b41a1831303e246241e8910f0e822d64440882b221e4c142ff8b77110e20e4444884f0dd616a4388839509ee13ca1e8d10f07120a8c5c1438f87120a8c8c0910f17010e268c086dd0db22dfa151c2f1203a3eb4113825302f24f741a186e7062607c43838fed02820a8c3778389071e412c82483d10e4e1c4438784f70b7a13bc35c9025039a1d0462c859b09d91c9e0a0901d03e23eb418982a3071e0f44824904b07120bc4113825302f205b49ee834323021b9c3838fed2312)) (q (ReplayFast.packedGroup 6 0x3d22c6c707028213bc9d986cf21510e467aa9473259e0ed46aa851e849f263c043803b008219d4127890f072216349d5894d102226144e3854d28e62742408c03b00824eac2a7855912da51cc4b8458d92c6153c2aa855912ae2554a1e89508723263c043824f120e263c0438391121e006433a88110fd20ecc4a685f111be1634475855912ee16fc4bc48eb93de16fc4f4458d8b1a26144f489c70a9a0e6c4e885331d81163636f803b0082153c2ac896d12e225dc4bc83fd0a66196421e86490c9a260446c858d1efe097c6c148df9fb615644b94811931e021c33a931d10212336475854f11bd204649d854f123917464d7803b00824eac4a6896713121544a39898c8723263c043890f131e021c12780190ba2153c2aa8559072219c43f49281019a342c99489068723006401f804110220e4437185a10c1a1914a4b8950872300fc0208d0b0bea0e442ce864512a12046020863b054a4ea468586b9072225b480289508ba300ec01f80410cea258c32293a90b3a1ae437189f50ba217d49d5894d130a271c2a6900513a1174635d8ed326a242a41ca928c849f263c04380190cea102c12789d5128623340668403263e50bca4b8395221a082494085d10b7a4b1415984ab0c1e0afc9d481c50da64d440d78313025226544088930932b26bc4d49059133d23364878675119a24ea4a1c675128625344e389890ab225b24a6c94d0aaa154c4c2494d986e26ba4a1c9d50cea03344a689af131226a42a586dd131a0e4488682090ba216f41598943133d25364ea8675129a27e44e3854713a20e4488692810ba216f44fa8f3313dd253606689d50a9e15544d989c50dba0e4488682090ba216f415989bd12870afc82c4391819a006401f8041076e525c700860d04ef4ea42ce86e30be9093e4c78087003219d412783b7072225344a18677019a500c30b82b907d20afc4ca854f0aaa26cc4db89b91c02196413b89bc932b11742338989132a26642a583810c621b7c8b2898d0b7e38044cf4943929a19d44c78087049e0e444a18989186f155c4b3494d931e021c1278019076e50bc48789438cea263c043824f072223362ac890a872300641db803b008226bc4f489df07020e444e3942f130a0e6c6ba8943186e02944664943930a102c02084a513de11ac75843918dbe18c41c083ed0aa6151c4c289d1019a11742468467072227ba127c40b003219d4382910d0ce23b4c10487e908ae03349628fab056608e4307824f0d1a449c95b93f3109a071418e816d0d760bac3678f190e420d0c27b85690a52507476d894318de271c95f894c9287262495f894298df155437884af255e26da609d05111212ef6a2f943896ff00ec020949295ff18a439e49d58dca3f2a4e9c04f009a1b3c3608310931f013c025804d05660c1c1af81ae857b19dc30b82bc90fb0dbc03487ff22060e723fec0eb25a50f4e07687fc871b0f4c1c6482d82ea0be443e47fd87aa114c25247bb844a0c1a3d2cc0903691d9e77a8141259e03347a846678cce4ba21c8c5bf22c907de0e2863b091a45bc66f41e98d760c220edc545289214fa029c0531965069e1f08b7e80a736940d380530c3618241ad835f23b1014e02981db256610b490381a706be33dc06b8c96823300ec08c41db9b4a069c02981db03d20d7c8ef8c9101b233ca0edc9cd034e014c068861b00460d6c1af8876834f00440d38ccf01b2039464783911985069e02981a700224a7c66941a780a6076c0f481a683b7076c0088053004632e466941db802232d408380530afe161466780d901ca323c6619207219e09640088cbf1ac2330403081db22721eea0f4c03b0b0a160c7dd4053991603743b387a500a6470476781f719e232ac06e8cf509b20ce41b780d319221afc30886cb0d9a1adc3fe810b196e041c0f4901c8ffb037419c837d105907de6d28c8b01a600440fb8d6106be323a0fbcda500a63fec3d291c11d9e0044030806500c60ce44c7835f19a233046508ccd06de13641d0925b0ffa00340fb498f9b4a00441af8ca880a7322c06e80df0022333c0298cf28f4b322c06f8d21131e322c06e80d31922432c3d2816907c21d9c35f86cb09ea145a4c7c0530f4b004466b4767991600443d287670ade15a466947a58d7e1b2c2778c8b00221e944c789d515fe274c654856d19612bfe668856d1a49275619c837d0c32182421e856d19ad274e06e80d300220ce42bf858113a6323c6618ccd1ff6358426c8ca1177a0e0460949d38ada34b24c7cc8b0ecf037406980df00221d9a3d2cc8b01ba034c06f80111d9e1d9e6678c9519de33ca0f4c7610bf2263c107417382d23eb2029c35f1b490046032833901b603546759093190a31bc7fd8d61191231ec8658c8306de168c0088c7300a631d408381730742118c8e24173a196136c64140538672432c641836f021631c426d925910b5004606d909319d632147fd8c8901aa31bc6b08c7b2196320c2d1805300961f540084053867215fc2c0803f00a6274a008d09301b633ac06a8c6f1ac231ec6428ffb1912432c64185a30c361b342c08c75002231f419f8b15064e31fa029c58918f10046008803d1a26424c06d8ceb01aa31bc6b08c7b190a3fec64490cb1906168c19c81e918f2162435f86110c361b342bf858118fe0d0458a80c90ec2275457f401181b6) (ReplayFast.packedGroup 6 0x3f5438f40758c76177c956407382a2135c75c8ff510b501060c592cc807f1b747a79304807b00cc06d921c8077188421c40318b7a191a009c03100261c0449d403180261d7449d401f8e5e181200cc63d0d29005e334848d22ed004e34d801304d200c44984013803e2314009892d0582234a009c01f0d3600c401e8073003201dc17489d50e6600ec0098017007e010403c893111a61b8471e8d6928da098c7418e690be20d3c21e8257120e19248328f37054d00f64ea892280631a6c01e834f0062192c12d403180ea1a6c01e834f00ee007c03c89d50e1217dc00c807305d200c4491803b007e172471d8d6708be399a018c0310d3501d634d803d00ea00c685a801f003200c40be899f0aaa26f203ac69b057e0de401e88c500320b0485a803102fa236c2aa88dc807b1a6c4628075007a0afc160837911a501d600f892c807b1a6c4ea88c51246454c1ab8902803f007c49b803d0ba200ec03a827704be35bc1a788c50076240c1ab8d7284ef174401e8075118a00fc720834f12060d5c7214075807600fc12e403d807a0d0c34d8fb10d7601d448183430dce46144878555122901d601e85d100ea01cc03b8079068a46c201ec01f126e01d401e804100f2275413b87551bb23a5c4918381098a241c7508f830a3d09de2e8834f04ee241c21ec8c50476198445789030f2a4cca13bc03b008210f49d582768f2b0d5c3ab87c68ba3234c2e8803b007e21223aac63d0dc21d322e8c5d10d37007c49b45d186a6234a24bc52703050a9e21e82a686f30d4c99c42698dc2429a00fc01911da007c314865306f20b0413486dd092e3d6444488430d0e119c01d80410ba224541fe84390c1e4e4a2e8c49700321554018890e86f309a424b83790eaa174446e869b11b615644668b7f11b11a6e37384968ba309a424b83790032155401888da881f0afc7bf4379807600fc124834d235109a6483801f092e2314830888910861f3431486530cf61cb400c807500e6010403b80790ba23e2c17488ab04760b041bc868704d2103c2088ced10ad174600f8497118a418444487cd00ea01cc03b80791f16234c11d82c106f24cca24bc01911da007c314890303b20d2445741d986ae0762196c8930eda453a152c6652721096e12491e283b308fca434105868e0cb200fc73b125a125c00f863f120e125c39d801f0c82234c24b8041054a0c744919061110e206444488070e76007c31286dd007a010434d838128d2076412d8de11d1616f485887950e4a04149d04497892e17443748930892f00ec02088930eda418448393ab11261db436e803b007e010431f8fb70686256477788490c4210e424b908f1a16154446c45d190ce22d446b8357007601042e893ab120d17463aa88df12a2250437385d1129a204246fc755003201cc2ac85511a1607149de81410ba2254a45ac0190076010447793ab11e2155c2a888b511e9235e00c803b00824f0c7bb88ef0cbe4eac47848678032219c9e188ec90cf23141ab9061110e20e420586dd0e760064433854311ae00c448148d780ea00f402080790a364f22433c01900ea01cc009807910ce146c48785590a9e342c0e28579091a033c4a0817d0359219e00c807500e6005c03b80790062050425b92cf1292219c28f87110302463c18992f6918b006447648b5a8e6342a3f6c141060d1f4e23a8eb68d0b194c34247678c7a507221ec649007601041fe85370879006603a807300ee01e400c458d8b1a10f236bc6290e8916361fc84a8857b34f46df81871b6d093e06682bc8333022c0698fd7017d03d6066867705720acc3108209292d00664c78087003219d49118015049e050407a858d0332147c34483b51eaa0a9c4c289d10a92271a153c2a7136615444b64199828216343738675038a06ac0cc818287231b7c8174331876a13d213bc90b0aae24520ccc5090dce050400c803f00823d541da910d215216f435d92f503323d0c29a835526120d9c15f893b121624dc496865f22250666886860d0c4216848a082d70bed03d64c78087049e1b9c9118015019a3c3407a8767030503d612780cd1e1a03d44c780870dce488c00a839104ee1b5ca01839503323d0c0c141998cea03347868141035e24ec47e81b302da3ea433b86e70a7a151439b92cf096e18f437082d720660c743a682b905661f4c8a38343047207c417588b503320cc405289068663235c3f688e2833306643d389e30662240a45ac8c5116a1fb66008fe506611b5e201818284ef033433b84ab09d2060a07ac24f0e0e263c04386e7028200ec0209223002a03d406693ab263a3ea478682770be20e4418e830b0d761676383871e8723147c967818284ef00fc020864504ed03d61278141131e021c00c803f008203d432293a90b3a1aeca2b92ab1f4103d600a9223131e021c12780f50b1a13dc3838141003219d41c8874f0a1217dc88683b509ea3da436781f11ede0c4c3f688df13be27bc4c289f513d2195436b48df8aae25cc4bb904b12f91fb64db89c7137a26e44e086df0b7e50ea1c8c58d0282006428f8689076a0e42344d10d04121c6c18343918e0e050427a86cf22fd0a9e2a5855712e103d62c687070dce050400c80410cd618fc1c880f50a3e35541da84f51ed21ae436386cf0d963dbc38d9411003e1a3c153874b08421a2207ac7ed0ad6))) (q (q (ReplayFast.packedGroup 6 0x1916322894f0db6226413246db8c6a00e427b850912ca1b7483d8819038a221c39f83431e31191601a864512d614cc0e28575219237a2322c64511321b8c2aa89650a121be40e287210b3215e424c89628d4b1b8c2ef9335258625dc2898be88ccf177c42a41c9913e1b740e482658df60c7439086bb0e4a07143a1942b132a15e20e4c31d113e00dc01c803509ee144c2888509132612bc266881b038a1d0c3e68365130a25f44bb834311ee238413289d6821f10d420d810f0ab2155c4c992d11369043e21a85590bfe043c288851311361b8c2208033006a0c7435a85e712f207241b48985281e03c47838d44864b16f435a410f8bfe226c37d86e30e421c7419183250bca021c4c0810e8bff142437c86e31fcd043e01c8339006600d42bc80f31a8a32340879044886b106c49489d9086a443c4f989a311461d9c4f886dd0bfe2064443906112b61d3c4df85571eb225ec0098b788bff1b744d1855d00b6017c43f89bf0e9e256c31a902b2882222428288071046079441b855a886b24a43b389f1086a25ec2ff855913e517fe4bd84cf1032221c2a99061137e256ca409004899f1b744ae443592521d9c4f884cf12b6120c21a89bf0dba21fc40c8887211e15547ac88e513e6199c5bc443592521d9c4f8841b13b2133c4ad84830c8a134c80284350d82257c5b6934913e64e7447d88c70fca251a267c6dd12ba2064a37441b92521d9c3e586310d4a27c436d8bdd108e20744ae86310ece27c45ee8847103a202441f881f0db615740198039083610540f285ff099d1a963e5892f1251133e02c805b00be017401c80352882133c28286a5104e1fec001847d0b7e16924e1c033007242b24aec039006a40e2497c92f0db618c45ee88471012207441f881f007200d481c895d063a157402c805b00be0174019803908360794a2085ff09ee141439288270b7a000c2d2495d8d4a4de2497c767125e1bbc88789f6925f1d9c01b90af0dbe20fc423881f103a24bc61b831d0e4a16f437d87210d7619642d381f1109924be01c803509ee142426684af134d1f2e4948767125e1f2c4ae89c3186f1bd44fb49c39386269c2848c01863a050480849c3980215544e14c018e9e269c37a89f7038a41bc2ac897e97e31c6c1b54923863a0d8a3e5c037007231723b3c92f0ece244c49187cb006600d449088ad1e3a0d0c1a790ab02de2402491c7cb0ece244c019803712451f2e94489048ecf09a494486e10a6a417c3b3941d1dee18941a1834f11a224144568037120208f413587cb10522484495858f806e00e42df858e8f4f11d420a469f8d421a7c019803502de066c8dc87a68f53066c3d4881910ff12c49bc41e5806600e4998407585c201d42ef81e50d2e21fc4d78be9864a1c925eec0370072164636d859083ef05244a692371e61004e00981f6978f004c672433780260cda3eac0130fa92c060098b0096ff004ca5249f9802649824fac0131df527be00992dc93d3004ca3249e1802641b234cc0130d31277e009942893ab004ca0a49d1802642522ddc0130b7510260098408938f004c5f849c580264b6a4e0c01327c126f600993449373004c7c849b780263ee24d9c0131e4526be0098fde9353004c4f0499f8026460a4ccc013242926560098f16931f004c5ee498d802643524c4c0132049261600990309303004c826497d80263fba4bcc0131fe521fe009887e92ef004c790497380263e6a4b8c0131f1925b60098f8690f3004c43c496780263cb2017c013005d021e009808692c7004c78d4959877e21f24abcd6f04be390204fc013013d25560df900c92a712f425b83ba92a3004c1f08fd0929b052409549498df2506a4a1c62b26fd01ce1e68072887b054c21e47c384261f0a3e0c55d17d11cbe39787c092830d645e3493b85aa529a368c5850da124de36c908a92630fe4a3c492d8dbe516222bc67708ad248e3189366923b1b548ca49158dba41f2487c63122cd242e1df90488ffb0aac3fe44b9897240b2483c653286d02fe06980be92070b440fe82b28d530b841a692d687df1aa41f748fd8e6235c247ac6eb20b923c63978dd691df46cc79a48ed9dae43e2475c72b2719104e397841291c718ac9b648df80260f941198fd891bb483c2b1937a86eb0dd492848db882217da005c14501fe136c00591ce80e7157c03948d98696289246bc3491f9d234e1d788aa919b0e0475a48c580a2013425b929a8ebf40148d283fd0e9e419c3af83d507ae3cec21b85730c9a49f245ac95f275522be7e98eb89157004c2048fa090cf02449234849802648f2408c0331ebd002e3c587f90182002c1ce47c9878e00e407181530ee51e5601980d30ed51d76205836d07150c7e18f90e0854308ec16082a10f924cca380c63902de08f46eb45f580fe01f42fa46e780261b0438e9287046a41c234dc307213a0c2a323c0cd0cee4152302d1a5245917de06d8d188ba300d40198d3882ff004c0bf935e89a31bb427e918685370c5c91b812e85330a6c14c8e5c8993366c6ca82971b450996316823b05820992262cdd9032235ba22fc0270056060a21ec1871e7d0cd60768334815f193412580af05150de60c991ea854f00dc85b403d830e00f2143c14b025909de268869f0991096e3258287051a073c0f540798026021c7ea82330e3d01de00980f91e2e) (ReplayFast.packedGroup 6 0xbcc027822912e2027c04382090b5a174c0e086230e86095c9d8868a86571b84850831d0d6a0504286850f060e0cac322c04f0452021a04fc08703821be40a08743130a1a6a02ec26900ba50d454e405d84d2017454f809f221e2a9a04fc45704d20d3c549841b15460d0c3708653013e2a441ab823f0eae217c18e86b5099e16f4550854b0c8a2a6c8108a94813f106c134855d11aa1b842a58a9b2042027c98f8a96813f027c250405d84d2106c370805d152a408454d910f0a962a9a02ec5870df2102c77c8aa308ea0e04205855d1d6e3aec250853d037e2a842df805d107a191240dc1a106cd20562478489010d1fae3f588098a96153c59e47eb97762d323e8cb650c6318c45ac47cf8aaa155c52347cb94d61f1e52a855914911f0e23a846914991eae5378a3d08d6292a2f8c56b0a2d16261c08831105e201c40c90ad032e24b222bc6e108ae1ad2131c2630b122a7a22bc9230dc21d343038f1d083608cc22b85f10dee4e143d54457924609a420d84570f8301fc04282e88f5f381c70686811c251eb60cf85308d13158c2b08ec688af3c7420d86e121421bec18e86b520a6115c02686888f570c7422b47a9863a133a2c5cbed0b151e9e0af869a802b488c00a81828efb021404085168b17162c3e08c2c8e53072c3e1441b8c7a106c37090a10df60c7435a90070efa1a6c02687288efb0f9418e93e7129603dc4d48169060e013c5bf47678cd213a2344c3070d1208a42f84755a5c24a5a394c6fb063a414c37086b52142106c803871d12961d0c34d82e7026a01e238ec1bd03822dfa37ec48d0af10cbe11f8357065d180e7ae834f0c063c745b746039eba3b9c5ac86031652105c5b282530c63151c5a546039eba0d3c7d2860f1dce2d647c58aa70c66161c7758acf216a05b47e2840b264a0e04487863110622df440383930c0642b2318c6570c6215ec7738f5d16b24c5c4788b81047609a4553433b8326357217cc2f902ea0cea22bc45706c51b6e11d87d08d63007c35692be8d4b020c83f469f9bf210446a346679a8a10446f246458c5611d49ff41c3a92e18844b98203258905c60e18742811b02340c7817084e703cc139921124c918be01980dd0ef117fe0dc8c09129917ee0a585051fea0a1a0dfc4b7037d165e4188835111e23f22c8c1652481163e069937b017d133e37b85d30dc61c7a266c3d508a64a4222bc6e11ffe1c8446f836488371d5431e841a886b0d3c58b441b8dee175c64083591ffd105e1a78f82881f1bf499d440582ae47da1d8c16f11ad0cae06381c1035d09dea158f1101961022135d47b0811099e24891ba83cb3bf491a41c98402176439441c3a85625da0cec7050cde4e140ce41bfa1463e5c114820707621c14337938513c213ac9cc813f02be25cc19b8464833b3e5c1d88141040e10144c484f483371c1407ac66f270a443476982091f520eb407a80cd258a115c2308251132a1024a1540c982823b4c104867121520ebc20480c926ad01d60e081bd010d017e1609314806f016403a805f069a00e40198037006a0c7437d82f10c3e46bc1858f071b9234ec6e384310a89017e48088ad125201d402f89350686066c0b6816f033a1cac2be80351236244c1fe8ee1121a1bcc36e84af0d62431a0cec033007200d4175832b063a1bec1858f071bba34fc2188dda833700cc01a819b0f561ebc422888d038624842fd819d0d421cfc95e86291255067601980350fd5017e03a891b0a8a24a403a890503920d541a181e51242017c0ce81bf13d5079601b92bb03ca0a0472541e5806600dc01c8d5f0b2e35e20e4c35506860b8432081c9257a24820e4c033007218c40ce884710522024443841503ca40042338c1112fd06760e1893480eb0d0c1a78075120209a40198037007200d448288ad11a2246c771823d103209ac13b87cf0f5a20240ce8565082901d63709021122622b403a890080bf017c8b1803300721e9a0e1c037007218bc2c841bf9ff24002089ce4d1c8e168c71b410f87b6129203ac033006a05bc34f87a880bf189c2c7405d8dbe455202dc1bf0386021a02cc9290ece10d402c8c37086a24a43b3841b00b2276c2ff89a700b64aec2de85e70ab225fc453897909ee266402e8859072a4b8a02ec039006a212c40b827680b724a43b38059086a106ca1689da80b310d420d892900b2016c37a89dd115201744d6850904c9017637a86e30d6a017431485bd0dea071402f8983099e15e440d84670906201c9be896080bf1b7401c803510e2212c40b903880bb16f4328872b0afa00e401a84f70a121c6c4d686dd095e1334379881b102a213c3be85a705d607c4870405b925215f437a872b006600dc01c89dd115227b42ef863b00ea199c36286a511d2260c47f89610c6e08ec1f591a10f8e200413392df082d016621a841b00720ce40198035021e072437186450cce016402d85e700ba22844dd8737063a1bec39081c50e86144c4bc811301e2048c6a2405d925216f436e81c50cb2103c3a1405b886a106c95d81c880b310d420d810f039219142ff86670dc615742aa899d038a1ad402c805b00be017401b80390b7a1b6c38e80030f6e06e471485971c291c7601b80391d66165c72346db8c5224a432c86ef00b2016c02f8039072a257c2d28e2910963d940dc880310c61edc4e193e527f1)) (q (ReplayFast.packedGroup 6 0x172e33d85ed0b9524ae4b9845a8b97246c2e58e63122f246c48b48fd81c223f2493c8fd01ca03746ac458d87c21632491cb7318622a7a490c0e3008a051c931925e923f136c083901c91db038447648d191da0394468491b843e085c10e84c11c7d246648c8e73077e39da48cc3cb078a39c248bc4c1122d2176083923a89830834260885c922f08641108e3a9227013c112808691d323a45b045cb8b9e172c2e38c528647012c19148db9c0e35a446d8e74921f013c043490d820e48e2484c9091d960f1475f4909879e0f04762490581a6037c6cc49019b3a43d46b448ff9b3a482c73c48fd91fa036c0718d6491fb354c06f8e1691f725cc60b48e591ca36340698d5291ef012c073808691db437c86d8d9891d3170c62248e581b6035469a48e187ca147246bc6290daa33a246ac3eb239916362c684aa91a3035c6c748cd829a06d2463c5c90b7e2aea454c0d701ba34ca453c0c10f0a3322451c0491fd9228607984aa913f1e3c3e4489b801a341244cc6e31dfd1b1636282d709cd1fae2a7854714d51f463f587d0911f011401a876b0f2e145c269885a911b0f5c271815f0a391af636486bd061521fe0b4924090e31e5c8f4446989ea0c644fc4447888e482c3c6890a84f3037c3b587770f0a1e0491a846901510426084913e816f09e405b485d90ba21c410f82111cad21c642e8e4f042a398a42ec2130442087472948479cb20844732483f82be27e241ac221272920a65868b4b06ae2b0a40fc14523ea47a2402d087005d200615e819510b91fd61a992c08fe33b4c3f49067005a4bc23e9c18d031e34e215ec9cf05791ea60c381851a89002e226800a8ee30f04222800a8eab36742238e788e9711242228da88dbf086410e8e3c84bb09744ab46a58a96295233fc3db0955190e0d289850565166628885988bf7060ca3f802e8ba7430c1d48207010e16dc11a8308820b08f408245ad8c6e522219bc04b066d0e7e1b787f10fea445c1cf452f820e0f34a2f85fa899f088401a814f22210ab6136827d0559129607983db2485115e07c868d07c6129220dc0ff23890a860b4851684d3020482040218dea008204fc55717110086267802108ae0d3c1a182690dc2428435a84f70b7a106c04f8aa7163a28945b290650c862ca482f857b0a6a2d6204fc41b00421b8404f82a10ba616b483285350a5d174e59f906516410a8604f841b099e008422b834f068609a41508a15167e2a6458685350af62cf2150c457013e133c18e86fb20a642841a7834304d21b842d685350ad215ac1508555142d0a8635a82a10a5b155458742a18542155454d42a18a2613dc2de84af07221c24052857b1226246448b8b4f0bce16643a18979158a2fec0688357054235ac6bf8d57042611cc7a3409f88361b8435a85bd214213dc010874b20be192404f8b3f16b6174c592409f8df6417c04f86e10e96192418e86b5004209a42968b210cfe14be2aa8b228a5b1b841348457069e008485084cf20be1d2c3248c350c1a1ad42de84f706861a942968b4115322c341c88381014a15ec2568d79167a4bb4297452d88ae008485084f70dc21ad42de905f04d20d3c18e86fb099e027c3528343095e0e445898927153e15ec2968b4e8d4b28542e98a1a8cff2424296441ba1420c7437d90530042157420d464396de2d2c59485d3895e0e422d6d0a1063a1bec82980210837145c0af81690836020476b82690e860c1c17482ab1e21166628989851ee114b60e289ef06d21d542bb44cf8042106c3708b7d168a428435a84af09ee16f42678391164e408429644cf8dc2008420d8b4516d24eec2ac8b35099e14b62aa8b52899f0c7426786e10d6a179c85083e500421bec810853511da145c0af931f0d3510d629a852c882b36e470181911a99104e52b855514c90cae572855515e10c960c581871b810c8e075808684bf03a4075836883df0134027830680bb468c0d881ab01d2021a010c5ad004201748878b2880bb104c2d680210656154458f4021882616b402e86f908ae106c13486e10c72008477c81ef0dbe0e04191825f143e029419290ad16a63bc49768d7a84bf017420986e1004207bc1c086df08ea097c0528415064b2014414832526d5097e209847504d2106c02e85ad0df21b840108ef9013e07bc1c0855d1166391475b86a5256642846bd850d00ee097c73a43238702157425087d30aba12841c083390e66287c21a8b35014a1cc411e846928a635dc466864f01721d2490841ef882616b402e8457069e106c5898a1b065608f43988b6908ea18e42ae84a116623e0432a83eb1002347c3b8409f84d207bc8b083231ffd0086209855d0b5a1be413486e10e66190c82f85990f5214f425b90a1063a1ad4368850f0bce4c44010809e8827115c1a78413286a2c42209d435082515ee052862d047a0fb49a6816f106220d440387cd111e1064999867f11f9104e02e823d0b5a207c5928a190af614f45a6905f269a2d6c20988308af7115c2d68b2500ba207c316823d0e621be41a1841b0dc2174c5ad857b0dbe0e0419c935f05d620fc0df8ef116ba05b49bb9154907f2c9459790f10caa1d6a2e9c91f0df21b842e9481f88362d7a2e9c6430b321ea4850831d0d6a143c2f3809e8b5b192422b834f04d21b8439990a1063a1ad40a08f6f0a1a143c6d2830705ea) (ReplayFast.packedGroup 6 0x34b44f544799c2243746d7446f8092010c6d3443d829e035c4ac43ff94e237a44f98e9083531f84399803d0042487c1b481690a3e0d4c1f083dd20e63c94862931907fe19243114137826e06a21c8c06b26d10dd607080e31cf508de04880e711ee475c9038f29056208da0fbc6130c3a119201ed0c9007907863a286dd27bd00f61ba803d03c207964648d0a807b00f40f280c700960dd421d806b1e82143428786f9010e13cc1c881a303ed0e4627b84c9135216f44648a65147a29b4258839083cb0dd401e844109a6117427181e4807b0dd40358f41087a11bc01e853b257205a4548403d886e0f7428f816902be342c7198ec91d223a046c28e111bfa11e410e803c88df0dd4035846f0a1e14342c6837500d610dc1b481a3060a01722c6c37500d611bc1ba806b08163b246d78d85152a5232279c6e30bce1c7a21ec3750cf6417c010843c88df3b2454a846e887b4d1c4d4437580d619ec1f0843d23460da40b480f70a3e021c4cc86f906ea068c0658453060a13d42c686b90d9e2624307871f0c8a08bc0ea437580d610f433d836901ee26642058441152a270a182c6f909e61c7c2f38375060910f633d87cf17da128420588a91c2238cc6f48e911b0a494c3bf843c938b41ac92284f48f9f0f843dec0f70951166e1ee926e80d701ac0d0836883bf4ebc2a4406b80d64bec0ef8f9306d1077e0358ef50cf64bec2508177234e077c33d84a112c207860b492b91351077e7a186210c1a4f4425b850d0a1e2314a0e89c506aa0a2c0f08f0f010d01ae8d3806b243e1f3c049927b1e5209d43a8921f24f6096487e8de91d223a04725821d03be067c40f8dfc83bf34bc6f48d2d0cf6134c71981df13ba166c6cb910b026e114457841dfa5724d1c0af85871bfa077c07f87bd23891f3e035921f0f9e2fa40b4851f00e202144ef4be980d61f3c0d78137826e138ca13851e860b0c1427a47cf8cf601ac3e7905f268e166c4d447cfa34e134c3e7844106d2067c0f247cf80d619ec2cd83690e5305a495c89dc80d72fa40358743033e11048d384d303cb36146f48daf1bfa079442d44f38df21ae413084f480d701ac01084f30a1e143438491a70e8607044ee86450e5248a43e74901a25224025fdcdef20b63742279c67b1fe213ca5f6c0ed09e5130630c861108c1086e260821a97d304547b74a71919a06d40a98dd2800300048e240bf817e216a525c85b0f2e1ec446640bf8f321e747f1878b276e0b0405f4a49828206ba2a4ca4b0a92294c2a58a488a9315242a88a6a949729c4525855714c927de75e89f71ce92f7685e81d3220d23be070892c887710ec88e860b11dd24b610e892c922f245c3dc4bbba1fa4eba5b9ce7d16db111473c41f79bd23a447408dfd1c2204040fb4b6993d63c925b3c3f924e92d7618386450d69270e4e18dae8f9f3b246f48daf1d863a046fe80d70ee11f1e5ae87cf0f8d2d765318a6b0aa6294a5add2fd16b6155c2aa8bd696b72f94598c559180d2c9e2c185810c321844a1947eb8c0e183c15a46a588124e92209c41314e21fac531441388261fac3524b259e1241cc1a04877804a074c43b4b1f9c6636140c38e10962f0f948d585ec96270f9476a4993932638623a5c74b293d2bc66f48ed11c663a046d78dfd1d862a84070800a95cb0f842b79120957724246d58ebf1bf239f406b800a81cb03640728d9c94e743f40d448ed83c223b2463c8c7153d037e06e80df1cf9241606e8904898b131471049d994e626023d4cce30f5227646de4aad9a8e06446d948e58c5218ac52148a9915223920cac19503263512551c14d028e36ca550c3cb078a3aca54bc14d02a6375229dc67b094214ea54ace111bd2062c6c24a918cf612844b04a779b0e38d40c88dea94e726ec0c889b494ab29541b24a57832235a252ad41f06d128e67178d7f032237924b0ce331b0a3b244b08de893ef1a0475b49f39a2a392a4f8c6811b6127b60c281931c1527ae32682750c4527863bf85f68b47168c74149dd8a7e26a2454c0e11151276e0c5818d1add27660c88d5093af37fc6f786811bf1168e72a85a31cf123b632682470515234647688d0939f373c40f8e608e530a647258e911cbe1ca46fe453b8a7626a24e1d0f51b0926fe0788078937735a46c386811afd1476038806d0a391eae23787ab1d9526d66e88deb0d0237924d4cec91d021a0476849a792fa0d524d1c27b263526769e38e3293330f842554973804215123e9c0eb00f113263e98e3285330a6426489731cd9264e6e881851c0d26067958e1892ff0aac18348ef886e44d41fc83dd11de0dc422d403b8c1e00ea4bdc2f303a64382402d19105f220124b9c29f1ca125c68d781d1061125ae12389ee92c30644237491b810a246a4aec07f00f6146a48dc0810a35245e1e083cf1ced16362c68436900309f46a5421b922e246c71c821b1cc51f4e6a78dbb030e350a15ec801057a1f4c6a48db48acf24bc47486290ace1d12191c23306450a6614c84c8851f182430d828e92b7244c18347c392b61f0c6e1495b9ada06540c98d428f874cb46ad47ab8cf6256a237c67b0f561f0c2378a3892b729cc53b428387ae0ee2138c2710505255e3298b66929f05347df49478f0249b249ac6290c5a2ab2497cc5b264e3152496c1532461249e01a80390066350247ec8fd124d))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc3a490c90c4626d41fc80ac817f26ec4eb84d3130223f43248147234e26d44ec80ab8e8a0e22006c4f5096e14fa002c0370cf6143437c850f000a00346c480f70f9e4a541ad842700421c7c1ba853f294227a477889b9010e23b4899400d806e25cc01b8005001a138405540ad83161522055c021033e076a006c00d000a1be427a86b900d30d6c38f400d93ae00dc002800d219226d4287850d09a601440a28045006a01a473e8e831b3a112407283cf10b61e743c58779246a083490289ba80d30514022840b006a01a406b80bf10b626ec3ce877f042e3b2a034c9f11b55003601081a122f614fa002c50f0df2143401b867b09a6001427084e3001a26040cc90c90cf626046c4840b084e02ac4548e250ba235746e28e351c3238b47148d91043e1134034839f023a251a055c981066e083433d8bed088238942e88d5d1b8a38d470c8e2d1c5203741cf80ab0f02053c08e8e1b015a08b478241999332128407681f70a8a1b841808ffe80d301243b980690fe61ffc0da413783220e2494e87b3058e318a055c04912b1003633d8037001a001427186f90156266425080ed03ee09d47ff85448227361c7628ebd1b62242c045878d018102ae33d850d006e00346c490c9084e249c205800509c6143c0558dd11ad239e473a8919029a064406d804912022fb419b8441041a21f2055d0c9084e249c271850f0156361c6f58ec51d7a05340c88049077e4a7410682c3058e0cdc0cc8db08157038421390c9124e102c27184d31542087c08980ab026e01243b587730fee1fcc0da81f59af606446f041b586de445c1d041379bc606446be411389c2053454b8ca7022502ae10f80e1026e138c27087091a3602ac089c719060102ae070892d1d19003600284e3006e1be4864850f0a1a134c006853d0a8a1cdc13a8ffe801f02d404b8ee080132424004400d921226d40a6803508160034218842513ee003c73e8b731d0639e40718563073e4d2a007c40b01c2003c7658ec50ac61114834400f8816242410f86811a463afc024887d06de1dac3b984410e961fdc3f9823711ee0e849cb822d044e044a006c909136a053401a89bb11fa276400680091cfa2dcc2b18916801b3b2c76285631019002610f8681026e3afa002c0372192143433d84d3000a26046f68d890f2a109c2e880451aba371471a8e191c52051442d821f01ba22da002c433006e19ec3ca850d1b1243242698005001237446b4819117f50026215842711321434864850f09a603840a3840b0cf636240048d871bd606440da400981c2051c022867b1b12109c493840b043e1e0c3dd8d451bc20f2c3ba87730ed61f147f187f30f2e04b4004800d001e02ac8ff838304b20b046e585bf1c5607d46e647bb828e011442d81910f3a499c6bd4795933203b40d7478381c2051c33d8d890816109c3c181b51a891e0e10f80e1028e216c447879707961ec479f8d7a800b43245518d471bde036c864867b1bfe2ab410f80050f6e3cfa002c0330f16228c6fb80050942133422092351b1500163c180330816109c0548df5000a499a219d0c9136a00d44eb8147008a134c42d879d0f2e10cc3ca82a79cfa3a0c07183cf0ed60a9c10a8e3d1caa0a048d747958866275c26990c9136a216c3cb87b1028e23f44ec81b70ebf158c73e443393ae134c01b90c9136a216c3cb87b10f3a00d40a380e10ebe275c022877f1d96085c91681ae842f10c421988991d7a498c10e82171d263934140919c8eff087c34088a30ef23afc1e589f7086249123afc1471376276479f41b5836a1d163d887b30f2e3f8c90d812c8e5300dc363c0210d4f3dec29f46499302134c3d7818713ae051c08387a50259185e08391c48c27278479f45bb82d60da22c6c409061514ee06a81b689e7038c46e44b981b63f8224bc0a1092d099e334826688f3051c097405f8c5a017a237c5330ebd11b60218794887b0c643dd43ef8cd250221c8c04b0fa90dd620084b8860b1a9c1f7407787c201da122c24527810bf606d8810856b1b645de42998ca2464a142c7030b7509d617e8948835348445b4403da55613d201bc03702d600f401b8275009614344b180ed035109d601b835b149106a638d89a8823306bc9818111005d01ae0a08dfc807b4ae428f83e1135100de86481a900d63d0401b803d0e5200f401b806b09a626747198de91c2226a41ba8a9702024ae40da815f0f624e6c6fe403d823200f433d83e11142108c2799120826f01247df4119806e06a401e806b1e8219ec08c87290cf601ac01e803708da04661f091210a3e05a409b4037835200f40358f410cf6143428786f9072203bc01b81a30122046447b9207245a0c141428275053227745b393190c8a0ad48eb429995ca114c90186c709e900de1c8803d035201ac7a080ef0a1e1434384803713ba191414c8ec91bd23a447408e111b5e03940a7821d1a6e1e243ef8316806f0e4401e806b0a1e1434384867b1b2e2284572842f0882468c0d8920509c6083430b81f71e6e00dc2378de91d223a046d78ec3087a3aea1c8c03d00d60e4423c850d0a1e23dc4ce8e33135237a47488375152e08bc4f981b488f301ac1c8846d933a23447198a710f621e1402a8ec91bd23a447408a9708f200d410e846d1f7d0e46286803d0cf622842119121072213ce22a92071a5e) (q (ReplayFast.packedGroup 6 0xfee5b18a1906922c421d0c34900d50e7e1b2831d1a150e4637d9276826f122c09b41939c66064c6f44383a21a070a18fc6290c5a2812112c0f9252e0ba43618225063d0dd658e834917050cc607990fc861b01fca0943018df61a6a171c209060d0b76204918c85b3035445342d389fe13e457542c790e21ec2161c3db07aa0dea156c68d06d50a9e18d8319010d09d61a58a9284d70d1c50742178e6e100c4b5821684bf3a7c2b08e1e846f126c24a8086845b38cc2b08ecc84571cdc7d94227960e0d5c5d742178c823e720fbc60d0c2a1a520f4d09127a5079630d86cd16020d0204bd20701724acc04b846080f3199403c945a834f19a4232407987ca0f8434b403786320da200ec619131e3b82002c021000a01e4287850d118a069c4d3400584a60084002803700f2143c286853f12ee006c00e88c1030602cc091835d0991077e025805108b90746103802e800b008401b8005189a001401b86dd185229bc5d3816f139601e4287850d22da26144be8c4f15fa2ae41ab8637201d069e9e8817d0d4d00de1298036833305bc2074037a2da00dc03c850f0a1a0d640bfc1ef12ed02ae16982d9010d01a616e82e3010d00de0108079006e23140554037800a00dc0348c3c806f01e41ae83590a1e1be42868005068613dc981897d006e4c0c258854b18d62afc36e903d110e2064263837d06ea05040a1c26b061500de03c850d0a1e0d749818985006d04de2488086822718fc9e240ad84ce18347fe409d8e3a1d0a03cc50f0a1a1d0c1ad81c102823dbc35d8b5c80d3152c5a9400997560d5c5824005800a002433d835906ba2144034857f0b0219ec66b93d31a42158c47440698cf621440d340378282503a004c069006e00141ae802103ca01a4010867b000a0d4c05687330e9201e43fe82a9013a14f4004852726ba21ba04ec069004201e400287490e6619ec1a980ad055202743fe804b07f622aa004c53d000a19ec034802106a602b416883e525722c4c935815f0e06002205fc04b0fa502be2db833080d718a40ec4069800a0d741ac803700d215142698e331d223b2446480e302a606e43d8879708f201aa034c06907f200141ae80370cf63fdc9818fab019602cc21d853f0e6e3db405580ad055a3d52056c7c104d2147a055c50d0a1e269a034c00506ba00dc03489a3015605947838121035502ae2a2896080f300141ae8a4880d300141ac835d00d2443c12f8079034a25fc9de40798d4e45ec0d585491e0e2672034c03700d20f74002835d035a507c8468437017e14fc1fe880100f101a6002835d035e0014026815f12fa01a47bd807982fa0d52034c00522da0d740d6941f1e0e14fc0ef40538c524a2c36b40378cf600141f08925224e0d7402980370042147c040873307f201e201bc053000a00dca0f867b07c20d74893840b09a601a4040814302ca02b49d78dfd1bd2361471980db015502b633d9127124a0fe429f873700f303e40d78455019a20041744069800a0f84029835901f2256a029c00502be0f8407c851f02be244c02684e506b207a403c4037806e00141ae81aa806f00dc002867b07c2449c0af8053206a147a029c005006e0d747838e33000a057c026895104560f844be803706ba0d6407c835500a60bc45924053933a361406d83fe806f19ec00283e1124a0d7489383f9085600dc39983530042147c13482a9035900de33d800507c22494778853e800b001402990a50cf602b465183e1006e36242bf85810b0a00840f68d31157a231a029c037000a1afc0568ca307c2432433d8d890cfa0ce42bf85810d6e0d0c27b8113015e34c46458cd90796014c2b3806919ad014e6598045194a014c19c8039154606447df40af8cf6328c1f08d89067200e4308861917920e448a4846508161f3c67d8d311916335c65280550796053409b40ad8cf600dc00292c70d6e18242c08b1712660f9453f86450afe184421f8d93222a1afc3668021015a151429f817f06aa02bc186896c815b00dc00292c70cf61adc30485810d8e2c5a002c0ad000a05a495c81990e2e1c6c1f2819f03822d720dace651bde207c6e84199800a02b40b487292571044e353803681af080418340bf8c16187421c4009938a0022056c0050e8616ec95c40098e8e1d241a980090b4100ee25b853c801f023c279400d94ae3742004c1d126bd00160028009006e0f8428f816b24ba0da2004c00d000a00dc90f800f137600ec02684e109ca057c783888d276a147c4da80850a7a151481b8009033e068c3d689df0f5e18540c585b50f5500264da89bb0066260447e89d9029a0024685400fa1fa003c29e403b806e275c02284d3137615143a3803b24ba0d6c1de83dd043643244da814510b61e743cb862f226e273a01dc9bb13ae134c4c088fd0c92469c4da841b0f2e1ec41c440098ac639f40048eca801b05044eb803b006e001490f80ad130249741eb90c9017e0d4c00640bfa40e49ec0d8400d89a6275c4da885b0f3a051401a83bd06b610c4022853f001a45ec35987030342415c2e58abb01ca1de2056c037008a134c0a390c9136a00d442d879d0f2e1ec415380e10efe3b2c2b181b88077001401b89bb13ae102c26980bf24ba0f5c1ee803b211a02b48d381a1136a24143a5885b1576044c3ce86810f1648d46ce40ada21e00dc3d7917b13ba) (ReplayFast.packedGroup 6 0x784264c55916710b162ac85551715078616f84c9163a0b7c2648b3b16fa0d2436e8f61110e20e432a8629170224e449e84fb112212bc98681e10b7a173c2e6811d221a47dc5678471058a014a2c9c60f0fe1132626484e78ab22c2a264c1c50692155427384c9061a1fa497a802b08be0d54092841489cf071498184e70ace1c140e2930306921b7431486531ec20764444855910862b043f4910d1da64bd41268027080e16f42ea846f10f24fe405c843d08ce24ec15344e78692139c2b3c5591669139e38286dd0c52194c7b081d9111215644218ac10fd2443476992eb049a009c20383d9087a21e2264c34903b218a45a9430d8ab22b7a171c7e9221a4bd497582e3004e117c18683551e0e3c9415e449b86ca269c1b4449786922c2a20dc349161d0b7e37b81c5063a3c643a181ef06aa0b7c16d89790e421c9435d85db061250ac4894413a756257c1f743fb8b860d2c1f3c2c111ad01ae887806a874b19bc989427d86ae09f2035ca1900d62d921ccc64104923c2c78482e1069a0e64146439f8a7e4eb21ccc5411f260e7a06cc0d910164372188d307062101ae59f806b070a15545a6438582fa468c4dc43839d42135c6f9422ba45a1ea2035c41b00d5073e3349097214a0d4c2828289039e08aa0edc7310c0105c637d831d0e421c940f786bb0bd21c740b8406b87062ea45ca81db00d6342c2aa8b9f0ab22e3495e927928aa513a1c1cb6316ca0e0c685413785ae03349f189031e2204da1c1c38303b601ac18e894b03de1c7439243838fca2b1a16ac70d0422055c1cc859283b7076c68542038daa3d844448887109e20e4101424586ae4fa419742038b86216426a870c83b70c741fd849b09922d7c5b18b6503b616f436e86291ec2222442788430d0a4fe415f846727c6080c6068bcf088a2162101c559165d076e329841303de01ac7a486c322a21b4c371884d23320c847b08f4503e207f4101813b1112213c122808705aa162c0ed89ef138e151424b82c3070a0f9c1ca85a9181a15645f542d5819a0e0c1d288fa848b070416a80c506ce139c1aa8245213602c42c5854513dd14ae4e390e483b7076c29544c9863a07bc2b384c905c6443476981350bb617744b381c1136d159e18e84c9221a176c21e44c987f6126e5af8ac71622126c5b144a1a426467c10383ad138d126e31481d916c910f60f782e3041204d4321406b80d6145219dc197067501a60348f4c886f327466344159bb238840c28e0a88271bc43778c0c87fb404c70c432586921b5a035c6f500d501a67e18068860310541928d57030a34fa0b9c6cb0d7e05ca13ed3c31dda0cba059c77d016509b60068e188327064c75240b39dae145c4fc942680d701ac981841301661c541f2871b046609b416b85d70f4e25da136c0b30e36104c38a8021060201ac0af81ab00f60d94119930307fa132c174834d04fa09b434d827729061af479b944f08bd0ff603581ab019e06ba1c8c5af23fa50c2180c0b3059b0f9428b40b380d60b3418e86fb07fa3eb4166806b060206b40658413035604ec18e86fb07fa048c1b28021016616fc21b8a1886030b34035831d0df60ff4180843d07210ff6981808107f90c0637d831d059a01ac180845f028610f676b877d034a27e422e4301859a0c7498f8ed70efa0c02166c31d059910de0ed84c8859b1744209806b2606008416682e106ca0d544dc858a859b0b342c540cf8132033a166c41300d64c0c0108737137205dc0bd898f019e3c44864836514aa16fc4d3835507ae0f7413e82cd0bf6286401691430cf2128429393ae819f03ac0d2897f019d104e18e806b06d1050e981814287fb057c26583fc860327e422e919f034a0c021fec15f04ee1a6c1d6919e822f0f7439b83fd24ea045c2929003081101ae035851482e71b344c785f880d70c740b9806a854b0804909406b82d207040358735054a0cac47083e50bd62752195c66903be0caca4c8698854b0a9428a432b8c1a185434742a580d607040b4832b0342067c2ca81690d2e1b1417289f9054a0c02195c06b004207040b491a316fe172a035c32b00d60f94150432b8dea1452035c5150936077c03589b9086e05a4195835d0826068422e83d70a2d104e2df802103b626a2195c06b0bc21462035c515093610f41ae93e30b7e0d0c01081df0382159c87285b1082610dc3d785a102de0cac0358c2a887b126c0ef81c106c616dc0d0819f087a277a2dbc49b0b7e008438481df03821df40ed89df03460fec2db456783421df44ef449b8a2a159c24d85e1833e0e4224dc51505420f5c43f85672936126a2e8c0210b95126e2c5819f0b7e05dc0bd849b0bf5159e2b385150b9716fc0ed852b0b1516fe35c86c10e3d16ee48180868b6f3a8c7048e8510ba37c22d0cc2d02de2ea22cac71707ca2d721a0c34106a9159e01085148a931cdc306861507fa4c8210ec1ef0b19084e109821d1ca9073e0e785948a0b0b848ba44ff87b247ec32244f389fe5142272c4ff09f22d1a21dc4e50d1210ea272c6891c6113862f185e1010d131e1ed906a86e70f6c1b944a1a532188c4bd802e89370bcc8cc4495860e1bec8cc86450d761c8a248c29704221f6221fc4e921ca117433784bd249e454221dc55f1c5d10de6078c4e886713541e185048837008468543ff9fd243721cfc22d073d))) (q (q (ReplayFast.packedGroup 6 0x8842de85cd242616d48fb8201075a0ea40688277010d090e0d5813521ca12f412142958e0a03d40e2829505871f9456442958aaa1c1407a83490c52076456283490dba3d8444388390e0a03d433793031596224498685bd062616d4250817f0359090e3378705260643940d686cf097e032c06385d3005d05fe06380cb0e0a0eb41d482770d4a0804043409f8fca2ba2030c32d1689016602c873500b201ac08b809f00d601640308be7184e2ffc2a98c42813f01ac02c806102fe090c04f94711749027e14a8555013d0a562ca8b928487090c14a829d853a2d2a0edc6ab0d461ab40ed8522853b154c59d4295848601845ac42438486155c2aa8bd715ba1b5411f83570761090e0308b2d0483156459e417f80d601640b8c1c502e20c743a185130a2205fa0f1c555176907861c0877b103a24da030c061170601842648b4880c3045c030407b85160d52030c0610e56071416f9303265e01ec58a82c30afa07840f18b9d17122b4c5c28b9915a20fac31a86d520c21cf4444884f11d6279414e8aa910d60b842de8f71006e1a5c108c31b135d078e2be872b09ce2b545c88b87176219741f5839b0c6a1b5439f8889109e23ac4f2865b15560a5414e82e11cd507861a1834b06ce0b84549406180c2045e33581c526120b5c9f89303038a00dc18d8355135e4ba2030c06105be045c5778aeb0dd21b5456e865f069207149978ad70c6a20a47b54117838a4cbc3f28bdb1786309436a88330afa01ec60d406180c22b3c2ac8ac080c30b7c0e2932f03c2018403d82c316520d2431a83eb0dba12bc419873f0afa1ab4444888711023194403881913c613ec8ab93d903164e1c20c8445199501ee0e2811700f604d49de41178cca1c149c281c9022d07863f28b3a822f418c4d7857880c3198c11f83490de20d5c87487570d424e3a02cd10f00d6078416280591842309c5ce89ad13622f6c60d89570692018416f8c2480c315f439586290daa170c3758f6111ae2224443884f108620e49c185a50d064dd43868211072e11c422181570eea215c3e2823f048207ca02cc2c503c201ac02c8be7202a30644d58c1f17b20b7c03086250c5a18ac3138ab51782305480289bd03c61ae436782471dd20752030cb9b184626ac03080a3937a009480286cb0d821ae48d28533038a520c78a89b30ae6257408b851a80c31b642e1857d0cbe1cb45e083eb08d64fe4431886110be20e44018edf1db21c344718f9909860ca484f4059858a078403582df00b210f416a846f0dde19642be83490c5207640308bd712d225945e685c302de12c401f88d7123a0b8c1fb83f504220bb4177876880c319642ab8061180d016602c8b9717122c545cc89570c521b542e183251eb101665a2852112ae2d0c02c831480c318a436a85c3064a3d8202cc6ef0afa0d2431481d90dae22244408807109e210c76c94431f320c942e185c70b8a016418282e3095a12cc25a9005177e3e047d788eb0146090c12080610eca0b22192c8891086213c37785a5088a4fe218ac62906922f5c4b489650b860c9446b855b293a247444488370a06084442192b527f10b56601855717a50b160f082c505aa319c5ff8c6b07763b7463642d580d6078416282d505be2de45fc8c6107361bcc5d684af27aa13ec4448887109e208441c865b09ba4c340f8812906260c1a16ac2d517222c5416f8edd17610b5616f8b7706920b5431490d70e7e222442793eb17010b56314895717ee261c4c18bfd0de61b542e188d70e7e2224443884f108620e49c185a50d060b549ba42e38e561b748428324858b13240f083bb062a0b8c16283490aaa15643788be504062f8218ac3bb03c20c54a488559162a1bc45c7849704050c562b3855906921bc418a8203166d0c561a486f117e61b547b088871032208441c84af112213ec49b930d22ae173c2e6811d103e0c5426e87dd06de47b22c9c55517410eee16f806a85c7156417143778fca2bda171c55517c50b0e14183bb0bde0ee44a982c30af10b7e0e28f190e864c0c13285130a22269a0f0c06b03c20ddc76d82e31842309c5ce8bdb181618a432a834902de0fc416f8c252166222444088431056148c355872f10ae4f5c57742e397ce0b8c237cc050aae2f52171c2e3087b027c5c942e385be18a41a481d9087a194c88682090b7a11bc2ab82e3180d11be314834903b210f488685bd0412194c5eb82e38dd21b5446b873f057e221c0e292f50fd620e417194630fe110f656e855715c50dde5a58b4906ee2e5c4d086dd05be2de43f293d50dd22ba4443910d1da61fa441c85bd07b2009c972870f13820c4c21e437785be0ddc5cc86d51eb2220476c88a5110e20e444488430e0a1ba44a28b890ca618a40e28593170a14cc4de846f23e2081c8ae4593900e3e0455492f510510dde16f8705038a4c0c1bb90050a6626f423786cf29063c54103830913664d3c2dc4377869218a40ec83251102278c76c88871072222442186dd038a4c0c2c9837708d64fe42de910d15d620a445243778e0a194c56b8bbf1da61fa47e6824d0dd24b94013837704724d6c43c4593864a221c41c888910862114314834903b2194c5eb8add17661ba49aa946325ea3f342c98bd083c3078403545958ab22e2a196c32d1ef1028e31483eb08d63ebc7c0841901461f620f0c1e11706) (ReplayFast.packedGroup 6 0x840f081c5207e05b4a11845f04220d0c3a48747262209f40dc8af915b2007c579402b804207840e2903f214e0d4c3598211005508f67da8c32805707149f782bd024a049c83b802b04ed084654290fd044d07864ae904e83b714d4201937120160adc54286070c96025c0e293ae8333066c121418fa75e469c58f4017a21e005c58e801709ce2c3200bd10f001201ac00b818f033200840ed8b4b21ae2cec0f09389105e20e45be8b8120664fc427d86ed27d9078661e89c90421076e00b818f033200841228b2b0cbe1cc43fa81e102de4e241f88831168a2d1c54c93590db20d1411e8b2103b60bea0f0c1c5180a262c0f04245802e063c0cc85550ab22f8c4b782118c7a40cc9f893e7046a08420f0c63d05ae4fc401b821127cd066600b80210a6a0714127936f27e1063e00b818f05922cec32a87f516b22a9c0b7938907e2165a0c7c2c9031e1564180418f8592078202cc3450af5007e27d8894802f063c00b8acf1582155c5624017831e005c00f80590a724a247c1905f21ae0d0c59d87510cc608fc3988b5902de4e241f8883103b6215c553863316dd016611f8b3b0cc61cc45ac93890ede01641a18f1d16521dec5b7405996b24e243b7816f0e62016495f877b0d5a1c045be8aa716de1b9484b401f831e007c7c1834306ae08fc0f081990481078659685551655007e0c78661047e1cc40e2824506863c7400f82e305da0784180c557167907862aa81e1169d0bb60108b550aaa2d1a171cb2d02de0fb49928fdd27ee20c2122c357048a1564171816d035a475c16e42e386ae08fc2078b3c848b0d5c11f824505bf15545964245979a4d845d9418f804214d40e2824f267e4f3c35986bb2855005e1648017031e091414e8b58848b14e41ab8eac802f0b240108017031f063c5708aef0aa62bea0c7c18f0aae155456e418f861a2b8a00bc907002e063c594862b06863c745ac934d0b122dba0c7c23f00b218ac16f8b5880b301645e14017920e005c00f862b06860d5c11f8f1d031e05bc199869d11e1063e3158357048a0fac235818f114a2cc20c7c357112e224c40393f50fce1064356818f1e0109165f2883b17bd007e59185551641005e1ab823f120e005c31593cd003d078e0b783ed03c60cf200bc01702de09141ab823f0aaa103c5eb4017802e2ee216fc16f0d61007e2fe82df0c56007c59642df802e2eca164c67b049f14d40e280210aea402ca00422b847e0d5c87641e38d3a076a02ccbb70aa62f1200bc55903c5002600b8b1b00b219cc0044227a7020cec262400980b2002403581b98336093a051cd851d4a065c6f44009802e027c03581c500d601641dd8009290a3bca004c06b00b20eec0518489091e4c0c1538369091a0d9416f8ed50906005c2b481b900122c2411582c8801300241ab822715da2c0c27d911e837312242479303054e0da4246836505be3b5424189a31c4635cc7558e891d5e055406d81b91f7a4a9216fc4030e6e160433782ec8147028c00b809e85bb06ac7838300814701ac0e2805900d6005c1dd80a30af10b26398823f06ae309c6368c67179631ac164857d0cba18ac43d88751086215c40b8683081a24da164c891184d08ae6368c670b8631aa0efc92f18d1047608e845a81470b7416481df01460b7c0d690c904550b7e4ae90fd234e3dd45c1835715990b7620181df0cde1c1483184e908b604d40b580cb075a0b7415242d5833e4662164c56b26e24b640d0943108b907ee77989ef0d9e07ea162c34515490b0e1d485db233d0a964e38878852f1bdc2ee82a48487033498181ad059206ba0bfc3a9054e05fa04fcb57170615545a4401780b219cc02c809f002e01aa08bc48d038a15e40ef895516fe0caa07ac3ef28aa3f1c8b892071169005e24681c50af2045c0b8891b002e0fbc42983d707224be200bc171091a07142bc891b225e077c33485430b36005c1eb805725f20b0c8fe83b6813f027c58e809f0486524407a4243813e01ac16f806b00b2090c1278b150ca60b541628b9915a61b542e18aff052e235a16acb15038a0d0c8a788871072222442186290dba3b9458c42c58dde080c58c424380d607143148059058a2c342aa914f083622244218242858b01ac02c86dd038a18a47b088891086090c2968b0c85871c1418d827729063c440bf840106f5090e33787052606100c12184a10b7a4fe4233845b09d204761d4817f018e0a9a07ac593172d027e02c806b0776027c07a8b7d038a03d41a48629023a1b547b082e31112221c60d884310724dd49c5932a823b03d41718c2481eb093c161824f038a0d2431481d9229e03d44448843023a2b9c2e1949d27f20a5627b93fc823b0d2431481d9049e453c4438839103203d43748653038a4c0c1628203014624a447c8adb11224c348ab85cd0b9e0c4c08e836923ee0afc23b8052849f071498180cd0cee0b544818f11102a13a207ac3490c52076456540d18ca2170c9c185a503e20e54127409f80d601641dd809f038a03445be409f8e0a03d41a48295013e0bbe31481d915850bb6400835485c72df45c084fb293a2dda162c2d505890a5e14b891c858b0d242aa83770c52076416242d5838a4c0c9f984cb0593117c08881c2858b1bc457a820315f103465a593d5110e20e440c866f0e0a4c0c5c08939127a455c9868891023a)) (q (ReplayFast.packedGroup 6 0x1b8c96183870bbe0a9490c8bdc80eb078c03a809d0402025204ec09700ea078c04e8021070a2a645a48b0d122216b456180cd0cee50bc98f89031e2224c41ea8086813b00840f180751e162d2407a909b1e16027207ac349161902765a282ef1619025e03a8095022e078c01080f5013a152c2ae8541155e2ee40528d8525da431404b899c81eb0084334864121360b842828883246632042f580f5063a057207ac34d0d5246440f5409d8042153c04e80f503b7076c5a44203858a2c6a04ec403013908062a58b3c822f045c0dc41e3812a153c03a411780ea078c0108105812a15749fd817d06aa045c2a782010ca624d454c8b49161a20a4082420195622ba460f85ad172d045ea17931f07aa045a0f1c02103c507ee124817d22f20d44367833e83c701d404a855d27f605f40f0d09b0a9e2d245a28b0d07422b0a0e1c54f012906e608c809480eb01d45a54175970623645534075812a01d40b7c54716b101d6059809500420e1462c80f500ea2d2a07ac021070a0d54015816f090a03d20b7c6690042100c2ae93fb02de122ca4c87670342408a0b7c55d080602e401093fb0a8a513c542816f0f8501d6010838506aa02542ae8075019a19dca17931f00a20f5408b89311e2216ea08bd295224e0d9a03ac021070a31641aa80950aba1bec18e811700ea05d40dc80850f821a6c0cf836683730c742ae81b9038206f40cf82a1092906e618e855d06ce09a428b82251c3905d603a831d03de100c39b85310d721b3ca41884d233205d403f80850f8212041b381a313be10fa0bac6fb2052145c7a48645090e4b8a03ac31d03de19bc1618297126201d41748366822f00841c28c5906aa157408b93fa81670084059415d8df60572059c095016604620aec1ef0d3601d409a849a823315743e840b3880602cc04ec66905c2141404e80b9809601440d340b388063e2c84d80950aba04640bd80b90df60c740f7817501661aec20482f30d6a1c841058ed70efa0c1c0ae86cf2006021a059c31d03de1574190919905aa069424d80b3090210ea0bac31d03de1bec04a855d0a8a3bcc0fd81750b7e4a1c2f287268173046433782c30dee4e1405c8175812a15742a28a85289e05bc1168ed7177505be35c81c105421b9a08cc403012a157429886b90d820c7435a9483059a1c8208bc31d0df605ec2ae8545289e4b643679483043a0b540d280b304bd02e6326817b02ee100c39b866f1e6e091c4f789c70a4a0eb42fd842708b5027e04f85570aaa2f5204fcbe30ab2301204bc0b9282e02ea04ac06b012e00240e28021069e105c7c7844b012a07841134097803e017e3398058805719a49038fc7012d007e004801f070a027a014c51b0af1007e035800900b206e41c28175003e00ac5a9401f80d6002402c816f1f16007c08c81db1ec222244218029022e2d1c54c8ac31686170c02f40299f16076c08c8f61110e20e4444884300522d1a00fc06b001201640dc817502de3e2c1c286f103c6155400f820316a9045e0e29303022d05be7c58fa705e206e41c281c5260605ba0dcc385038a12340dc912f01ea150a0bac0ad001201ac02c81c526060bc47c581c303361c14a1581750b7a08045778c21184a076c55b865707cd08060048f8b00d601640f18b7916f61b5437682072165070e004806b038a4c0c1008117905a03347b9867703860b447888401102a1182056c06b00b2081408b82e7015908160358009070a01640e2930305e23e9c7c5816f82de099419087430c3e1f0486491ad0ffa244c9d7820508ba1bfc9388e270a8508162b4818e8407080c5a8420180123e2c5678b8116ee2df4553865d07f5046636a8b46805304640e2930305e21c14100942b0dd205d45778029156d04660e29303105a033432392f3040a05e408c83ad11f5078e035862900b200240f186d50dda3d5c103c887107208060e293030cde0bc4382942b02ea16f4387831306120c2c10082070b5e04ec40a892a82eb1c147d3919f242607441d4820102ea04ec02e41d18e0a467c90983ad03a1078e0f185551701078e1c28b5480b3443c02c41b9838a06e20edc34b1531016602c829d00b215542ab8b2a83730d343b14059801201641c28b5880b3002402c8385048105be18e859904c901660048385165900a62de805e803f0d2c54d4009802e19cc00f8b1d003e2c340358009002e007c0ed852c803f005c3398017001201ac00f81c5207e00a4246863d0cd24f2c9f392e9057e0164a068b29269a20c43e69365154d01662aa8a9916422b0c1a2863903c500a600f802916fa00ae2aa8b448053071481f801f005200ac5948059154d00ae010816f214e1b945948b81262e2dba014c1c5207e00a42aa8a9900b22c82014c021214e1b940b78555168e2d0498b8b20803f00a400f8b59004207840e2903f005602ec5a9848d0c7a4f9c2bc8ac521920d5c7ba402b804207840e2903f21360d4c562821106ae4fbc16e40298a6a4dc40e28021207e15d40c7833121fa25742b9401f803e076c59e401f804207840e2903f003e1d442ba80bb031d007e0ed802103c2071481f867b005600a4a11845f0422007c3a4874718822f14988823c8053071481f802103c202ec39993f30f5243247838125024e367c0d685790052008c134845508a6113c12b836b195a42e200fc6f103b6) (ReplayFast.packedGroup 6 0x96408a850702821c1c2b48d9f0aba276447e84d304da29dc51c821f079e0b2c3eb87db0f36204c23f840b138a045c34f885b0ccd05fe0498009006203ac08a811d0096141c07382a6823b292400440eb82d608c40a0870704a606ac0d7947b01d627e47aa942509e904560048141012604740c7811d035e012c018809302d6002490380e7245a024497d81ab1036045483c942313121c1c234411d812600c40048119826614fa049c009012605fc04c81188127047400481b9012604660a0870704a64b3c08c41b99f4600220cad2cf0a7d05fe0bf80088233508c08c417f84a64da496780a4823b04743d4417d863a00c20aec6cf131205747d0411d9b3e00c208bc1f51c51044e34b869507b219941da410d8e0e1632078c0e324c502ce94f8074806304340048031038a02cc0788a8528ce507c1a793af0a6a044a07acb7127a503c69a087a9133a03c429c89a327021054067c9ed031a3812059c031038a04340049467260602e4283850b04a6269a03ac195098900c605980cf038206f4004817d019e045c0d0819f238e04341ae81c1037a0024018817f014614fc2a284b70a4e01d416d864d017227e407a40758012134c04b81c28063045c08680cf038206f400492a305b61c1c0f78075013a00c208bc0cf238e04341ae81c1037a00240be811c8057045c0159456823b1a9c0dc40cf80120504004810d1f464c0ca3d81af0e0e3dbc17982f5023a033a0cac1951aba065c6e241c39d0e36846f98d6f1bb2034c045885b0f3e1e743f1878b1a1a483472091af1cb506260c48dbc82fb0084018410d821a0da40e2800906c6070c37c800502fa2194390819f04c21b1c9e441c386d2071400481c1037a00c20dccde91c220634752410d80120da40de810c81eb13d437c80f5276a10e20bfcddf1ae6065c74a417d800a40420bace791b3a39d42238e06821b0434091416f8c1e239a0aec1d3274d050e2d7820a827b1c2c91d401d9dc200742a4413782920a6a099d1d11ea9049630c8548823b00bc4c4943e823313b4028898c8063050401841178d661ae42774001808a1ec43da879700021dda029c0ed00a5044e22f81410e0e050a052d30302821c1c052410589fe16bc2fa40a5a8f6029204bc097040503d61f0925c81731c1c03a405388a6014a018c7071ede01d436780308167094c00440a5a846263409e8182813b143c2868086812b2a9c54e854b153501d60a090d31edd01860e6887680bf45144554059824e0494864813280a70f54254403189ea00ae84189f8802f1de43ce894c8013002403581c5006200ac00b834f06ce112c20b8f8f1f0a008411380f912ba15e2004c00900562cac2a8910f16950026004854d221e00240158052801300c4015806b0012017c35780590ab2180a02cc2df167500c6015805900c200c45a4866d1686157439a86f5168a0ad45a3403180560164018854d167100c601580590a9a00ac03080590cda2ccc39a86f5166a00c459b4061805601640308b2b0aa22d2a030c02b00b21534029c54f167500c627e949c805719cc0188075012a018402980a503722a642ae809d0056145427294051641029604a855d15322d143e88b47012a0e145868345014a402c59040a58c5a11d436d88f51586066c5a14053812a046401880611696100c1c2805301722a645a48b0d0b5a04dc561409d8056100c13380b907de3f1c0bf841280a700c41c2835500ea01845a581db012a157408285151d4230742798ab30abe194c75280531d3a0afc160842d05a609748d7915e80c302542a78060812f0d2413a406180ea00c40dc8095070a018427c900b0aba14540ba83551d41018610780950aba145427c8aa71652029403092ed1b01018620187370a621ae436093731b02383c6f390c5030a38c2018c0310c8219a40308733214a0b8484b835300321b9428292ef051209cc117825a80c301840188669012a426c04b8fc3013a153c5a48b0d0fca2b0a04ec1e51e71025e04a8119012a157420193fb0172263c04b4061806202542ae806105c23d343a881cf0a790186107803100ea02542ae82e100c2027408985bd16960dd45c18b8121661bb427e86d522e502765a5809502de083c2ae84030172025e2a2821680c319a439c82491e720e641a68f130576523a018c0610062202404a406180c2025c01880951e160782018c1b900c201d47858031012f0d4c3a9403196fa02542ae851518a20dd47508b4b06ea435c39b820f07f22e045c190b3293a221c5bb8819107219bc49b84d11e3e09c41be803116dd018604a8119012e01d404a855d0e6e100c05980610c96429484c85150a9e2d1c5a28b21122220a427284750c5623d45a1809d1d51018604a855d0166025c03a909b03862d1c5a488290dd20182059c1fb02fa4fea04bc0950c62025c325873300ea0254201820f0aba24fc5c08b7d165211d431588f516ee19bc04e811d08c10276201866f0c46092c12388410549025e03a80952136046404a855d27f605dc0bd8b4b170624fc5c08b7d16522b3c27e90810c5211d432b949d11122ddc421918b03a101d604a809700ea02cc04e863f1f8600841aa8f4d10a6220c173871d12c60d9204ec09d0aba1ce431f8fc30cd20fe401081e51e9a188c17382551e4a0e7a04ec63f090a3f0c1fc87370ece0fbc7b180cb0afe)))) (q (q (q (ReplayFast.packedGroup 6 0x3e4049802b093a3cf44bb81591b4900f64e68182805701fc30486b700561d3404980111ff615a401e91bf0c221afc3b0856900ee3c1c06e91c10a66120c5ad403d80fe182435b802b0e9a024c008856902c608c44d980dc8057024c008835923b9004603b807f0c12184404980110d2212744f38081024d00560908530802315b403b857f0b0217b401e801102ba0daa008c56d0ad200f400880770b0215fc2f686bf0aba0ce401c837d0b0a1adc04f90a51b3e3c1c09991bf150a01640f6821b1d9e248c01591c3195a06ec9398014813f15b401e809f01f601dc2c0857f0bda042e2c280ae81f7186c2bf860918920a2a06ec6110c321b2c7838543238214c4767810b02421194a03409f8c361b3430480dc807b03cc2168f070079024e03f856902f901fe8b490c900fe18448b4856b00ee182404f85f30d1e03ec04991ca81f701dc2f9856b0c22182434780b180ee03ec8e5409f80fe18448b4856b0c1244ac04f40af83da045204fca3f023101fe8b486090c2201dc03f85f30d1e03d203fd1690ad60da48b481790c221afc2b580770d96186c2c085850b06027c90384c105724c1c0d6902724f601fc057895c813f45a40bc8ca3016237ec0b586110c1244ac35f8761041e186430d85810632221415c922d11ee14cc2839499013d02c636686b70d9645a435f85f9214a05ac0bc8ca30c2218248958761041e18642a18319016227e4043845b0a0e027a0bcc0770c2215fc30485810d2a17b208cc0770afe16042f691ca817f0d6c1ae80be81bb2734797828b068102fe03b86110afe18242c086950bda32ba03bc077013b00244594077813a037408c816902f202fc35f86b700ee0d8a0bcc09d01ba03dc0bc83e112c505e604e816701ba03dc424901e81bb046404e86bf0d6e03740bc88df0e3d05e608c80dd0d7e184436686090d6e1c7c34a87411099037604e835f02fd02fe35f86b701ba02fc38f40dd81ba0f946968005013a05a42f840dd97de027205fc35b013b0c744ba8d2d02f21afc35b831d0e3e08cc7fd8851017e182408c800906720df430c85810b06438c0c7868b08722f1c04e943101ba315c9518188831f063c35b80bf0c121d342a2418f82f21afc35b831d0e3e04641f288510a2625da0c1c28f067215fc6878d311916098c670417f80121c6c61f8ca3139a0ce41be857f187629d20bccb75017e2fc408c415d939a045205fcd2d0232001435f86b7017e05946cf91a702ba046435f86110c321b2c2b48761164e14c40bf40058a1200120aec51707ca1c7a05fc6bf0d6e0c7405f815d0e8502fe18e86bf0d6e1c7c08c831d07ca05e405f818f06720df430c8609283e10e40c1802106720df430c8609283e511a0c1c8510232002419c857f0a26060c4bb418f823218442bf86090b021a54393818f000a1df20c7c1190c22182434a8d9302f202fc00486bf0a121d84593898f0f8d05e6308857f0c121604871822f0d2a1c9a05fc009063a04640bc85810b0602fc002943101ba062619c8cd71a4233846528cbd1a06086444f92cc817f05e4119811907ca0ce41be86bf0d6e144c05f8cdb13460ce466b8d211932322c1e38411254105fe00487c682f304641f286110c121a5449981790232002435f86110c321b2c28487610a622c9c3e341158c361824145833906fa15fc08a40dd82fe358467340118022330c06e8c768307230c1c088b8805700ac19c413382663404668417f8092010c649417d86720df461c4179800a145a0aecffb0e3d055e7c490a51ef904ce0ab8155198904762ae801e82331afc35b8fe6822f10dc64e8cb5031a327a08acc3b157a2a7a089c27b1ef9033e3088609019e1a42082c07100de279a07dccd7194a06140c88cbd283e322a075c6110c121a441b480cf87be1a52062c2e5046d028e10988468127474c63b8cc7032e327a012c3110615006e012801b0046092c4e84079882a033c0c48dc4807710b464d40318d2e44b434a402b877e0f2468b401599a232ec0c38c86801305f4004801500620d6c0308d9f0145002600a81c1038a00c41ad8167001201e40a0870700564f6c804803a80f300540e28031001204640ca4075900a05e40174061802a03bc018800906b607141af81410e0e094c9ed86cf096e12ec4e98fa126a601840d880911311017e374916b0e2100f69168a72802b0054049818f007a024c0188079001100560048031012600f4075873302d601d428385690a6a14e4062814104a60c647d1947b002a4c0c1b3845f2846060c4c480fb0e8e017a062d22d149101d604990c9001200c401e802100ea0d3c0a08707035651ec099942527b501d60048031012600f403a807981d60d9c1a99207149100f60be80090062024c0758115023a00f42bb816b06320cda01ec11d00960024049803101d60454283817f0282094c15381ab28f60d9c0638355037200f42a18f55020a19ec0048031012603ac08a811d009605fc0a081ab28f6141c15380c704a60d9c1aa81b9007a150c7aa81050ad2031418c8d9f0e0e27142ae892711fa09b47ba8a3900f2045a082d115020a234a03cc3c704b21904973811300f216ac016836d0b0e4c1c0ae869f0cce104402281450922358a0aec3c7101e11fa01ec2530e0e05043a7864d08be057401e88aa83730024018809301d605fc129836706aa) (ReplayFast.packedGroup 6 0x6947378e551b3a0acc14f8a08819f0f2c741403b99fe03cc2148118802332e47be8d890076190400840ab8ada3a0204bc66b135e02ac34a4043893e46d2014c08b0086036c0198029037501e604b8078818b006c2ba40b3809a4062058d19f00a20742057c01b0ae502b64d789770d2902960a491f9053e1f743cb87bf1136253203cc0b1144501de283850b12ed01d636a919680e30b5c9f382090fd501661ab93f50d463de200dc059003614d40384059a21e002400d853500ea016437e80a50f8d016603a8009003614e429a80b300f2029406780a5018a0fb4052862b015a02bc03b85570aaa29645238f1d03320d0c02c8a08816700245124075803614e405982f10c7a406c1a78f671f4a0d9c78182f9038e01d41c9862105ca0b9c35c89af06f6259c34740b38166006a067c555147502ce7c782f1069e0d9c1b2904304620ba407c8578812718ac31c8a0080f3008400d40778db20fb41c085c927fa342200fc0b300f1006e887801b003e00245348a8f00ee2944967855914c101de0048579003e006c5348a8f0a6601dc545848f091215744dc8a35259e0a9c530836506d213ec0898e311b023aac747835702a628342c780cd1b5901de2468a87091e122403b407ba77e217a03bc8e50ca6290c23386fb12c61c8439286e30b7a29e4341883d1e4d007e2bc801f091a127424f82a717ea3dc49de813512ed007e00d801f0a6601c60048a16803f007c9678542803f006c2bc855d00e214cc241801f0f9501c6038811d019e1cac2bc854304ca453403b8889110e2204421881910723b640498a5d00f62de436e84af09f6455c9868d290442040c436409380ee119c32993f91ef21a1c2de82bf137203ac51d8a5f14560a641ab809281d70da418988390ab200dc18d8815261a293a038c11d019e1574132914d1112221c4038843103220e44658a45119e298c5448071151a13ec98685cf0b9a455c718814f128606ea06ec84301e9006e00485210af203ac24184990926006c06e80a4803714843e340118022006a093c01103510466008948e822f00444fa41158022480a086c0110551042e00882b0820b004488d40fb8022188a07ac62927f103ae290854281bb0bc4153870706d20c241858139122502960528fa2819f18a431a8a40818b155452e40bf804e00b42038878815f02bc53340b184d627ea03ad19100e902be2aa8a5e812b1bac04a40ad945a1554515409f8aba02b204ac65103cd024e52d910d141501fe1d7899e80f72de45208a871826297203bc6e925fd01c65468a8f14c6304c522406d8ca6197c526406183de043202cc6610455013e0a385fe807b107c1b9402b807221f2014c04304f100560aa88ae802334b403b86bf0d9600440388015005215aca4a9118802b004400a802a805300442788077020a0144027804d0b0200a2015c077020a0144027804d0d7e1b2c2bf8581292a147465689a51322265c4cd85c11a4e328200ac07700220414028804f009a1afc3658581292a00542b48029995a312a00ac0110d961afca4a806d00e201dc0144011802a00ac00880770afe18242c086b700b201ec049803d02c20d7c0b981e520ea1d348df820f1a1e15045b08061018a4f4c53e81df0a960d245d140618c1201dc19c837d0c2218643478061087100f6049807b00b2004403b8095013e00f403f40958c22182434780dc812700541ae801506b201ec02c801100ee01fe8df811716c101ee02c8015002201dc35f86110c321b2c35b8ffb071e1d841ec84eb08b605cc2c540158c121adc03d874d002a01fc02c807b214a15fc2c280bf1efa02ba03fc07b214a01fc7be80150afe042a03fc01100ee182430880150d26016489190911a610166015801100ee1afc365851523c20f5c78384f4802b00ac35f80770b0215fc2f6875900221844304869507a2020400a80590fa1005601586190d960052015c07b0c121adc3a6802b06ba02c203dc0110d6e05cc29f402b805621cc015861b0c1201ec146809300fe18443048691019d024e015809280f700ac008809f012a1824308869300ee1afc2bf85810ec2328c03d820f16f2129c6988d0f188e317c2e083490a9652446174095813e05e2015c0770c221824015869101e900ae008802b01d642942bf85850d6e0bdc0b9809481d7429403b86110c123df40bc869300c3018408c402b816203ac015807b02ba3294645818b1c9232f2015c0eb00ee05e41e8822f03ca00aa075c01100ee1afc308857f0c12160435b809f02f21a4c3b08ca3041e2de42538d31188e152c0b985c1185d02c600880eb01f602c408a90e3030502c60758011022a2504058411799ae158469540fb802203ac07d81150c22182409392a31efa045c347807714fa335468e85631a15049e00880eb013e0b8406e411580ee17cc7fd91231a1503ee07580110c22182413d8f7d240e130407d868f002203ac13d8f7d240e130405880fb80ee1afc36585f31176448c275806a81d703ac00880fb02ae28fc03d40eb80ee16042bf80eb0bd9025630d86090516184435f8761157a025207dc6110c121a5406ec07703d234842b18cd6819f34c403b833906fa15fc2c08c3b16d5027e0088156812701dc2c0857f0bda01dc067836280ff15fc2c281ec80f701dc30886090d22472a015c61b0c1201ea008c07f0022)) (q (ReplayFast.packedGroup 6 0x1be73e80e5026601346f781491b3a110494140659142326c2288118802f04cc0268def029201f402b8011041a021401980d3002e39f42518441248a48d473a8789014a033c3bb401781a600cc099804d1bde0524008820d002e01061e3811280570044099820d0102015c91684cd1ad239f401980df005638640268def008a0524083894d0f3e1e743f192630ef20c5c73a83cd0e124ed473f402b8022015c2668e7d02660834040807d00de158c916816d2026054c02b84cd1ad2037c0198e7d1e9606dc45f84110f6a06ec41a8e7508e63a0c1c684e114dd00769498dd106fe39d2008c0851cf200ac0a78e07003a3864099804d1bde041c020879d0f1601946b48e8100ae33fc43380111b3a482c73e4065829e381c01981331cf2007470c804d1bde041c020879d0ff20524015807d010a015c090806501be128c22084db073a242c1b680aa82430124106807d010a015c45187791d060f0c1df83c11cfe39d473e8c350bc612aa020c04d129a37ba00ec14f1cf20124099820d02a600746b490130066036c0208e7d07823efa020c08500de01f4040820d026639e4015814f1c0e00746b4901301b600cc02480570956048474184e100820f0c1df8e7f186a39d2020c0db0066054c0dd87790ac21e4c73f8041025504860998153009208341e28fbe803b3a040a8814f00fa01bc042805719fe004400e8e7d00d6159409041518056015c29e414f82b600ac73c808100fa015c87e8d6902a238640a783c3077e0f1473f8e751d064ed42f38c3482a337bc02b8151026637bc0a4820d23ea11e20adc04d02b304cc18988bd1c31055e2148e74805700ac740415189a61364090c77d1cfd00ae73c8049026608340158d690066048470c804d1bde05240a88e7d01be0f043bc814f0f3a381c083894c82a304cc0908e19009a37bc0a4802b1ad200cc73c8313041a021402b84271cea0efc1b7814f1c0e041c0a884db203a11043de81571cfe517c4864157810202143be851f28ae17ac2ce4151877e012410680570ef21e74884812d1cfe134c3be414f826601346f78149041a06846ce80d308da11348924121805635a4019840b1cf20124099820d0102054c06d814f1cfa109c73a83bf05fa381c0908dd1001a253a0a7c0db006639e402483c116da158c987402b881639e40248133041a10b42188e7d1cea0f1c01c81511c32054c071814f00561dac71e84410eaa1efc117822323ae39542d1829303f1054673c836f026601346f7814916da00ac07281a1123e381a0a7ce7906de00e41e3804902660834040807d010a054c07187c90ed61fcc3df93971d06191472a81cb005611043aa91d70526053a015c049078e00e4106876b0fee02040428057247e4c3c015944a829f08340f9403b80ae12946cb8669007504e670c800d1e5e0ff2099c3191cc904ae8648dd0814b020404280f70c8a39540268def0256041c70381a11b3a0294737412b809a37bc0a4820d017f47d4095404d80ae01340ad8109017e39f407b819f01ea021c0998e810efa1b1c28f413381ea3a0402b9419084e128c26390e50a7903d61f083db283102fe0848dd101ea0d6c732814f033e381c01a815b009a07040d180551b3a039422490dd0f121f7c41a8e83017e021c7e0896707ca05d473c84d51cfd03d60cf8e071cd239bc19381091ba2063428c81091ba2067c703810100ae443c51b8141113a03d2094c0d507fe14ea07ac1a31b3a0394047844901d73f2406040c79e0e374202bc0571d0102fe1178d0d1c7902ae1c58e7480af015c6f780ab1cfe15ac2b48f071cfa374405f8993034a03ac6ce40bf818e02ac73f856b1c32015c6f78f071ba205342b48e7d01c615740db87b10f6e1fdc3fd80bf0a0e138c73c8445247e49a4910875d1ce9031e26980bf815639fc2b585691cfa015c6f78f071ba203ac6ce81a51326157470c80e3029a06dc3d98fe3017e1edc3fd80c70122039c07a84410f8e19d48eb40c780ae37bc0558e7f0ad615a473e8f071ba203ac6ce81a51326157470c80e3029a06dc3d98fe3017e1edc3fd815f11b64b2c37a80c70f8d02fe2b48e7d0ad6386402b8def009a02fc3028533267a236a063ce191cfa038c22080cb018e03d446d8743259503d6916924b0816489c73a40eb9c3203d4703800900ae37bc075836881eb05340c2800e8157015c6f7804d09ee006c0cf8e070012015c6f7804d09ee006c2b68e7d034636740728449011e03043c48791015637440a89200815703d402bc12901563a0402b8e7d0ad24c0400d40578266015c0558e8120ee006a099d0c900ad03e64fc8e78813f469c70340578156386407181470aba374402b800d058e06da02bcdd101f239fc0558e8101fe3864071855d0266134c26d8e79027248b407384310a7239d40278e6502d627e402b820d013e248209cc0ab026b04a40d741338156386407181470aba495442d411d8ee2047491040f9852a02ae0558e7d01f2381c0838e810ad639fc26b82870f3a1e2c8e38dd1283204cc6b4924d0862024492288fe8267062c82d411d9b3a102c9164113a48a39d2081d2c91ba103e674092c91ba203e473a80ab1cfa15ac73f84d7079a06846ce80e50016216c73c879d248a1fec205915a81f30df496494190ad63a0207acf071bdd03ce07180d51cfa0cdc6ce40eb85fe) (ReplayFast.packedGroup 6 0x2741534051813a26fa009c09d0025013e04e88aa809b027408b404b813a27ba023c09d0d31011604e89de808302744d7403b813a0a42019c09d132900be04e8988805702744c24029813a25da013c09d005d008e04e8086803f007c0c9401d8dd245f4452401581a23d9443180cd002a4cac11c945c802b15f432885c301a2212c7b28edf10c60fa47a9400f80122882006c0770a16141c34c93630ad23d0a005c7071f9a08247698671049a09441d78285081204fc8544005808e411a000c05719fe002c70c800f1b3a00146f78045028e000473f800d1ad200cc06d801d1cfa008c70380991d02158426b8027099a014c19a842b0842109c3358e7501f60f2415780151d7204e441380a30ef1009e0008e7f000a002c70c856100ae13b40354023801e367400e8e7d001638640068d6901b6009c7f180011cfe00146f7814700ae041c0c385f70816133473c87a5221100760008e7f0016386400280231bdd00360008e7f0016386400e8e7d0aca003200ec00f00563672006c0570052003c6ce922d001a1e843f7879d000239fc0058e19000a37bc0a3804500ae3a0400e856100ce3ae2013c799001b000473f800b1c3200146f7814709ae04ba000c00d001638643af800b1c3200146f7800f1b3a000419b816502d6374473280ff23d21e7c3cc87970fc61e3c3d88d0d06f20e2471e8e691a0e35a2006c00f1b3a00040068e7d066e05940b58dd11cca003c6ce800b1c32009c06d8d690057024465c8e80804f00146f780ff0016013c70c400d801638640028def028e003c6ce800101c6009c6e880ff009e39940b5802b10b61e743cb87fb0f6206dc00680e7023a03e2015c0570051009e04f8165001638640028def028e015c0138d6909723d2c26984110b2239d2013c0051bde003c6ce800b1c32000407388f713f20f7473c8e7509b648ac2318616800b031c0058e190236001407180db1cfa35a401d941900163864000815f01e50016002800f1b3a0694703800b1c3206144664005801638640a6811b001e36740d28e0700ae1ed441280051cfe50642b0945f1d0210cc73c9245081610c47a58d68800b003c6ce800b1c32000402b815f066e39f42b1809b16c201ac0028366801f0104269800b1c32003c703802b234e374401380d50096292c6f7404b8282010602b806b001e381c015800b1c323a048d38dd1004e158c73e929f1ad20104220844d0a9a154473c8a630cda0a0a020c08b029a0b62015c00b1c3239fc0aa802700ae158429d87b5104a01041e6802a8083002c70c80271cfe05542b0853b0f6a20943d98fe30f621e140078e071d02035402b8cfd19f239f494f8d69011602a4053858f246a18e411d86630eb60f24015ceb90053134c0354027801e381c0138def0016386474080571e0e003494f8e7d0ac605040354027801602f409a402380ae005e0a38565079a01ac2698011825e3fd475c400f801605b405e81ac801701346f78001001639fc0b4800f1c0e041c0088d9d009603a419b89f9010e39f473c83dd09b639d491587ff0f4204c2008c00f009a02f40d8400f820606846ce800f1cfa1124072800b1cfe01346f78001028a03fc3b88e7900a20f5c92b8d6921b248d2007ce6f034236740058e7f02d201346f7800101ee0f844fc890f010e39e472a82b309b60a7c7b488f2801701346f784d700ae002c7038107050e1e643d180111cfa003c73781b106b639a47408327011a33746b4400f801e3992008c4d70abe14ba007c04d1bde135c00581bd1c0e041c14387a10fde052c00080570382005c02e855f027a39f41f18e82801701346f784d709ee06846ce800f00c6019c008808302c2059c6e88e650146216c00582210dbe1e7473c8e83039a1e2c0a185af052602e41dc84410185003e0268def09ae003c732816700234b24008401789ee01ac75c80b3077a021a008ce6f034236740268def09ae13dc00080571ba201cc73e80f701ea021c48780b31caa0acc14f88f2801f01346f7805728be04da000c20d02660c4c0008159009a06d2000c0011eb6381a000c0010266015c00b800f1c3201346f78149020e004403584d3025a1e843f780231cfe14bc75c8e7d0792055a011c00f1c3201340114011801e386402680170002004473f802382660c4c10690c9036900462af8e81085a39f2007c0170002003c2168e80801f39f40088d9d0266054c004800e802304cc0d9801700020044189807d19fe481c32680270046475c22c812706d5009e2128e808047033400881330626021467f8105021619c43f683b8803b10b42188e7d01e239d200bc001081605b40998d69002e38641fe81530c25005e099820d009a37bc0a48107017d00060b680110266083403e808500ae33fc01580551b3a005c70c815301aa00042518065088235a41fe9235006604a43c487870ac21ddc7408e7f21920072000ce1901aa054c0b6820d010201f40428e7d0082009c05a80010046110486e87890eee00d40918dd0804f38646b483fd0051000673e8e1902a6023c02b80bb016a009c1d984d3000237bc2718e7f0876483c7f58eb8800303540a98107238a00043ce90eb061e39a41408e3c802f00ac6ce8055002204cc106807d010a015c67f804d1bde052408380171ad202d401380651cfa039403783b309a604b43ce92630225))) (q (q (ReplayFast.packedGroup 6 0x3a6474e80e3000900060018ea10012057c0a0800d0052388400f83d706061c2437d8007249243dc38b80011d0e3a5c74e815311de0f1c3dc8e69082201446b7400780063a840148e210036007c0048ea7004a3c1c6ec8035029a06dc3d887b30f0a1e3c013802b06e23a5c1e581bb000e047a015c141001a48bca1880b10112032c0608da0804f00a47108dd9029a03f408f401f80063a8474c80271d3a3a641e080490052388400d800902be050400f851b25960f9474b8ea7007200940dd8153029a3a1c6cf8dd8804b088410a8024803f00a4710801b0012057c0a087090a221bec00292490e2e3a1c0a988ef036e39a43d8832300a21e1400f8d6e800b00a47108f071bb205340db80050f69009e0148e210036000c750800900023a9c1e28027029a3c1c6ec400182be0504958870900520004710402780063a8400480291c4206dc3da815f02824ac438480291c420014000d24900663a1c4778000800b3a9c7838dd9006a133c00280248037038c00d8e9c800700a427b8067005238840aa84f70282003404d8d0b1e0e4ee475280271d320f0c26a84331046209c3fb87fb07460e741b690ff00063a72013d06712be098487b85b30749007e00692351b41000e071800308fa11ec2e3840b266e3a9a00dc0e101b603540158e691ade36842418026801b0034014801f00363a9200fc029001a3a742bc84451d323c64181400d828201ac0a08f07005238842b1854d0aa23a7400f800c8057344407080db01aa39a46b78da1245a475c211842f021900960128e86805305040cf80291d42068c0848ea5005600b474e80f7277200f41ed84270cfe128c92281a6805b157c035402b9d4a15b42ae8e0b1d42368474e83cd08920364205800914264ee4922845c805300a42b58ea48053050409d819f034600a489f8dd8805300a4077802b0efa0112015c0ef221e162c09285310efa145435c803b0d6900a670581011b42023c6b789db01a6286450a854d0a8e03aa00dc5690035009e85d82590122039c68880b704de09fc720811523ae115c14982cf05563a9c08783d31cb63a5c74c81cb03ba43ec89e402585fe396a011c3e1220900660e2800b00cd000e0718445000500368878a628017094c283850b0a120034012819d001607140a08a490aee03b40c0400b8a1200340ce800b0a0e142c012856b0a6a1ccc7d181411492503c1b380992846117c3a3802f0099002e5118509001e1b7400c800d033a008c036800b25ea282427b86e9004e07147d1814128f605b422f80610626017c388835710ea24545164027801a07147d181411eaa51ec0bb83af00fe013a011c00d0cda2892005c019001a19b40ce800b004628dc5448a53148a281c5478347063e1d3c53583f1007e05b40e28fa28047288c28485070a1600340128a090032008c51885ad1401008e284800d033a002c01185070a160094504831f00f207642ab806f144d00960158ed3288a450426f83af0d761b24128804c804727fc51485ad0051002e00c8509001a19b40ce84f70126008c01290611112210c0138a4d14a627fc51486530b5a002a013d0611112210c00c8093001a19b40138a89140e4d0c20e802c804f0fac83088811db2221c41c888910860064049840b001a14240138b7914664d0c02c802d8b7a44345044027801a1b7428384f70dd201d438885bd06261c0c0a09461138a035c4b8859e804b0064284800d0cda06745438a8b146a2a3c5028a5100ca282420e835700f5008e0118a8715162a3c53c86e91129008e0118025004e00a60328a08804f16b41ab8a011406434454f4025951a2a24a358a7a804728cc518946b145d006600681c9004a2824285850700520034332940b1f2a008c02080430032009c5228a2713fa16b452140278a16141c014800d1d36199401180430082006434b85bd004a28247ca8a23005a009ca348a2e805b51a454f4027868e2a042d68a7a804b142c0068025008201c2012c6650bb207fc844400d8a16141c2848073005200343358025008200c2012c66b03fa0c643f583690ade1a52006c0730a16141c014800d008e15bc01b8040801b0034039850b0a0e00a47b8400d804a0034151402580e6142c283802906c60d9c11a8056801b0714039850b0a0e00a41b4800d2846082c22f80730a0e142490b8013076a3da2006c0810db201cc285850700523e5427b800d0e9e12dc2de802700fa18ec00985e300ae0174020805b141207dc327853102da0d9c1a1836906261c1c7aa8141072a0ed4016802505d6020c51b8a8300ee2914529823f0afa18d446a40838dd21c4c43d8875109e1f9ca3a832f162901f60398027096e1d3c006850b0a0e00a428491bd242e01f411780830ad215ac0b781f70a6243f41f98360810712dc3a7800d0a16141c0148f410a5243f4306862103ee0a2c2b783550559009e25b800d0a16141c0148509279614d421a93cf20be1d4496c85290d661aec8de9161076a1884050822909ea0754088802681031424007407380e614245104073943e01cc50e4077a21e2a3a039c6eb0ca2170c36c84f70e1a21ec42785a703e202541ca8f6880df1d3c516400b80162822006c09d0019002e04e800a80cf02740624065813a0322031c09d015d017604e809680b70274056401b813a006a02bc09d00b5015604e852a80a7) (ReplayFast.packedGroup 4 0x287c334848d0ae215dca4c81690a350046000800d1dea285427d80050daa443c512873b0dd2194c31480071ed60e1402590d1003a01e450d85bd227500168878a2500021ba40068a23000a405ca1085350d7228549e784fb143e402c82f8a11112a286a002c001000a14dc5088a19001a003c0df8a1d10d2286c37284b70e6e1b447aa83ab00a9003e50c910f00062892002c00d0002286477a8a1509fa1c24a454001801e00040108a228003443c512800d001e1cec0008004801b003450a910f144a284c2a8801914310036509910f0ab22892003c6f10e5a18a42aa8a17070a0004507800f06ae28240cd8677002a2872000c385000100160038a150de2288c0028a1f0aaa153c7bc8a171432224c3b69061038a41bc5084005800e28542a78004800f288c36e8007033a2874600850f0a1a3e7c39e8aff142218dc50f806913f5001e1298001941e0d5c504909b000100160b88a18800300841aa80008007153c50a400180f200240018dd9000243046f94003a38e3884001856121923a82001d0c900ce00041c18ea11be638840a3806b09da3a940018e9d25263a5c1e48010800700046f980171d4100060a080291c4200042b185611d3a3a94750815f004500060a080291c42000c750815f0012000476b877d0a2e20fc1de83e107ca)) (q (ReplayFast.packedGroup 3 0x155450a81c50016018c244848f00a602e2001c001142e443c2a58a248003001c50c910f144a000c0068ef10002287c201817b04ce1c1c7aa814107560e9c029821c8003001c50c8001000a1b548878a25001a003c0df8a1d1eb252742e188890abe0372007c00f000f00340038ef30d720042003c00d0002001436a910f144a22b445885331422418444488871102213c41c8ed90026287c4528007142a067450e949d26ea0a6481d850108ee1012009c001000a00342998a1120c222244228015142a06740098a1d03ae286a00ac53314220034000800509f6304c44585bd10aa286a008c00d00021c242018ef50022) (ReplayFast.packedGroup 0 0x48001142e000c509910f0aae2892001c0031432443c5128001142e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27269 : (runProg 6 (evenMask 217) (s27269,get4 s27269 0) p27269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h26 h42 h46 h47 h64 h78 h79 h90 h91 h96 h106 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27269 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z952 91),(R Z4764 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1909 117),Z5789,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2732 53),Z7297,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3873,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1119,(R Z4896 u78 78),Z1119,Z1119⟩,⟨Z2057,Z6000,Z2057,Z2057⟩,⟨Z2878,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4257 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1377 91),Z5304,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u42 Z2256 42),Z6514,(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z645,Z4546,Z645,Z645⟩,⟨(R u42 Z1729 42),(R (R Z5416 u26 26) u90 90),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6877 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4796 u26 26) u78 78) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1952,Z5813,Z1952,Z1952⟩,⟨(R u117 Z2751 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3958,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,(R (R Z5083 u26 26) u90 90),Z1151,Z1151⟩,⟨Z2077,Z6122,Z2077,Z2077⟩,⟨(R u57 Z2918 57),(R (R Z7762 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4289 u26 26) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u91 Z1430 91),(R (R Z5354 u26 26) u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2295,(R (R Z6670 u64 64) u128 128),Z2295,Z2295⟩,(R Z3101 u128 128)⟩,⟨⟨(R u79 Z733 79),Z4608,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1789,Z5562,Z1789,Z1789⟩,⟨Z2611,(R (R Z7000 u64 64) u128 128),Z2611,Z2611⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3776,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4845 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1977,Z5836,Z1977,Z1977⟩,⟨(R u117 Z2783 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4024 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1186,(R (R Z5197 u26 26) u90 90),Z1186,Z1186⟩,⟨(R Z2131 u106 106),Z6298,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2937 121),(R Z7828 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4378,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1499 u95 95),(R (R Z5384 u26 26) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2398 u78 78),Z6740,(R Z2398 u78 78),(R Z2398 u78 78)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4638,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1825 4),Z5678,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,(R Z7073 u95 95),Z2668,Z2668⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3827,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1090,(R Z4874 u78 78),Z1090,Z1090⟩,⟨(R Z2027 u111 111),Z5865,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2821 53),Z7637,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4165,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1223 96),Z5267,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2219,(R (R Z6398 u64 64) u128 128),Z2219,Z2219⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z583 68),Z4509,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5400 u26 26) u90 90),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u47 Z2461 47),(R (R Z6805 u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,(R (R Z3263 u95 95) u111 111)⟩,⟨⟨Z891,Z4692,Z891,Z891⟩,⟨(R u68 Z1862 68),Z5727,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2704,(R (R Z7151 u64 64) u128 128),Z2704,Z2704⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z961 91),(R (R (R Z4768 u26 26) u78 78) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1917 117),Z5794,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2738 117),(R Z7358 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z175,Z3877,Z175,Z175⟩,⟨Z1124,(R Z4900 u78 78),Z1124,Z1124⟩,⟨Z2061,Z6022,Z2061,Z2061⟩,⟨Z2895,(R (R (R Z7704 u64 64) u95 95) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4268 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5312,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2274,Z6550,Z2274,Z2274⟩,Z3052⟩,⟨⟨Z655,Z4590,Z655,Z655⟩,⟨Z1750,Z5533,Z1750,Z1750⟩,⟨Z2576,(R (R Z6900 u64 64) u128 128),Z2576,Z2576⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z4815 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,Z5819,Z1963,Z1963⟩,⟨(R u53 Z2755 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z250,Z3970,Z250,Z250⟩,⟨Z1158,Z5106,Z1158,Z1158⟩,⟨Z2081,Z6174,Z2081,Z2081⟩,⟨(R u57 Z2925 57),(R Z7782 u95 95),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z493,(R (R Z4293 u26 26) u90 90),Z493,Z493⟩,⟨Z1458,(R (R Z5362 u26 26) u90 90),Z1458,Z1458⟩,⟨(R Z2342 u111 111),(R (R Z6685 u64 64) u128 128),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3105⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4614,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1797,Z5571,Z1797,Z1797⟩,⟨Z2639,(R (R Z7021 u64 64) u128 128),Z2639,Z2639⟩,Z3454⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3784,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4851 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u47 Z1986 47),Z5843,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2787 117),(R (R Z7560 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4042 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1203 u32 32),(R (R Z5204 u26 26) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R u42 Z2158 42) u46 46),Z6318,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u121 Z2941 121),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4410,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1510,(R (R Z5388 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u47 Z2403 47),Z6764,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3204⟩,⟨⟨(R u96 Z804 96),Z4648,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1833 4),Z5703,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2677,(R Z7091 u46 46),Z2677,Z2677⟩,Z3528⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3832,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1100,(R Z4881 u78 78),Z1100,Z1100⟩,⟨Z2032,Z5869,Z2032,Z2032⟩,⟨(R u117 Z2835 117),(R (R Z7651 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4185,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1231,Z5281,Z1231,Z1231⟩,⟨Z2235,(R (R Z6446 u64 64) u128 128),Z2235,Z2235⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z590 68),Z4519,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z5404 u26 26) u90 90),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2491,(R (R Z6828 u64 64) u128 128),Z2491,Z2491⟩,Z3325⟩,⟨⟨Z913,Z4706,Z913,Z913⟩,⟨Z1871,Z5731,Z1871,Z1871⟩,⟨Z2709,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2709,Z2709⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4787 u26 26) u78 78) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,Z5801,Z1937,Z1937⟩,⟨(R u117 Z2742 117),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3881,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1128,(R (R Z5057 u26 26) u90 90),Z1128,Z1128⟩,⟨Z2066,Z6054,Z2066,Z2066⟩,⟨(R Z2907 u128 128),(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4280 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z5333 u26 26) u90 90),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2285,(R (R Z6568 u64 64) u128 128),Z2285,Z2285⟩,(R Z3075 u64 64)⟩,⟨⟨Z663,Z4596,Z663,Z663⟩,⟨(R Z1763 u106 106),Z5541,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2585,(R (R Z6945 u64 64) u128 128),Z2585,Z2585⟩,Z3415⟩⟩,⟨⟨⟨Z35,Z3738,Z35,Z35⟩,⟨(R u68 Z1013 68),(R Z4822 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,Z5825,Z1968,Z1968⟩,⟨(R u53 Z2759 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z270,(R (R (R Z3987 u26 26) u78 78) u90 90),Z270,Z270⟩,⟨Z1174,Z5161,Z1174,Z1174⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6218 u46 46),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2929 57),Z7797,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4302 u26 26) u90 90),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1472,(R (R Z5367 u26 26) u90 90),Z1472,Z1472⟩,⟨(R Z2347 u111 111),(R (R Z6710 u64 64) u128 128),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4619,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1808,Z5585,Z1808,Z1808⟩,⟨Z2658,(R (R Z7036 u64 64) u128 128),Z2658,Z2658⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3801,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4857 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2009,Z5851,Z2009,Z2009⟩,⟨(R u53 Z2807 53),(R Z7574 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z334,(R (R Z4125 u26 26) u90 90),Z334,Z334⟩,⟨(R u96 Z1213 96),Z5224,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u42 Z2162 42) u46 46),Z6330,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u121 Z2945 121),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4470,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1535,(R (R Z5392 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u47 Z2409 47),(R (R Z6778 u64 64) u128 128),(R u47 Z2409 47),(R u47 Z2409 47)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u65 Z845 65),Z4670,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),Z5719,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2693,(R (R Z7117 u64 64) u128 128),Z2693,Z2693⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3854,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1107,(R Z4888 u78 78),Z1107,Z1107⟩,⟨Z2040,Z5958,Z2040,Z2040⟩,⟨(R u117 Z2845 117),Z7660,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4210,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5285,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2239,Z6466,Z2239,Z2239⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z620 u15 15),Z4526,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1689 65),(R (R Z5408 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6851 u95 95),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3341⟩,⟨⟨Z917,Z4721,Z917,Z917⟩,⟨(R u53 Z1885 53),Z5743,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2715,(R Z7253 u46 46),Z2715,Z2715⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4792 u26 26) u78 78) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1948 u46 46),Z5809,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2747 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3930,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1135,(R (R Z5079 u26 26) u90 90),Z1135,Z1135⟩,⟨Z2071,(R (R Z6098 u64 64) u128 128),Z2071,Z2071⟩,⟨(R Z2911 u128 128),(R (R Z7753 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z436,(R (R Z4284 u26 26) u90 90),Z436,Z436⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5337 u26 26) u90 90),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2291 u106 106),(R (R Z6650 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3094⟩,⟨⟨(R Z676 u46 46),Z4602,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1773,Z5556,Z1773,Z1773⟩,⟨Z2607,Z6976,Z2607,Z2607⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3756,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z4838 u78 78),Z1023,Z1023⟩,⟨Z1973,Z5830,Z1973,Z1973⟩,⟨(R u53 Z2763 53),Z7501,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4004 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1179 u95 95),Z5174,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 Z2123 121),Z6254,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),(R (R Z7811 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4309 u26 26) u90 90),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1495 u95 95),(R (R Z5371 u26 26) u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2388,Z6733,Z2388,Z2388⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4630,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1816,Z5672,Z1816,Z1816⟩,⟨Z2663,(R Z7059 u95 95),Z2663,Z2663⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3808,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1076,(R Z4870 u78 78),Z1076,Z1076⟩,⟨Z2022,Z5858,Z2022,Z2022⟩,⟨(R u53 Z2817 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4146,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1218,Z5250,Z1218,Z1218⟩,⟨Z2198,Z6354,Z2198,Z2198⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u68 Z574 68),Z4490,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1643 96),(R (R Z5396 u26 26) u90 90),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u47 Z2418 47),Z6787,(R u47 Z2418 47),(R u47 Z2418 47)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z877,Z4681,Z877,Z877⟩,⟨(R u68 Z1854 68),Z5723,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2699,(R (R Z7136 u64 64) u128 128),Z2699,Z2699⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3861,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,(R Z4892 u78 78),Z1114,Z1114⟩,⟨Z2047,Z5974,Z2047,Z2047⟩,⟨Z2857,(R (R Z7672 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u68 Z379 68),Z4235,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),Z5289,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2243 42),(R (R Z6489 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u79 Z639 79),Z4538,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u65 Z1700 65),(R (R Z5412 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z6859 u46 46),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3355⟩,⟨⟨(R Z942 u27 27),Z4730,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1900 117),Z5749,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2724 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3672,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z954 91),(R Z4765 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1911 117),Z5791,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2735 53),(R Z7298 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3874,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1120,(R Z4897 u78 78),Z1120,Z1120⟩,⟨Z2058,Z6002,Z2058,Z2058⟩,⟨(R Z2880 u64 64),(R (R Z7687 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4258 u26 26) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1381 91),Z5305,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u42 Z2258 42),(R (R Z6530 u64 64) u128 128),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z650 u78 78),Z4549,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1735,(R (R Z5417 u26 26) u90 90),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6879 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4797 u26 26) u78 78) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1954,Z5814,Z1954,Z1954⟩,⟨(R u117 Z2752 117),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z243,Z3962,Z243,Z243⟩,⟨Z1152,(R (R Z5084 u26 26) u90 90),Z1152,Z1152⟩,⟨Z2078,Z6130,Z2078,Z2078⟩,⟨(R u57 Z2920 57),(R Z7764 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4290 u26 26) u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u96 Z1438 96),(R (R Z5355 u26 26) u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2320 u46 46),(R (R Z6672 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3102⟩,⟨⟨(R u79 Z736 79),Z4609,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1790,Z5563,Z1790,Z1790⟩,⟨Z2623,(R (R Z7005 u46 46) u95 95),Z2623,Z2623⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3778,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4847 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1978,Z5837,Z1978,Z1978⟩,⟨(R u117 Z2784 117),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4028 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1189,(R (R Z5199 u26 26) u90 90),Z1189,Z1189⟩,⟨(R u42 Z2138 42),Z6302,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2938 121),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z546,Z4386,Z546,Z546⟩,⟨Z1500,(R (R Z5385 u26 26) u90 90),Z1500,Z1500⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6744 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u79 Z793 79),Z4641,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1827 4),Z5679,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2671,(R Z7078 u46 46),Z2671,Z2671⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3828,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1093,(R Z4875 u78 78),Z1093,Z1093⟩,⟨(R Z2028 u111 111),Z5866,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2822 53),Z7641,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4170,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1224,Z5277,Z1224,Z1224⟩,⟨Z2224,(R (R Z6400 u64 64) u128 128),Z2224,Z2224⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z586 68),Z4510,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z5401 u26 26) u90 90),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u47 Z2463 47),(R (R Z6817 u64 64) u128 128),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3319⟩,⟨⟨Z897,Z4694,Z897,Z897⟩,⟨(R u68 Z1863 68),Z5728,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2705,(R (R Z7157 u64 64) u128 128),Z2705,Z2705⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,(R Z4775 u78 78),Z966,Z966⟩,⟨Z1924,Z5795,Z1924,Z1924⟩,⟨(R u117 Z2739 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3878,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1125,(R Z4901 u78 78),Z1125,Z1125⟩,⟨Z2062,(R (R Z6026 u64 64) u128 128),Z2062,Z2062⟩,⟨Z2901,(R (R Z7711 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4270 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R Z5329 u26 26) u90 90),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2275,(R Z6553 u46 46),Z2275,Z2275⟩,Z3072⟩,⟨⟨Z657,Z4592,Z657,Z657⟩,⟨(R Z1760 u106 106),Z5534,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2581,(R (R Z6916 u64 64) u128 128),Z2581,Z2581⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z4817 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1964,Z5821,Z1964,Z1964⟩,⟨(R u53 Z2756 53),Z7472,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z251,(R Z3978 u78 78),Z251,Z251⟩,⟨Z1161,Z5114,Z1161,Z1161⟩,⟨Z2082,Z6186,Z2082,Z2082⟩,⟨(R u57 Z2926 57),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4297 u26 26) u90 90),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1459,(R (R Z5364 u26 26) u90 90),Z1459,Z1459⟩,⟨(R Z2344 u111 111),(R (R Z6686 u64 64) u128 128),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z4616,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨Z1802,Z5582,Z1802,Z1802⟩,⟨Z2645,(R (R Z7026 u64 64) u128 128),Z2645,Z2645⟩,Z3455⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3786,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4852 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u47 Z1988 47),Z5845,(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u117 Z2788 117),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4045 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R Z1208 u32 32),(R (R Z5205 u26 26) u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R u42 Z2159 42) u46 46),Z6321,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u121 Z2942 121),(R (R Z7842 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4414,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1520,(R (R Z5389 u26 26) u90 90),Z1520,Z1520⟩,⟨(R u47 Z2404 47),Z6769,(R u47 Z2404 47),(R u47 Z2404 47)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u1 Z814 1),Z4660,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),Z5707,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2679,(R (R Z7094 u64 64) u128 128),Z2679,Z2679⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3833,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1101,(R Z4882 u78 78),Z1101,Z1101⟩,⟨Z2033,Z5871,Z2033,Z2033⟩,⟨(R u117 Z2836 117),(R Z7653 u95 95),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4186,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,Z5282,Z1235,Z1235⟩,⟨(R Z2236 u111 111),Z6450,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z592 68),Z4521,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5405 u26 26) u90 90),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2493,(R Z6830 u95 95),Z2493,Z2493⟩,Z3327⟩,⟨⟨(R Z914 u90 90),Z4713,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u53 Z1874 53),Z5733,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2710,(R (R Z7172 u64 64) u128 128),Z2710,Z2710⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R (R Z4788 u26 26) u78 78) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1945 u46 46),Z5802,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2743 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3882,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1129,(R (R Z5074 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2067,Z6074,Z2067,Z2067⟩,⟨Z2908,(R (R Z7732 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4281 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,(R (R Z5334 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2287,(R (R Z6626 u64 64) u128 128),Z2287,Z2287⟩,Z3076⟩,⟨⟨Z664,Z4597,Z664,Z664⟩,⟨(R Z1764 u106 106),Z5551,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2600,(R (R Z6958 u64 64) u128 128),Z2600,Z2600⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3739,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4823 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1970,Z5827,Z1970,Z1970⟩,⟨(R u53 Z2760 53),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z3988 u26 26) u78 78) u90 90),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1176 u95 95),Z5162,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z6230 u64 64) u128 128),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2930 121),(R (R Z7802 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z523,(R (R Z4303 u26 26) u90 90),Z523,Z523⟩,⟨Z1473,(R (R Z5368 u26 26) u90 90),Z1473,Z1473⟩,⟨Z2376,Z6716,Z2376,Z2376⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z758,Z4622,Z758,Z758⟩,⟨Z1813,Z5654,Z1813,Z1813⟩,⟨Z2659,(R (R Z7052 u64 64) u128 128),Z2659,Z2659⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3803,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R Z4858 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2010,Z5854,Z2010,Z2010⟩,⟨(R u53 Z2808 53),Z7576,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4126 u26 26) u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1215,Z5226,Z1215,Z1215⟩,⟨Z2189,(R Z6334 u46 46),Z2189,Z2189⟩,Z2946⟩,⟨⟨(R u4 Z563 4),Z4478,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1541 96),(R (R Z5393 u26 26) u90 90),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u47 Z2412 47),Z6781,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3209⟩,⟨⟨(R u65 Z849 65),Z4674,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),Z5720,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2694,(R Z7124 u46 46),Z2694,Z2694⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3858,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1108,(R Z4889 u78 78),Z1108,Z1108⟩,⟨Z2042,Z5962,Z2042,Z2042⟩,⟨(R u117 Z2846 117),Z7665,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4220,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5286,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2240 u111 111),Z6470,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z621 u15 15),Z4530,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1692 65),(R (R Z5409 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2502 u111 111),(R (R (R Z6855 u64 64) u95 95) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3351⟩,⟨⟨(R Z938 u27 27),Z4725,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1887 53),Z5744,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2716,(R (R Z7256 u64 64) u128 128),Z2716,Z2716⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R (R (R Z4793 u26 26) u78 78) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1949 u46 46),Z5810,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2748 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3938,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1137,(R (R Z5080 u26 26) u90 90),Z1137,Z1137⟩,⟨Z2072,(R (R Z6100 u64 64) u128 128),Z2072,Z2072⟩,⟨(R u57 Z2914 57),Z7754,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z440,(R (R Z4285 u26 26) u90 90),Z440,Z440⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5338 u26 26) u90 90),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R Z2292 u106 106),(R (R Z6652 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3098⟩,⟨⟨(R Z677 u46 46),Z4604,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1782,Z5557,Z1782,Z1782⟩,⟨Z2608,(R Z6978 u46 46),Z2608,Z2608⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3759,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4840 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1974,Z5833,Z1974,Z1974⟩,⟨(R u117 Z2780 117),Z7510,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4018 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1180 u95 95),Z5184,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 Z2125 121),Z6274,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4310 u26 26) u90 90),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R Z1496 u95 95),(R (R Z5372 u26 26) u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2395 u106 106),Z6734,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3158⟩,⟨⟨(R Z784 u32 32),Z4633,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1817,Z5673,Z1817,Z1817⟩,⟨Z2665,(R Z7064 u46 46),Z2665,Z2665⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3809,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1082,(R Z4871 u78 78),Z1082,Z1082⟩,⟨(R Z2024 u111 111),Z5860,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2818 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4154,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1219 96),Z5253,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u47 Z2207 47),Z6362,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z577 68),Z4501,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1644 96),(R (R Z5397 u26 26) u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u47 (R Z2423 u15 15) 47),(R Z6789 u46 46),(R u47 (R Z2423 u15 15) 47),(R u47 (R Z2423 u15 15) 47)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R Z885 u26 26),Z4685,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1857 68),Z5724,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2700,(R Z7137 u95 95),Z2700,Z2700⟩,Z3551⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3862,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,(R Z4893 u78 78),Z1116,Z1116⟩,⟨Z2052,Z5978,Z2052,Z2052⟩,⟨Z2859,(R Z7674 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z384,Z4241,Z384,Z384⟩,⟨(R u91 Z1369 91),Z5291,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u42 Z2245 42),(R (R Z6490 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u79 Z640 79),Z4541,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1706,(R (R Z5413 u26 26) u90 90),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6862 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3357⟩,⟨⟨(R u91 Z945 91),(R (R (R Z4752 u26 26) u78 78) u90 90),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u117 Z1903 117),Z5750,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2725 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3674,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z956,(R Z4766 u78 78),Z956,Z956⟩,⟨(R u117 Z1913 117),Z5792,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3875,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1122,(R Z4898 u78 78),Z1122,Z1122⟩,⟨Z2059,Z6006,Z2059,Z2059⟩,⟨(R Z2881 u64 64),(R Z7693 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4265 u26 26) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1387 91),Z5308,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2267,Z6542,Z2267,Z2267⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z653,Z4550,Z653,Z653⟩,⟨Z1739,Z5523,Z1739,Z1739⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4798 u26 26) u78 78) u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1959,Z5815,Z1959,Z1959⟩,⟨Z2753,Z7461,Z2753,Z2753⟩⟩,⟨⟨Z248,Z3963,Z248,Z248⟩,⟨Z1153,(R (R Z5086 u26 26) u90 90),Z1153,Z1153⟩,⟨Z2079,(R (R Z6166 u64 64) u128 128),Z2079,Z2079⟩,⟨(R u57 Z2921 57),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4291 u26 26) u90 90),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u96 Z1439 96),(R (R Z5356 u26 26) u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2328,(R Z6674 u46 46),Z2328,Z2328⟩,(R Z3103 u128 128)⟩,⟨⟨(R u79 Z742 79),Z4612,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1792,Z5565,Z1792,Z1792⟩,⟨Z2634,(R (R Z7015 u64 64) u128 128),Z2634,Z2634⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3780,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4848 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u47 Z1982 47),Z5838,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2785 117),(R (R Z7545 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4030 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1192,(R (R Z5200 u26 26) u90 90),Z1192,Z1192⟩,⟨(R u42 Z2151 42),Z6306,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2939 121),(R (R Z7832 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4388,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1508,(R (R Z5386 u26 26) u90 90),Z1508,Z1508⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6747 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4642,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u4 Z1828 4),Z5686,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2672,(R (R Z7081 u64 64) u128 128),Z2672,Z2672⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3829,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1098,(R Z4876 u78 78),Z1098,Z1098⟩,⟨(R Z2029 u111 111),Z5867,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2833 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4177,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1226 96),Z5278,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2225,Z6410,Z2225,Z2225⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z587 68),Z4517,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5402 u26 26) u90 90),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2472,Z6823,Z2472,Z2472⟩,Z3321⟩,⟨⟨Z903,Z4696,Z903,Z903⟩,⟨(R u68 Z1864 68),Z5729,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2706,(R (R Z7162 u64 64) u128 128),Z2706,Z2706⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R Z4782 u78 78),Z970,Z970⟩,⟨Z1925,Z5797,Z1925,Z1925⟩,⟨(R u117 Z2740 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3879,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1126,(R Z4902 u78 78),Z1126,Z1126⟩,⟨Z2064,(R (R Z6028 u64 64) u128 128),Z2064,Z2064⟩,⟨Z2904,(R (R Z7717 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4277 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1391 91),(R (R Z5331 u26 26) u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2276,Z6562,Z2276,Z2276⟩,(R Z3073 u64 64)⟩,⟨⟨Z658,Z4594,Z658,Z658⟩,⟨Z1761,Z5535,Z1761,Z1761⟩,⟨Z2582,Z6934,Z2582,Z2582⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z4818 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1965,Z5822,Z1965,Z1965⟩,⟨(R u53 Z2757 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z254,(R (R (R Z3985 u26 26) u78 78) u90 90),Z254,Z254⟩,⟨Z1165,Z5136,Z1165,Z1165⟩,⟨Z2083,Z6206,Z2083,Z2083⟩,⟨(R u57 Z2927 57),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4298 u26 26) u90 90),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1469,(R (R Z5365 u26 26) u90 90),Z1469,Z1469⟩,⟨(R Z2345 u111 111),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z4617,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨Z1803,Z5583,Z1803,Z1803⟩,⟨Z2646,(R (R Z7030 u64 64) u128 128),Z2646,Z2646⟩,Z3456⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3787,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4855 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u47 Z1995 47),Z5848,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2789 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4046 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u96 Z1210 96),(R (R Z5206 u26 26) u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u42 Z2160 42),Z6322,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2943 121),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4418,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1528 96),(R (R Z5390 u26 26) u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u47 Z2406 47),(R Z6770 u95 95),(R u47 Z2406 47),(R u47 Z2406 47)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u65 Z840 65),Z4663,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1836 4),Z5717,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2683,(R (R Z7106 u64 64) u128 128),Z2683,Z2683⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3837,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1104,(R Z4883 u78 78),Z1104,Z1104⟩,⟨Z2036,Z5872,Z2036,Z2036⟩,⟨(R u117 Z2843 117),(R (R Z7656 u46 46) u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4190 u26 26) u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1253 57),Z5283,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2237 u111 111),Z6461,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u57 Z3002 57)⟩,⟨⟨Z599,Z4522,Z599,Z599⟩,⟨Z1659,(R (R Z5406 u26 26) u90 90),Z1659,Z1659⟩,⟨Z2495,(R Z6844 u46 46),Z2495,Z2495⟩,Z3331⟩,⟨⟨(R Z915 u90 90),Z4717,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u53 Z1879 53),Z5737,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2713,(R (R Z7201 u64 64) u128 128),Z2713,Z2713⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4790 u26 26) u78 78) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1946 u46 46),Z5805,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2744 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3883,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1130,(R (R Z5076 u26 26) u90 90),Z1130,Z1130⟩,⟨Z2068,Z6078,Z2068,Z2068⟩,⟨(R Z2909 u128 128),(R (R (R Z7740 u64 64) u95 95) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4282 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R Z5335 u26 26) u90 90),(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨(R Z2289 u106 106),(R (R Z6628 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3086⟩,⟨⟨Z666,Z4598,Z666,Z666⟩,⟨Z1765,Z5552,Z1765,Z1765⟩,⟨Z2601,(R Z6967 u46 46),Z2601,Z2601⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3741,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4824 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1971,Z5828,Z1971,Z1971⟩,⟨(R u53 Z2761 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3994 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1177 u95 95),Z5163,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6234,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2931 121),(R Z7804 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R Z4305 u26 26) u90 90),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1479,(R (R Z5369 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2377,Z6719,Z2377,Z2377⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4625,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1814,Z5655,Z1814,Z1814⟩,⟨Z2660,Z7053,Z2660,Z2660⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3805,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R Z4868 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2013,Z5855,Z2013,Z2013⟩,⟨(R u53 Z2809 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4128 u26 26) u90 90),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1216 96),Z5234,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u47 Z2194 47),Z6342,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z564 4),Z4482,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R Z5394 u26 26) u90 90),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u47 Z2413 47),Z6783,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3211⟩,⟨⟨Z859,Z4676,Z859,Z859⟩,⟨(R u68 Z1851 68),Z5721,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2695,(R (R Z7127 u64 64) u128 128),Z2695,Z2695⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3859,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1110,(R Z4890 u78 78),Z1110,Z1110⟩,⟨Z2044,Z5966,Z2044,Z2044⟩,⟨(R u117 Z2847 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4222,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5287,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2241 u111 111),Z6474,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u79 Z637 79),Z4532,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1694 65),(R (R Z5410 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6856,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3352⟩,⟨⟨Z940,Z4726,Z940,Z940⟩,⟨(R u53 Z1888 53),Z5745,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2717,(R (R Z7271 u64 64) u128 128),Z2717,Z2717⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R (R (R Z4794 u26 26) u78 78) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1950 u46 46),Z5811,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2749 117),Z7448,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3939,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1140,(R (R Z5081 u26 26) u90 90),Z1140,Z1140⟩,⟨Z2073,Z6106,Z2073,Z2073⟩,⟨(R u57 Z2916 57),(R (R Z7758 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u42 Z453 42),(R (R Z4286 u26 26) u90 90),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5339 u26 26) u90 90),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2293,Z6666,Z2293,Z2293⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z678 u46 46),Z4605,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1787,Z5558,Z1787,Z1787⟩,⟨Z2609,(R (R Z6981 u64 64) u128 128),Z2609,Z2609⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3763,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4842 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1975,Z5834,Z1975,Z1975⟩,⟨(R u117 Z2781 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z281,(R Z4022 u78 78),Z281,Z281⟩,⟨(R Z1181 u95 95),Z5185,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 Z2126 121),(R (R Z6290 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2935 121),(R (R Z7817 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4311 u26 26) u90 90),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1497 u95 95),(R (R Z5382 u26 26) u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6738,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4634,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1818,Z5675,Z1818,Z1818⟩,⟨Z2666,(R (R Z7067 u64 64) u128 128),Z2666,Z2666⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3823,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1087,(R Z4872 u78 78),Z1087,Z1087⟩,⟨(R Z2025 u111 111),Z5861,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2819 53),(R (R Z7601 u46 46) u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4158,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1221,Z5259,Z1221,Z1221⟩,⟨Z2213,Z6370,Z2213,Z2213⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u68 Z580 68),Z4505,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1646 96),(R (R Z5398 u26 26) u90 90),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2454,(R (R Z6792 u64 64) u128 128),Z2454,Z2454⟩,(R (R (R Z3260 u95 95) u111 111) u128 128)⟩,⟨⟨Z887,Z4689,Z887,Z887⟩,⟨(R u68 Z1859 68),Z5725,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2701,(R (R Z7141 u46 46) u95 95),Z2701,Z2701⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3866,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1117,(R Z4894 u78 78),Z1117,Z1117⟩,⟨Z2055,Z5990,Z2055,Z2055⟩,⟨Z2865,(R (R Z7677 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨Z387,Z4246,Z387,Z387⟩,⟨(R u91 Z1370 91),Z5294,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2248,(R (R Z6491 u64 64) u128 128),Z2248,Z2248⟩,(R u121 Z3036 121)⟩,⟨⟨(R u79 Z641 79),Z4542,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1712,(R (R Z5414 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6868 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3359⟩,⟨⟨(R u91 Z948 91),(R Z4756 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1905 117),Z5751,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2726 53),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z958 91),(R Z4767 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1914 117),Z5793,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2737 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3876,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1123,(R Z4899 u78 78),Z1123,Z1123⟩,⟨Z2060,Z6010,Z2060,Z2060⟩,⟨(R Z2883 u64 64),(R (R Z7696 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4266 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5310,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2273,Z6546,Z2273,Z2273⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z654,Z4551,Z654,Z654⟩,⟨Z1744,Z5531,Z1744,Z1744⟩,⟨Z2560,(R (R Z6883 u64 64) u128 128),Z2560,Z2560⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4814 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1961,Z5816,Z1961,Z1961⟩,⟨(R u53 Z2754 53),Z7466,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z249,Z3966,Z249,Z249⟩,⟨Z1156,(R (R Z5087 u26 26) u90 90),Z1156,Z1156⟩,⟨Z2080,(R (R Z6168 u64 64) u128 128),Z2080,Z2080⟩,⟨(R u57 Z2922 57),(R (R Z7768 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4292 u26 26) u90 90),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1450,(R (R Z5359 u26 26) u90 90),Z1450,Z1450⟩,⟨Z2330,Z6682,Z2330,Z2330⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4613,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1796,Z5568,Z1796,Z1796⟩,⟨Z2635,(R Z7018 u46 46),Z2635,Z2635⟩,Z3451⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3782,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4850 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1984,Z5839,Z1984,Z1984⟩,⟨(R u117 Z2786 117),(R (R Z7551 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4037 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1195,(R (R Z5201 u26 26) u90 90),Z1195,Z1195⟩,⟨(R (R u42 Z2157 42) u46 46),Z6310,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u121 Z2940 121),(R (R Z7836 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4409,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1509,(R (R Z5387 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u47 Z2402 47),(R (R Z6763 u64 64) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3203⟩,⟨⟨(R u96 Z803 96),Z4646,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1831 4),Z5700,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2673,Z7087,Z2673,Z2673⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3830,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1099,(R Z4880 u78 78),Z1099,Z1099⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨(R u117 Z2834 117),Z7650,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4182,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1228 96),Z5280,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2230,Z6422,Z2230,Z2230⟩,(R (R Z2998 u90 90) u106 106)⟩,⟨⟨(R u68 Z589 68),Z4518,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z5403 u26 26) u90 90),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6827,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3323⟩,⟨⟨(R Z911 u90 90),Z4702,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1865,Z5730,Z1865,Z1865⟩,⟨Z2707,(R (R Z7166 u64 64) u128 128),Z2707,Z2707⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4785 u26 26) u78 78) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1928,Z5798,Z1928,Z1928⟩,⟨(R u117 Z2741 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3880,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1127,(R Z4903 u78 78),Z1127,Z1127⟩,⟨Z2065,Z6042,Z2065,Z2065⟩,⟨(R Z2906 u128 128),(R (R Z7726 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4278 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z5332 u26 26) u90 90),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2278,(R (R Z6566 u64 64) u128 128),Z2278,Z2278⟩,(R Z3074 u64 64)⟩,⟨⟨Z660,Z4595,Z660,Z660⟩,⟨(R Z1762 u106 106),Z5539,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2583,Z6940,Z2583,Z2583⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z4820 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,Z5824,Z1966,Z1966⟩,⟨(R u53 Z2758 53),(R (R Z7478 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z264,(R (R (R Z3986 u26 26) u78 78) u90 90),Z264,Z264⟩,⟨Z1167,Z5157,Z1167,Z1167⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6214,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2928 57),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4301 u26 26) u90 90),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1471,(R (R Z5366 u26 26) u90 90),Z1471,Z1471⟩,⟨Z2346,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2346,Z2346⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),Z4618,(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨Z1805,Z5584,Z1805,Z1805⟩,⟨Z2649,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2649,Z2649⟩,Z3458⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3789,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4856 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2007,Z5849,Z2007,Z2007⟩,⟨Z2806,Z7567,Z2806,Z2806⟩⟩,⟨⟨Z330,(R Z4047 u78 78),Z330,Z330⟩,⟨Z1212,(R (R Z5207 u26 26) u90 90),Z1212,Z1212⟩,⟨(R (R u42 Z2161 42) u46 46),Z6326,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u121 Z2944 121),(R (R Z7848 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4469,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1530 96),(R (R Z5391 u26 26) u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 Z2407 47),(R Z6775 u46 46),(R u47 Z2407 47),(R u47 Z2407 47)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u65 Z843 65),Z4666,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1837 4),Z5718,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2684,Z7112,Z2684,Z2684⟩,Z3533⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3840,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1105,(R Z4885 u78 78),Z1105,Z1105⟩,⟨Z2038,Z5954,Z2038,Z2038⟩,⟨(R u117 Z2844 117),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4206,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1254 57),Z5284,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2238 u111 111),Z6462,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u57 Z3010 57)⟩,⟨⟨Z609,Z4524,Z609,Z609⟩,⟨(R u1 Z1663 1),(R (R Z5407 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,(R (R Z6847 u64 64) u128 128),Z2498,Z2498⟩,Z3337⟩,⟨⟨(R Z916 u90 90),Z4718,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u53 Z1883 53),Z5740,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2714,(R (R Z7237 u64 64) u128 128),Z2714,Z2714⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4791 u26 26) u78 78) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1947,Z5807,Z1947,Z1947⟩,⟨(R u117 Z2745 117),Z7428,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3884,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1134,(R (R Z5077 u26 26) u90 90),Z1134,Z1134⟩,⟨Z2070,(R Z6086 u46 46),Z2070,Z2070⟩,⟨(R Z2910 u128 128),(R (R Z7747 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4283 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5336 u26 26) u90 90),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2290 u106 106),Z6634,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3092⟩,⟨⟨Z669,Z4600,Z669,Z669⟩,⟨Z1771,Z5555,Z1771,Z1771⟩,⟨Z2602,(R (R Z6970 u64 64) u128 128),Z2602,Z2602⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3750,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1018,(R Z4825 u78 78),Z1018,Z1018⟩,⟨Z1972,Z5829,Z1972,Z1972⟩,⟨(R u53 Z2762 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z277,(R Z4002 u78 78),Z277,Z277⟩,⟨Z1178,Z5164,Z1178,Z1178⟩,⟨(R u121 Z2121 121),Z6246,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2932 121),(R (R Z7807 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4306 u26 26) u90 90),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1481,(R (R Z5370 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2382,Z6732,Z2382,Z2382⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z780 u15 15),Z4626,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1815,Z5662,Z1815,Z1815⟩,⟨Z2661,Z7058,Z2661,Z2661⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3806,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1070,(R Z4869 u78 78),Z1070,Z1070⟩,⟨Z2016,Z5856,Z2016,Z2016⟩,⟨(R u53 Z2810 53),Z7586,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4134,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1217 96),Z5249,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u47 Z2196 47),(R (R Z6346 u64 64) u128 128),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z566 4),Z4486,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1568,(R (R Z5395 u26 26) u90 90),Z1568,Z1568⟩,⟨(R u47 Z2415 47),(R Z6784 u95 95),(R u47 Z2415 47),(R u47 Z2415 47)⟩,(R Z3233 u64 64)⟩,⟨⟨Z864,Z4677,Z864,Z864⟩,⟨(R u68 Z1853 68),Z5722,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2697,(R Z7133 u46 46),Z2697,Z2697⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3860,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1113,(R Z4891 u78 78),Z1113,Z1113⟩,⟨Z2046,Z5970,Z2046,Z2046⟩,⟨(R u117 Z2848 117),Z7671,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4229,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),Z5288,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R Z6478 u46 46),Z2242,Z2242⟩,(R u121 Z3027 121)⟩,⟨⟨(R u79 Z638 79),Z4534,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1698 65),(R (R Z5411 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6857,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3353⟩,⟨⟨(R Z941 u27 27),Z4729,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1891 53),Z5746,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2718,(R (R Z7277 u64 64) u128 128),Z2718,Z2718⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4795 u26 26) u78 78) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1951,Z5812,Z1951,Z1951⟩,⟨(R u117 Z2750 117),(R Z7449 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3950,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,(R (R Z5082 u26 26) u90 90),Z1146,Z1146⟩,⟨Z2076,Z6110,Z2076,Z2076⟩,⟨(R u57 Z2917 57),(R Z7759 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4288 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u91 Z1429 91),(R (R Z5352 u26 26) u90 90),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2294 u106 106),(R (R Z6669 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u79 Z732 79),Z4606,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1788,Z5559,Z1788,Z1788⟩,⟨Z2610,(R (R Z6991 u64 64) u128 128),Z2610,Z2610⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3775,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4843 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1976,Z5835,Z1976,Z1976⟩,⟨(R u117 Z2782 117),Z7520,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4023 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1182,Z5189,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6294,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2936 121),(R (R Z7822 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4312 u26 26) u90 90),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1498,(R (R Z5383 u26 26) u90 90),Z1498,Z1498⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6739 u95 95),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u79 Z791 79),Z4637,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u4 Z1822 4),Z5677,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,Z7072,Z2667,Z2667⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3826,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1088,(R Z4873 u78 78),Z1088,Z1088⟩,⟨Z2026,Z5864,Z2026,Z2026⟩,⟨(R u53 Z2820 53),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4162,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1222 96),Z5260,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2217,Z6372,Z2217,Z2217⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u68 Z581 68),Z4506,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1649 96),(R (R Z5399 u26 26) u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u47 Z2459 47),(R Z6802 u46 46),(R u47 Z2459 47),(R u47 Z2459 47)⟩,(R (R (R Z3261 u95 95) u111 111) u128 128)⟩,⟨⟨(R Z890 u26 26),Z4690,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u68 Z1860 68),Z5726,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2703,(R (R (R Z7144 u64 64) u95 95) u128 128),Z2703,Z2703⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3868,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,(R Z4895 u78 78),Z1118,Z1118⟩,⟨Z2056,(R Z5994 u95 95),Z2056,Z2056⟩,⟨Z2869,(R (R Z7681 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z389 1),Z4249,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1375 91),Z5298,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u42 Z2254 42),(R (R Z6492 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u121 Z3037 121)⟩,⟨⟨Z644,Z4545,Z644,Z644⟩,⟨(R u42 Z1723 42),(R (R Z5415 u26 26) u90 90),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6873 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3373⟩,⟨⟨Z950,(R Z4757 u78 78),Z950,Z950⟩,⟨(R u117 Z1907 117),Z5752,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2728 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27269 ok27269)
