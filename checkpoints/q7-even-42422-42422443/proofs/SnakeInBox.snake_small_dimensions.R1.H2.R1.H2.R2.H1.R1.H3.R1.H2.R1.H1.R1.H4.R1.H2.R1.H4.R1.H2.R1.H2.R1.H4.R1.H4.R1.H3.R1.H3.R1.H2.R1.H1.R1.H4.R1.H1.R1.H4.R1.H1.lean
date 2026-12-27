import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s42650 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2056411) (lf 6789194540624220913696) (lf 90117)) (node (lf 122606352326799) (lf 11678031918) (lf 122606352326799) (lf 122606352326799)) (node (lf 12416622745) (lf 8043744285419708792884) (lf 12416622745) (lf 12416622745)) (node (lf 12765696389844702937114) (lf 1022424878693253158) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 1253509) (lf 3326229) (lf 8560118009296671146032) (lf 1253509)) (node (lf 10847144904496058220550) (lf 15435874309) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161600707) (lf 126458467762266) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 1022435875957178438) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5436088337) (lf 3211591) (lf 5436088337) (lf 5436088337)) (node (lf 103915728511141) (lf 131950321729632) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663171) (lf 1022424876948422668) (lf 1663171) (lf 1663171)) (node (lf 2056395) (lf 8191201122429109239820) (lf 2056395) (lf 2056395))) (node (node (lf 5972959257) (lf 3408241) (lf 5972959257) (lf 5972959257)) (node (lf 1080961229026295952) (lf 1135033560538775654) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107603027) (lf 1022439171270885398) (lf 6107603027) (lf 6107603027)) (node (lf 8892402629997261095088) (lf 1153049057888632852) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1335429) (lf 14093884496544902529118) (lf 8560172043696106668064) (lf 1335429)) (node (lf 8191210140627843072142) (lf 98964972666932) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399648939) (lf 112162668904506) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825498701911) (lf 1022435874480783408) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 5033385995) (lf 3359011) (lf 1153035865627951152) (lf 5033385995)) (node (lf 7046766629) (lf 963882479503720524) (lf 7046766629) (lf 7046766629)) (node (lf 1026930679425286276) (lf 138554572243056) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 1130531064315183192) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3422724115) (lf 3473749) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 1144040757645852679) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 1022408384407977998) (lf 13758980237) (lf 13758980237)) (node (lf 16980517101) (lf 1153009475066789902) (lf 16980517101) (lf 16980517101))) (node (node (lf 1270046982567772170) (lf 3375485) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 33538661834773) (lf 139649520484396) (lf 33538661834773) (lf 33538661834773)) (node (lf 12544308436063486509076) (lf 1130522264061280282) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007267) (lf 7305658333195195957270) (lf 2007267) (lf 2007267)))) (node (node (node (lf 565253) (lf 17249050865) (lf 1153018272636338212) (lf 565253)) (node (lf 11476967587) (lf 12483354682) (lf 11476967587) (lf 11476967587)) (node (lf 1423205656064065580) (lf 9298140900131284402234) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 53332689952801) (lf 140754334187576) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9887797121270128132100) (lf 3457327) (lf 8191291220809935880252) (lf 9887797121270128132100)) (node (lf 3154485291) (lf 125353251864660) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 1144046255204073556) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 6051198665889813790732) (lf 15638257833) (lf 15638257833))) (node (node (lf 46732801155093) (lf 3473755) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403519221903) (lf 12483543098) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966988943) (lf 1022407285298987028) (lf 14966988943) (lf 14966988943)) (node (lf 16175194343) (lf 1153040261392826382) (lf 16175194343) (lf 16175194343))) (node (node (lf 120407194820747) (lf 98966650789940) (lf 120407194820747) (lf 120407194820747)) (node (lf 103916265447573) (lf 119858445107246) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 1022424878290599968) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 8191237156723686408214) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 204807) (lf 3178765) (lf 6936768496512700645414) (lf 204807)) (node (lf 125905692565667) (lf 14362001413) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325179) (lf 14630469716) (lf 17114325179) (lf 17114325179)) (node (lf 59930430971941) (lf 1022435875420307518) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10671497359) (lf 3440955) (lf 8191327254005001420868) (lf 10671497359)) (node (lf 26941055131661) (lf 1135024762902249558) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270277) (lf 9372081028500401651824) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 1153009474932572172) (lf 909355) (lf 909355))) (node (node (lf 118208171548823) (lf 3539301) (lf 118208171548823) (lf 118208171548823)) (node (lf 11215841098488869093392) (lf 981902377114878038) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843418129) (lf 140754333892628) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 7674584206371291693076) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12684894349) (lf 139648581017726) (lf 12684894349) (lf 12684894349)) (node (lf 12819259559) (lf 12080283700) (lf 12819259559) (lf 12819259559)) (node (lf 53332287348761) (lf 1022420480512458788) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248887001) (lf 1153018271965249562) (lf 17248887001) (lf 17248887001))))) (node (node (node (node (lf 155655) (lf 14020088513050675347516) (lf 8560081971703559094304) (lf 155655)) (node (lf 122606218076311) (lf 1035923580867362862) (lf 122606218076311) (lf 122606218076311)) (node (lf 12416622761) (lf 981883681256456244) (lf 12416622761) (lf 12416622761)) (node (lf 14967070875) (lf 1022435873809694758) (lf 14967070875) (lf 14967070875))) (node (node (lf 1384593) (lf 3277079) (lf 7969840213335401267248) (lf 1384593)) (node (lf 11745419427) (lf 16107217008) (lf 11745419427) (lf 11745419427)) (node (lf 55530505183301) (lf 15301640288) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 140754334302278) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879456911) (lf 3342663) (lf 11879456911) (lf 11879456911)) (node (lf 130304812916909) (lf 138546787385351) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504331) (lf 1130517865075179532) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 1153040261258608652) (lf 1941613) (lf 1941613))) (node (node (lf 12416393367) (lf 3506545) (lf 12416393367) (lf 12416393367)) (node (lf 3557187619) (lf 98967589650476) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 140754333909014) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 1153006177068728342) (lf 974965) (lf 974965)))) (node (node (node (lf 1335431) (lf 115457101795695841518534718) (lf 1153030366995988512) (lf 1335431)) (node (lf 1297089471455625232) (lf 981883683739484212) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224227824150620029098) (lf 12483035194) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699612375) (lf 140749300523056) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 13624254603) (lf 3227941) (lf 7674692312553558081592) (lf 13624254603)) (node (lf 11342766245) (lf 112159246516300) (lf 11342766245) (lf 11342766245)) (node (lf 12027664485213765386246) (lf 8412697194487219961932) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129454243881) (lf 1130531064717836382) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10134659219) (lf 3408215) (lf 10134659219) (lf 10134659219)) (node (lf 34637904994319) (lf 1144052852877934716) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906513101) (lf 1022424877082640398) (lf 15906513101) (lf 15906513101)) (node (lf 15906676941) (lf 7674593210272011567118) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671579283) (lf 3473789) (lf 10671579283) (lf 10671579283)) (node (lf 64325255864341) (lf 8043744281021662281772) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232775720983) (lf 140752723329050) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056403) (lf 7674638250666331865110) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1613957) (lf 3227907) (lf 7010609514903689986084) (lf 1613957)) (node (lf 1351717) (lf 102263507550266) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 9298185936127558189114) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585320401457250336) (lf 1130517868296405052) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 13758472331) (lf 3309873) (lf 1153040264479834172) (lf 13758472331)) (node (lf 3959775243) (lf 138547391594580) (lf 3959775243) (lf 3959775243)) (node (lf 7047028807) (lf 9371972927815693402198) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 6124994649384040972300) (lf 15638241481) (lf 15638241481))) (node (node (lf 10182981059645284720644) (lf 3318163) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 7010555477762724118670) (lf 1294420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966907023) (lf 1022420479438716948) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 6789077440436839301140) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805797005) (lf 1294471) (lf 10805797005) (lf 10805797005)) (node (lf 6936804533563976614036) (lf 131953073193006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631495) (lf 1130517866417356832) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549861) (lf 8191291199919214952470) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 335877) (lf 3293453) (lf 1153018272770555942) (lf 335877)) (node (lf 125906229469349) (lf 14630469637) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 16107044948) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280612) (lf 140754334236734) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11745222795) (lf 3244349) (lf 1153035867104346182) (lf 11745222795)) (node (lf 26941055082509) (lf 1026940570734198874) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 1022398488668962828) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 1153011673955860492) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14429642899) (lf 3457383) (lf 14429642899) (lf 14429642899)) (node (lf 11216124826914660876304) (lf 1144031963700510806) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12396716465226405969936) (lf 1022407285433204758) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419347177) (lf 7674674278363839266836) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220749) (lf 11543814188) (lf 1220749) (lf 1220749)) (node (lf 104465954128038) (lf 125356405981236) (lf 104465954128038) (lf 104465954128038)) (node (lf 12691760790363645214744) (lf 1022425978070679588) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140753864818904) (lf 1153024869035114522) (lf 140753864818904) (lf 140753864818904))))) (node (node (node (node (lf 286731) (lf 1711436585663037500) (lf 1153022670414479392) (lf 286731)) (node (lf 105014031999119) (lf 1144009971319816199) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576115739) (lf 1035926877187604532) (lf 34638576115739) (lf 34638576115739)) (node (lf 16980336845) (lf 1044959919260631078) (lf 16980336845) (lf 16980336845))) (node (node (lf 1646761) (lf 3195163) (lf 7305793455477668479024) (lf 1646761)) (node (lf 8486285992611741450374) (lf 16912523388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 17046683744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 1130525566220091472) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14026940557) (lf 3178833) (lf 14026940557) (lf 14026940557)) (node (lf 130303739076749) (lf 1035953267547095140) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124497688531386436) (lf 1044959917515800588) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194605) (lf 6936651389728249266190) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563877013) (lf 3473779) (lf 14563877013) (lf 14563877013)) (node (lf 12148170915) (lf 11543412780) (lf 12148170915) (lf 12148170915)) (node (lf 981902380672499858) (lf 1022408385213284378) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974947) (lf 7674566193072293806102) (lf 974947) (lf 974947)))) (node (node (node (lf 1597579) (lf 140203773386943) (lf 1153043561135718432) (lf 1597579)) (node (lf 1297089471455625232) (lf 1026919677798285319) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224227823600260169882) (lf 138550948364346) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699612319) (lf 1022424879901212728) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 11476885643) (lf 3211559) (lf 1153043562746331192) (lf 11476885643)) (node (lf 11879653541) (lf 1080976068271767559) (lf 11879653541) (lf 11879653541)) (node (lf 13490512067) (lf 9298185946023162839116) (lf 13490512067) (lf 13490512067)) (node (lf 13282128667113555558440) (lf 140754334580840) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403111059) (lf 3211609) (lf 10403111059) (lf 10403111059)) (node (lf 91277957943849737030778894) (lf 981879287370694700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15906480269) (lf 1022435872199081998) (lf 15906480269) (lf 15906480269)) (node (lf 15906480301) (lf 7674638246268285353998) (lf 15906480301) (lf 15906480301))) (node (node (lf 12550627475) (lf 3383707) (lf 12550627475) (lf 12550627475)) (node (lf 93091568025198314593337364) (lf 981879283209945132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65427317907527) (lf 1130494776672829472) (lf 65427317907527) (lf 65427317907527)) (node (lf 1728691) (lf 8191183113528157863958) (lf 1728691) (lf 1728691)))) (node (node (node (lf 319495) (lf 3514795) (lf 1153024869706203172) (lf 319495)) (node (lf 55528894341157) (lf 13690830853) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091061) (lf 119860458373196) (lf 16980091061) (lf 16980091061)) (node (lf 843875) (lf 1130525564877914172) (lf 843875) (lf 843875))) (node (node (lf 7527046280383705464964) (lf 3473717) (lf 1153035866567475262) (lf 7527046280383705464964)) (node (lf 11611234443) (lf 117656670437462) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 1026940568519573594) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 1153003977374351372) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 810731505810817156) (lf 3473761) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8781505959783715618958) (lf 15302115428) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 999913480043151502) (lf 1022425976996937748) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718383) (lf 1153003977911222292) (lf 17114718383) (lf 17114718383))) (node (node (lf 12684845205) (lf 117658348478550) (lf 12684845205) (lf 12684845205)) (node (lf 9002857884217955877012) (lf 8043744282121173909550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917878962176198) (lf 1130525562998865952) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8523800663) (lf 1153049058022850582) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 335897) (lf 3244303) (lf 7674692302657953431590) (lf 335897)) (node (lf 8412526037914533249156) (lf 786437) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1144019321196232862) (lf 14362083414) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 130307766132901) (lf 1022435875822960708) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1140973581) (lf 3547567) (lf 1153049061244076102) (lf 1140973581)) (node (lf 90673421238059478307651596) (lf 1135026961925505114) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107537483) (lf 1022405085738827788) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 7674638245168773726220) (lf 1941707) (lf 1941707))) (node (node (lf 1677910037) (lf 3260777) (lf 1677910037) (lf 1677910037)) (node (lf 132503030849705) (lf 1135026963469008986) (lf 132503030849705) (lf 132503030849705)) (node (lf 16174948557) (lf 1022420479572934678) (lf 16174948557) (lf 16174948557)) (node (lf 141303419347121) (lf 1153024868632461332) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88521357615255) (lf 94566926155820) (lf 88521357615255) (lf 88521357615255)) (node (lf 104465551376534) (lf 139650057355316) (lf 104465551376534) (lf 104465551376534)) (node (lf 14564384921) (lf 1022439172210409508) (lf 14564384921) (lf 14564384921)) (node (lf 140753059381432) (lf 1153035864151556122) (lf 140753059381432) (lf 140753059381432))))) (node (node (node (node (lf 548899) (lf 2089087) (lf 1153024869437767712) (lf 548899)) (node (lf 7010483411371519295630) (lf 12080021511) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 94905178124557991190806554) (lf 9371972909123995729972) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16913219788) (lf 1022420481317765168) (lf 16913219788) (lf 16913219788))) (node (node (lf 1812045835) (lf 3211553) (lf 1153029268558086192) (lf 1812045835)) (node (lf 3825541159) (lf 17046741118) (lf 3825541159) (lf 3825541159)) (node (lf 125907840311491) (lf 139653278580836) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071984270166999206) (lf 140754334384208) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7674638256168252850316) (lf 3293521) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8707655931444491223180) (lf 1080990363466727526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531337228) (lf 1022399588314824718) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389501005) (lf 6125039686479826386958) (lf 8389501005) (lf 8389501005))) (node (node (lf 7969822190145161576596) (lf 3309943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466515) (lf 125355869110316) (lf 1466515) (lf 1466515)) (node (lf 12544308436063486623812) (lf 1022425977399590938) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 811059) (lf 6936714444521079078934) (lf 811059) (lf 811059)))) (node (node (node (lf 7158066364012550996100) (lf 1148555359906676926) (lf 7674638258362913259556) (lf 7158066364012550996100)) (node (lf 1335331) (lf 1080962875676033076) (lf 1335331) (lf 1335331)) (node (lf 68723570860077) (lf 8412679170193105797178) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114587295) (lf 1022435875017654328) (lf 17114587295) (lf 17114587295))) (node (node (lf 42334217707533) (lf 3375405) (lf 8191237177614407335996) (lf 42334217707533)) (node (lf 15637815465) (lf 117656804573268) (lf 15637815465) (lf 15637815465)) (node (lf 15503777987) (lf 1135026961187029076) (lf 15503777987) (lf 15503777987)) (node (lf 15638257893) (lf 6936615359831718608908) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161240211) (lf 3342681) (lf 14161240211) (lf 14161240211)) (node (lf 97318524477583) (lf 837768497341087796) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966988999) (lf 140752723230734) (lf 14966988999) (lf 14966988999)) (node (lf 7584210991) (lf 1153024868229808142) (lf 7584210991) (lf 7584210991))) (node (node (lf 14698373275) (lf 3506559) (lf 14698373275) (lf 14698373275)) (node (lf 101716973740181) (lf 9297969756748374245422) (lf 101716973740181) (lf 101716973740181)) (node (lf 103366625961301253300994070) (lf 1022420480244023328) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566549) (lf 8191201127926667378710) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1368199) (lf 3227913) (lf 1153030367264423972) (lf 1368199)) (node (lf 88255274414894044026257412) (lf 688133) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823216705583) (lf 131955086458956) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 140754334220348) (lf 1892579) (lf 1892579))) (node (node (lf 1215997189231337478) (lf 3277113) (lf 1153030369411907652) (lf 1215997189231337478)) (node (lf 12550758563) (lf 1035945570965700694) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 1144052852273938528) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 6493974566855176880140) (lf 892971) (lf 892971))) (node (node (lf 1252047977019793414) (lf 3391845) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 62125695688745) (lf 17046945918) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071978770662473870) (lf 1022439171136667668) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129454063665) (lf 7674566191972782178324) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1548443) (lf 125354929872996) (lf 1548443) (lf 1548443)) (node (lf 12416606359) (lf 9298239972726016966702) (lf 12416606359) (lf 12416606359)) (node (lf 999917328870719638) (lf 140754333990944) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248985273) (lf 1153009475872096282) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1253511) (lf 3195157) (lf 1153035864956862502) (lf 1253511)) (node (lf 56627600613411) (lf 15301640197) (lf 56627600613411) (lf 56627600613411)) (node (lf 97322144410151951708749891) (lf 138552827412566) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 134705543946405) (lf 1044959921273897028) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 2214731789) (lf 3227973) (lf 1153043564893814872) (lf 2214731789)) (node (lf 97318390292621) (lf 125351037239303) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679563) (lf 1022413881831981068) (lf 1679563) (lf 1679563)) (node (lf 1958091) (lf 7674674273965792755724) (lf 1958091) (lf 1958091))) (node (node (lf 2214797333) (lf 3391851) (lf 2214797333) (lf 2214797333)) (node (lf 797232803100295312) (lf 138549069316192) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178579089) (lf 1022431474689376278) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 1153030366190682132) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88521357582479) (lf 1080958476085460999) (lf 88521357582479) (lf 88521357582479)) (node (lf 1405154423310975000) (lf 98962489638964) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 52232909840411) (lf 1022413883576811558) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007707) (lf 6493992592248802672672) (lf 1007707) (lf 1007707)))))) (node (node (node (node (node (lf 155653) (lf 2056379) (lf 7231916398394055458848) (lf 155653)) (node (lf 122608365609119) (lf 11677319175) (lf 122608365609119) (lf 122608365609119)) (node (lf 1515701) (lf 963869282746941492) (lf 1515701) (lf 1515701)) (node (lf 12765696388194831515674) (lf 1022425978204897318) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 1384581) (lf 3162391) (lf 1153022671488221232) (lf 1384581)) (node (lf 10847144907794660253702) (lf 15436128358) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14161633475) (lf 131956025983066) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 1022439174492110918) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5436219409) (lf 3227975) (lf 5436219409) (lf 5436219409)) (node (lf 97318390243469) (lf 131948912312327) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794251) (lf 1130511268005314572) (lf 1794251) (lf 1794251)) (node (lf 2056363) (lf 1153024868095590412) (lf 2056363) (lf 2056363))) (node (node (lf 5973155865) (lf 3441009) (lf 5973155865) (lf 5973155865)) (node (lf 1080961228892078224) (lf 1144040759793533030) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5704933395) (lf 1130525562327777302) (lf 5704933395) (lf 5704933395)) (node (lf 9445818464107209818288) (lf 6493947550754970746902) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1597573) (lf 14093884496544902529086) (lf 1153029267484344352) (lf 1597573)) (node (lf 8191210140077751713934) (lf 98961684070407) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399648923) (lf 12482936890) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451415) (lf 1044959919931719728) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 9597722763) (lf 3522851) (lf 1153040263674527792) (lf 9597722763)) (node (lf 3825606697) (lf 981896877879017548) (lf 3825606697) (lf 3825606697)) (node (lf 1026932878448541828) (lf 139654083887216) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498697) (lf 140752723837016) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5570207763) (lf 3490133) (lf 5570207763) (lf 5570207763)) (node (lf 34637904994347) (lf 1144046255204073479) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027432133) (lf 1022413881966198798) (lf 14027432133) (lf 14027432133)) (node (lf 16175177933) (lf 6936714440123032567822) (lf 16175177933) (lf 16175177933))) (node (node (lf 1270064574753816586) (lf 3391869) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 33538930286629) (lf 918828888426643500) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 1022439171539320858) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 8191102048734865047574) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1155205) (lf 141304291885296) (lf 6936804524210208047140) (lf 1155205)) (node (lf 12013838499) (lf 918836583665713157) (lf 12013838499) (lf 12013838499)) (node (lf 103916399665325) (lf 9371927876426256826426) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332287299617) (lf 1022424880169648188) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9887797121270329483268) (lf 3211569) (lf 1153035866433257532) (lf 9887797121270329483268)) (node (lf 3959791659) (lf 126452763508820) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 9298140915524447191126) (lf 4899528773) (lf 4899528773)) (node (lf 16175145189) (lf 6936642381429482881036) (lf 16175145189) (lf 16175145189))) (node (node (lf 10182836929063844724740) (lf 3490139) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 96218744414351) (lf 1080966175754420282) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730767) (lf 1022408384810631188) (lf 16040730767) (lf 16040730767)) (node (lf 17114734831) (lf 1153043559927758862) (lf 17114734831) (lf 17114734831))) (node (node (lf 120409073901723) (lf 1294341) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973625493) (lf 11677728814) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 1130511269347491872) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072821) (lf 1153029266813255702) (lf 2072821) (lf 2072821)))) (node (node (node (lf 335879) (lf 3195149) (lf 7674638259462424887334) (lf 335879)) (node (lf 125906229436579) (lf 14362386518) (lf 125906229436579) (lf 125906229436579)) (node (lf 105015911243935) (lf 786516) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731139018789) (lf 1130522266477199422) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11745239183) (lf 3473723) (lf 1153040265016705092) (lf 11745239183)) (node (lf 24741897609229) (lf 1144031962022789206) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 127558583541864) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 7674584201973245181964) (lf 811083) (lf 811083))) (node (node (lf 14429659287) (lf 3359079) (lf 14429659287) (lf 14429659287)) (node (lf 11216124826914795126824) (lf 117658348159062) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62128917192777) (lf 1022401787874983958) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363561) (lf 1153011674492731412) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1319053) (lf 139648581034110) (lf 1319053) (lf 1319053)) (node (lf 12819259543) (lf 117659824472116) (lf 12819259543) (lf 12819259543)) (node (lf 53332287332425) (lf 1130506871569350692) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248886969) (lf 7674674281662374150170) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 286727) (lf 1711436586065756220) (lf 1153018272367902752) (lf 286727)) (node (lf 105014032031887) (lf 1080959575597105159) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416622745) (lf 9298140896832749518900) (lf 12416622745) (lf 12416622745)) (node (lf 14698569931) (lf 1130522264866586662) (lf 14698569931) (lf 14698569931))) (node (node (lf 1646737) (lf 3293463) (lf 8191201142220318539824) (lf 1646737)) (node (lf 127005338427555) (lf 16107044871) (lf 127005338427555) (lf 127005338427555)) (node (lf 55531042054213) (lf 15435874400) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 1022435876628267088) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14026940559) (lf 3375437) (lf 14026940559) (lf 14026940559)) (node (lf 130304007577741) (lf 138547525812320) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 1022435872064864268) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 1153043559793541132) (lf 7584194661) (lf 7584194661))) (node (node (lf 14563877015) (lf 3359091) (lf 14563877015) (lf 14563877015)) (node (lf 3557187603) (lf 7527082324569524437036) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 1022405086678351898) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 6493974572352735019030) (lf 958563) (lf 958563)))) (node (node (node (lf 1597575) (lf 141304358887647) (lf 8560226086891635212320) (lf 1597575)) (node (lf 158336117121048) (lf 98964972765236) (lf 158336117121048) (lf 158336117121048)) (node (lf 9224227824150620029082) (lf 125356808634426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245099679) (lf 140754334122032) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 10403045515) (lf 3260709) (lf 1153024871048380472) (lf 10403045515)) (node (lf 11879653543) (lf 1026932874152804428) (lf 11879653543) (lf 11879653543)) (node (lf 12027736542807803314182) (lf 8486484170782192386124) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454227529) (lf 140752723886174) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (node (lf 34637770711055) (lf 11544018988) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432077) (lf 1022425976594284558) (lf 14027432077) (lf 14027432077)) (node (lf 15906676909) (lf 7969741115451901263886) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671579275) (lf 3506557) (lf 10671579275) (lf 10671579275)) (node (lf 33538661720085) (lf 963864884700430380) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426915254343) (lf 140754333941786) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056371) (lf 8191147084731138834454) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1105927) (lf 3260675) (lf 7674692301558441803812) (lf 1105927)) (node (lf 55528894275619) (lf 1080966172666970119) (lf 55528894275619) (lf 55528894275619)) (node (lf 16980091067) (lf 9372026955618059157562) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401054597152) (lf 1022435875286089788) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 11611021453) (lf 3326257) (lf 8560289152679581302844) (lf 11611021453)) (node (lf 11745468587) (lf 138547525812308) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 9298194958719975735382) (lf 5436416069) (lf 5436416069)) (node (lf 15638241449) (lf 6493929530858903093260) (lf 15638241449) (lf 15638241449))) (node (node (lf 10268876947) (lf 3375457) (lf 10268876947) (lf 10268876947)) (node (lf 8781505959783715651750) (lf 14362591318) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040648847) (lf 1130506870495608852) (lf 16040648847) (lf 16040648847)) (node (lf 1958119) (lf 6936651393026784149524) (lf 1958119) (lf 1958119))) (node (node (lf 12684894363) (lf 112160790339660) (lf 12684894363) (lf 12684894363)) (node (lf 9002857885867424759972) (lf 138550143057966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 1022435873407041568) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549813) (lf 1153035863883120662) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 204817) (lf 3326221) (lf 8560118003799113007142) (lf 204817)) (node (lf 125906229502117) (lf 14630821978) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 16912449620) (lf 17114325167) (lf 17114325167)) (node (lf 107598382910851810972958756) (lf 1022425980218163268) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 11745353871) (lf 3309885) (lf 8560262136579375169606) (lf 11745353871)) (node (lf 33538393350157) (lf 1026940570868416602) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769540) (lf 1130484879725854732) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958125) (lf 6936768482219049484300) (lf 1958125) (lf 1958125))) (node (node (lf 14429708439) (lf 3178857) (lf 14429708439) (lf 14429708439)) (node (lf 97318524526761) (lf 119857371414618) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396716473473078722576) (lf 1022408384944848918) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057856721) (lf 1153022669609173012) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1548437) (lf 11543830572) (lf 1548437) (lf 1548437)) (node (lf 104465954128022) (lf 126455917625396) (lf 104465954128022) (lf 104465954128022)) (node (lf 12691792317210438467608) (lf 1022431475628900388) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140753864818872) (lf 1153029267081691162) (lf 140753864818872) (lf 140753864818872))))) (node (node (node (node (lf 548875) (lf 17249050813) (lf 7674692299359418548256) (lf 548875)) (node (lf 122606218043535) (lf 837768495663366196) (lf 122606218043535) (lf 122606218043535)) (node (lf 94905178124558541550665770) (lf 1080962874132398132) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794253) (lf 140752723427366) (lf 1794253) (lf 1794253))) (node (node (lf 7379454317793767374980) (lf 3244315) (lf 7674728336952530599984) (lf 7379454317793767374980)) (node (lf 1384489) (lf 16912449543) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 126459138850916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777063) (lf 1044959922079203408) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879587985) (lf 3211601) (lf 11879587985) (lf 11879587985)) (node (lf 130304812884109) (lf 1035953267681312868) (lf 130304812884109) (lf 130304812884109)) (node (lf 12248998395249496195084) (lf 140752723214348) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501029) (lf 8191029986742780477454) (lf 8389501029) (lf 8389501029))) (node (node (lf 12416458905) (lf 3506547) (lf 12416458905) (lf 12416458905)) (node (lf 12148170899) (lf 117659287601196) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369429) (lf 1022413882771505178) (lf 48933972369429) (lf 48933972369429)) (node (lf 974931) (lf 8191075027137100775446) (lf 974931) (lf 974931)))) (node (node (node (lf 1335443) (lf 1153061709118554334) (lf 1153049058693939232) (lf 1335443)) (node (lf 10805829785) (lf 1026919680147488820) (lf 10805829785) (lf 10805829785)) (node (lf 1548349) (lf 139650460008506) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 1022425979412856888) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624369291) (lf 3227943) (lf 7231979464182001549372) (lf 13624369291)) (node (lf 12416524453) (lf 1135019265209892940) (lf 12416524453) (lf 12416524453)) (node (lf 14430052551) (lf 9372026965513663807564) (lf 14430052551) (lf 14430052551)) (node (lf 13282160193960348811304) (lf 5903597691702104670220) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12013723795) (lf 3227993) (lf 12013723795) (lf 12013723795)) (node (lf 105015240155307) (lf 94568603975724) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707800064226900869260) (lf 1130522263255973902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 1153018271159943182) (lf 1957999) (lf 1957999))) (node (node (lf 14698111123) (lf 3408255) (lf 14698111123) (lf 14698111123)) (node (lf 93091568025196665124454420) (lf 9371927868729675431980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 1022413883174158368) (lf 52232641372183) (lf 52232641372183)) (node (lf 1126034062429536434) (lf 7010609507207108591638) (lf 1126034062429536434) (lf 1126034062429536434)))) (node (node (node (lf 581639) (lf 3383707) (lf 1153025969217847332) (lf 581639)) (node (lf 88253503491431971867082756) (lf 13691297868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091053) (lf 13690994764) (lf 16980091053) (lf 16980091053)) (node (lf 811075) (lf 1044959920737026108) (lf 811075) (lf 811075))) (node (node (lf 1171471) (lf 3522869) (lf 1153040264614051902) (lf 1171471)) (node (lf 11745452195) (lf 117656804655190) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 1135026961187078234) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 6493947545257412608012) (lf 909421) (lf 909421))) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (node (lf 8781505959233624260750) (lf 15436333158) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074081079438) (lf 1022431474555158548) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958063) (lf 1153006176934510612) (lf 1958063) (lf 1958063))) (node (node (lf 1269909) (lf 119857371734106) (lf 1269909) (lf 1269909)) (node (lf 9002857885867424645268) (lf 9298122879135705120814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917878962176150) (lf 1044959918857977888) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7986798679) (lf 6493974574551758274586) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 598057) (lf 3260687) (lf 1153024869840420902) (lf 598057)) (node (lf 8412526040113556504708) (lf 1089632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 125358687682646) (lf 1597507) (lf 1597507)) (node (lf 134705812644005) (lf 1130522266879852612) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 2214731791) (lf 3359043) (lf 1153040265822011472) (lf 2214731791)) (node (lf 90673421238057828838834188) (lf 1144034161046044762) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167996939) (lf 1130491476795719692) (lf 5167996939) (lf 5167996939)) (node (lf 1941675) (lf 7969786150348663422988) (lf 1941675) (lf 1941675))) (node (node (lf 2214797335) (lf 3309929) (lf 2214797335) (lf 2214797335)) (node (lf 132503030849681) (lf 1144034162723766362) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027432081) (lf 1130506870629826582) (lf 14027432081) (lf 14027432081)) (node (lf 132507057660081) (lf 7674728321559367811092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521357615247) (lf 94564442800135) (lf 88521357615247) (lf 88521357615247)) (node (lf 1515577) (lf 8043699249423435006004) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 1044959919126413348) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056315) (lf 1153043560733065242) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826975227967) (lf 1153025968949411872) (lf 77978150488493595035746308)) (node (lf 8191075032088930599054) (lf 12080701492) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105016045559987) (lf 9371981916323250487348) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826911) (lf 1022424879364341808) (lf 1826911) (lf 1826911))) (node (node (lf 2885787659) (lf 3244321) (lf 8560181059691454447664) (lf 2885787659)) (node (lf 7046766631) (lf 17046683655) (lf 7046766631) (lf 7046766631)) (node (lf 125907840344261) (lf 131956831289446) (lf 125907840344261) (lf 125907840344261)) (node (lf 1044962122311188646) (lf 1022439175700070488) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1204243) (lf 3342673) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486540) (lf 1135033558861054054) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 1022405085873045518) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389500973) (lf 6493974567954688507918) (lf 8389500973) (lf 8389500973))) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 12550824099) (lf 126455380754476) (lf 12550824099) (lf 12550824099)) (node (lf 12544182333624451366932) (lf 1022431474957811738) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 679987) (lf 8191093041535610290198) (lf 679987) (lf 679987)))) (node (node (node (lf 106501) (lf 17249067261) (lf 7969786163542802956324) (lf 106501)) (node (lf 2617548835) (lf 1144013270325116980) (lf 2617548835) (lf 2617548835)) (node (lf 68723570810925) (lf 8855401027962940342330) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144036915530088606) (lf 1130525564609478712) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 9887652990688889487364) (lf 3440941) (lf 1153029269363392572) (lf 9887652990688889487364)) (node (lf 15637881001) (lf 119855693643860) (lf 15637881001) (lf 15637881001)) (node (lf 127008023044291) (lf 1035953265466703956) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145191) (lf 7674485122781442850828) (lf 16175145191) (lf 16175145191))) (node (node (lf 7748434236364146507923) (lf 3359067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403519221927) (lf 12080889908) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730823) (lf 140754333843470) (lf 16040730823) (lf 16040730823)) (node (lf 8523735143) (lf 1153029266276384782) (lf 8523735143) (lf 8523735143))) (node (node (lf 102815008776339) (lf 3539327) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996995749) (lf 112161863598126) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151126) (lf 1130506871300915232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566517) (lf 1153024868766679062) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1630343) (lf 3260681) (lf 8560226089090658467876) (lf 1630343)) (node (lf 88255274414894044227608580) (lf 1089620) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 174830805049390) (lf 138552156323916) (lf 174830805049390) (lf 174830805049390)) (node (lf 1859779) (lf 1022424880303865918) (lf 1859779) (lf 1859779))) (node (node (lf 1215997189164187654) (lf 3309881) (lf 7969930296323065118788) (lf 1215997189164187654)) (node (lf 12550758539) (lf 1080981567239487574) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 9298194966416557129828) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 6789122472035066576908) (lf 909411) (lf 909411))) (node (node (lf 1252047976952643590) (lf 3424613) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 62125695688721) (lf 981896879556739148) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712209) (lf 1130525562193559572) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 8560009907512451268628) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805747853) (lf 126454441484390) (lf 10805747853) (lf 10805747853)) (node (lf 12819308711) (lf 102266661453876) (lf 12819308711) (lf 12819308711)) (node (lf 1777753) (lf 1022408385884373028) (lf 1777753) (lf 1777753)) (node (lf 16443580633) (lf 6936723453919357091866) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1384583) (lf 3227925) (lf 1153040263003439142) (lf 1384583)) (node (lf 56628003266595) (lf 15301910628) (lf 56628003266595) (lf 56628003266595)) (node (lf 13356277955) (lf 139652339056726) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 140752723673156) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 3288473613) (lf 3260741) (lf 1153049062452035672) (lf 3288473613)) (node (lf 103915460059301) (lf 125353386082400) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980291) (lf 1022418279878557708) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 7010609501709550452748) (lf 1958059) (lf 1958059))) (node (node (lf 3825410069) (lf 3457387) (lf 3825410069) (lf 3825410069)) (node (lf 1080961229026328744) (lf 139648580960352) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1080978823225868432) (lf 1130517865746268182) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419117745) (lf 8560226080294565445652) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 105014166282391) (lf 1135001673023848492) (lf 105014166282391) (lf 105014166282391)) (node (lf 171527639466008) (lf 1026919677798547508) (lf 171527639466008) (lf 171527639466008)) (node (lf 50033349713947) (lf 1022418281623388198) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007675) (lf 7231862355198526914592) (lf 1007675) (lf 1007675)))))) (node (node (node (node (node (lf 548869) (lf 2072701) (lf 7305703374689027883040) (lf 548869)) (node (lf 87421577519247) (lf 11678048302) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515689) (lf 8412679166894570913844) (lf 1515689) (lf 1515689)) (node (lf 14967070931) (lf 1022431475763118118) (lf 14967070931) (lf 14967070931))) (node (node (lf 1646725) (lf 3211543) (lf 7010609521500759752752) (lf 1646725)) (node (lf 11745435815) (lf 15436144742) (lf 11745435815) (lf 11745435815)) (node (lf 8338874188302428700867) (lf 138553095848026) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1044959921408114758) (lf 1892455) (lf 1892455))) (node (node (lf 9731956877) (lf 3260743) (lf 9731956877) (lf 9731956877)) (node (lf 130304007577765) (lf 131950455947360) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663115) (lf 1022425976460066828) (lf 1663115) (lf 1663115)) (node (lf 1663147) (lf 1153030365653811212) (lf 1663147) (lf 1663147))) (node (node (lf 10268893333) (lf 3457393) (lf 10268893333) (lf 10268893333)) (node (lf 1466419) (lf 1144052854421438588) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1044959918186889238) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464106941382832) (lf 8191048005539336503318) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1138823) (lf 14093884496544902398014) (lf 7674737335355692335136) (lf 1138823)) (node (lf 1318945) (lf 98965106884660) (lf 1318945) (lf 1318945)) (node (lf 105015911276699) (lf 117660227125306) (lf 105015911276699) (lf 105015911276699)) (node (lf 1576329145255452758) (lf 140749300326448) (lf 1576329145255452758) (lf 1576329145255452758))) (node (node (lf 10403029131) (lf 3178789) (lf 1153043562209460272) (lf 10403029131)) (node (lf 7046832169) (lf 112159112298572) (lf 7046832169) (lf 7046832169)) (node (lf 1026932878649892996) (lf 139654889193596) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273498665) (lf 140754334449752) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812127763) (lf 3539285) (lf 1812127763) (lf 1812127763)) (node (lf 34637904994343) (lf 1144052852743716988) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 1022418280012775438) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177901) (lf 1153011674090078222) (lf 16175177901) (lf 16175177901))) (node (node (lf 1270064576834265106) (lf 3416479) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 33538930286613) (lf 963864884029325356) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775721031) (lf 1130525562596212762) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007219) (lf 1153012774138593302) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1220741) (lf 3162371) (lf 7674674287159932289060) (lf 1220741)) (node (lf 11476983971) (lf 918836587491065914) (lf 11476983971) (lf 11476983971)) (node (lf 12685107381) (lf 1080966172667281466) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401457315920) (lf 1130512370738184252) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9731940491) (lf 3244337) (lf 8191327249606954909756) (lf 9731940491)) (node (lf 3154468899) (lf 126452897726548) (lf 3154468899) (lf 3154468899)) (node (lf 5436416071) (lf 1026938369496318038) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388489) (lf 7231790286609372577804) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10182981044251920580612) (lf 3539291) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015105904783) (lf 1144016570537721914) (lf 105015105904783) (lf 105015105904783)) (node (lf 13624729743) (lf 1022413882368851988) (lf 13624729743) (lf 13624729743)) (node (lf 1974511) (lf 1153049057485979662) (lf 1974511) (lf 1974511))) (node (node (lf 8043618172539877081226) (lf 1294469) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 134702591025301) (lf 125356003328046) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 1022425977802244128) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007269) (lf 8191246163922941165590) (lf 2007269) (lf 2007269)))) (node (node (node (lf 598023) (lf 3244301) (lf 7969786164642314584102) (lf 598023)) (node (lf 99517413531813) (lf 14362001415) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866543) (lf 15301640276) (lf 140200551866543) (lf 140200551866543)) (node (lf 64328208785445) (lf 1130525565012131902) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 96217938911371) (lf 3506491) (lf 1153043563551637572) (lf 96217938911371)) (node (lf 33538124898317) (lf 1144031961552699399) (lf 33538124898317) (lf 33538124898317)) (node (lf 14564335817) (lf 17181925475) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 7969732107153134878732) (lf 811051) (lf 811051))) (node (node (lf 10671546515) (lf 3408231) (lf 10671546515) (lf 10671546515)) (node (lf 91882494582086001678942224) (lf 1026938373388664918) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192721) (lf 1022405086409916438) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363505) (lf 7674638249566820237332) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1548449) (lf 810742499852582956) (lf 1548449) (lf 1548449)) (node (lf 12013854871) (lf 119858847760436) (lf 12013854871) (lf 12013854871)) (node (lf 53332287332377) (lf 1022424878559035428) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248755897) (lf 7674692296060883664922) (lf 17248755897) (lf 17248755897))))) (node (node (node (node (lf 548871) (lf 1711436586065690684) (lf 7231952427191074488352) (lf 548871)) (node (lf 122606218076303) (lf 1135002772669693998) (lf 122606218076303) (lf 122606218076303)) (node (lf 1531963) (lf 9371927873127721943092) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 1022439172344627238) (lf 14698569883) (lf 14698569883))) (node (node (lf 1384601) (lf 3326231) (lf 1153024870511509552) (lf 1384601)) (node (lf 15503515811) (lf 16107233392) (lf 15503515811) (lf 15503515811)) (node (lf 55531042086981) (lf 16107044960) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 1130522267685158992) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10805715085) (lf 3457357) (lf 10805715085) (lf 10805715085)) (node (lf 103915460010125) (lf 139646903238752) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 1022439170599796748) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 1153049057351761932) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805780629) (lf 3391859) (lf 10805780629) (lf 10805780629)) (node (lf 1482931) (lf 102266124582956) (lf 1482931) (lf 1482931)) (node (lf 14698569923) (lf 1130491477735243802) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 6789122477532624715798) (lf 958547) (lf 958547)))) (node (node (node (lf 1204363) (lf 141304358887615) (lf 1153035864554209312) (lf 1204363)) (node (lf 158336117121040) (lf 98962489376775) (lf 158336117121040) (lf 158336117121040)) (node (lf 9224227824150619963546) (lf 126456320278586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114587355) (lf 1022420481854636088) (lf 17114587355) (lf 17114587355))) (node (node (lf 11476787339) (lf 3309861) (lf 8560226100085774745656) (lf 11476787339)) (node (lf 12416524455) (lf 1026932871938015239) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821732469624815622) (lf 1026932871938179148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 140754334498910) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12013707411) (lf 3490135) (lf 12013707411) (lf 12013707411)) (node (lf 91277957943850287122169894) (lf 918828892587393068) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906480325) (lf 1022431474152505358) (lf 15906480325) (lf 15906480325)) (node (lf 16980484301) (lf 1153012773601722382) (lf 16980484301) (lf 16980484301))) (node (node (lf 12550660251) (lf 3539325) (lf 12550660251) (lf 12550660251)) (node (lf 64325524299797) (lf 8412679162496524402732) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106488855) (lf 1022407286104293408) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 1153018271696814102) (lf 1859795) (lf 1859795)))) (node (node (node (lf 122887) (lf 3326211) (lf 7969840206738331500580) (lf 122887)) (node (lf 29140078370853) (lf 1135009369605242938) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 13690896460) (lf 12685058221) (lf 12685058221)) (node (lf 1859683) (lf 1130522266342981692) (lf 1859683) (lf 1859683))) (node (node (lf 13758505101) (lf 3375413) (lf 1153043563014766652) (lf 13758505101)) (node (lf 11611234467) (lf 139646903238740) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 9298239994716249522262) (lf 5973286981) (lf 5973286981)) (node (lf 16175145161) (lf 8191029985643268849676) (lf 16175145161) (lf 16175145161))) (node (node (lf 12147925139) (lf 3408225) (lf 12147925139) (lf 12147925139)) (node (lf 8781442908838841073806) (lf 14631026778) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040845455) (lf 1022424877485293588) (lf 16040845455) (lf 16040845455)) (node (lf 16040911023) (lf 7674521155976508391444) (lf 16040911023) (lf 16040911023))) (node (node (lf 1319067) (lf 10604290132) (lf 1319067) (lf 1319067)) (node (lf 9002857885867424759956) (lf 139649654702126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 1130522264463933472) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 8560289131788860375062) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 335889) (lf 3162383) (lf 1153022670817132582) (lf 335889)) (node (lf 6641602578041397330052) (lf 14630469639) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 17046683732) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076771388835266596) (lf 1022431477776384068) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 6420178585566483398790) (lf 3309887) (lf 1153040265150922822) (lf 6420178585566483398790)) (node (lf 33538124849165) (lf 1035947770123173978) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 1022399588180606988) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 7231916387398939181068) (lf 1941731) (lf 1941731))) (node (node (lf 7895918115861830975622) (lf 3211625) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318524526737) (lf 1026940572411920474) (lf 97318524526737) (lf 97318524526737)) (node (lf 101553901350691461164236816) (lf 1022413882503069718) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057856689) (lf 7674692292762348781588) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1548429) (lf 918828890909671468) (lf 1548429) (lf 1548429)) (node (lf 101167016493206) (lf 131953475846196) (lf 101167016493206) (lf 101167016493206)) (node (lf 12691792317210304249880) (lf 1130517866685792292) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140753864687800) (lf 1153030366593335322) (lf 140753864687800) (lf 140753864687800))))) (node (node (node (node (lf 286739) (lf 16980484285) (lf 7969840204539308245024) (lf 286739)) (node (lf 122608365592727) (lf 12080021509) (lf 122608365592727) (lf 122608365592727)) (node (lf 94905178124558541550600218) (lf 1135006070466150452) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2072795) (lf 140754334040102) (lf 2072795) (lf 2072795))) (node (node (lf 1138699) (lf 3277083) (lf 7969876242132420296752) (lf 1138699)) (node (lf 2751782949) (lf 16912539772) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115943860034904068) (lf 131956697071716) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108608413863) (lf 1130531063778312272) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14027071633) (lf 3244369) (lf 14027071633) (lf 14027071633)) (node (lf 6936768500368374268044) (lf 1080989262411497479) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124497688531386380) (lf 140754333827084) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693645) (lf 1153003977508569102) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563942553) (lf 3539315) (lf 14563942553) (lf 14563942553)) (node (lf 1532083) (lf 119858310889516) (lf 1532083) (lf 1532083)) (node (lf 48933972254741) (lf 1022420479841370138) (lf 48933972254741) (lf 48933972254741)) (node (lf 974899) (lf 8560009908611962896406) (lf 974899) (lf 974899)))) (node (node (node (lf 1597587) (lf 1153061709118554302) (lf 8560036937906308562980) (lf 1597587)) (node (lf 10805829777) (lf 1035926877187244039) (lf 10805829777) (lf 10805829777)) (node (lf 33539064504365) (lf 8043744288718243676218) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967038111) (lf 1022431476971077688) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3260711) (lf 8560145037491505184828) (lf 7453250302387237781643)) (node (lf 15637749925) (lf 1135019265344110668) (lf 15637749925) (lf 15637749925)) (node (lf 15503794375) (lf 9372081008709192351820) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960214593576) (lf 6051171644292049518604) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 14161207443) (lf 3277145) (lf 14161207443) (lf 14161207443)) (node (lf 97318524510351) (lf 11678236718) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966989003) (lf 1022439170734014478) (lf 14966989003) (lf 14966989003)) (node (lf 7584211047) (lf 1153022669206519822) (lf 7584211047) (lf 7584211047))) (node (node (lf 12550627467) (lf 3441023) (lf 12550627467) (lf 12550627467)) (node (lf 93091568025198314593222676) (lf 1144008871808598060) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65427317907479) (lf 1022418281220735008) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007157) (lf 7674692293861860409366) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1171591) (lf 3178761) (lf 7674728330355460833316) (lf 1171591)) (node (lf 88255274378863047984037892) (lf 13690830855) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135011022429913260) (lf 125358016593996) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 811043) (lf 1130531062436134972) (lf 811043) (lf 811043))) (node (node (lf 1215980696489771014) (lf 3211577) (lf 1153043563148984382) (lf 1215980696489771014)) (node (lf 12550791339) (lf 1026938371710943318) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 8486529214475047567450) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 1153006176397639692) (lf 893027) (lf 893027))) (node (node (lf 1252013892092182534) (lf 3514795) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1450033) (lf 16107421808) (lf 1450033) (lf 1450033)) (node (lf 1071978771065159822) (lf 1130517865612050452) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1974385) (lf 6493974571253223391252) (lf 1974385) (lf 1974385))) (node (node (lf 12684845197) (lf 10604306528) (lf 12684845197) (lf 12684845197)) (node (lf 12819308723) (lf 9298140893534214635566) (lf 12819308723) (lf 12819308723)) (node (lf 972895731106496662) (lf 1130531060557086752) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1684415537855905878) (lf 7674566195271317061658) (lf 1684415537855905878) (lf 1684415537855905878)))) (node (node (node (lf 79791760605869320014184452) (lf 3326223) (lf 1153029267886997542) (lf 79791760605869320014184452)) (node (lf 8412526040113757855876) (lf 786439) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4765294659) (lf 126458199326806) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 1022439174357893188) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288473615) (lf 3490115) (lf 1153043564356943952) (lf 3288473615)) (node (lf 97318390292645) (lf 125351037239301) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107521091) (lf 1022407284762116108) (lf 6107521091) (lf 6107521091)) (node (lf 1958115) (lf 8191147079233580695564) (lf 1958115) (lf 1958115))) (node (node (lf 3825410071) (lf 3342697) (lf 3825410071) (lf 3825410071)) (node (lf 132503030833321) (lf 125354929586272) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948553) (lf 1022424877619511318) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314385) (lf 8560172037099036901396) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 105014166282395) (lf 1026915279751708679) (lf 105014166282395) (lf 105014166282395)) (node (lf 1405154423310975000) (lf 918833286473154612) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1794139) (lf 140752723410980) (lf 1794139) (lf 1794139)) (node (lf 1024123) (lf 1153049058291286042) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1138821) (lf 69826975096895) (lf 7305793446681575456800) (lf 1138821)) (node (lf 8191210140627843104918) (lf 918833288956182580) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559979) (lf 9372026952319524274228) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 1022425978875985968) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1812062219) (lf 3277089) (lf 1153030368069730352) (lf 1812062219)) (node (lf 3288670245) (lf 17046757502) (lf 3288670245) (lf 3288670245)) (node (lf 918844288368394372) (lf 138553901154406) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071983720075411622) (lf 1130525566756962392) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1543675923) (lf 3375445) (lf 1543675923) (lf 1543675923)) (node (lf 8707709974640019669132) (lf 1135033558995271782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432139) (lf 1130491476929937422) (lf 14027432139) (lf 14027432139)) (node (lf 7315497005) (lf 7231844330904412749838) (lf 7315497005) (lf 7315497005))) (node (node (lf 50031738707987) (lf 3187075) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 131952938975276) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623764) (lf 1130517866014703642) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 111830139851395718072385586) (lf 6494001593950499291158) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 172037) (lf 141304359002353) (lf 8191147092427720228900) (lf 172037)) (node (lf 87650737709102135901454371) (lf 1144013269854748679) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1423171021246464044) (lf 9371909862027747311674) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332690018385) (lf 1044959920468590648) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9887797105876965343236) (lf 3457325) (lf 1153030368875036732) (lf 9887797105876965343236)) (node (lf 8560118009301034123428) (lf 6443139079) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503909063) (lf 1144039658134208596) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404841) (lf 1152999579327774732) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1220629) (lf 3391835) (lf 1220629) (lf 1220629)) (node (lf 105015240155279) (lf 98966650486836) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027382927) (lf 1022405086275698708) (lf 14027382927) (lf 14027382927)) (node (lf 7449927727) (lf 1153030365788028942) (lf 7449927727) (lf 7449927727))) (node (node (lf 120407194820755) (lf 1105925) (lf 120407194820755) (lf 120407194820755)) (node (lf 99517816152213) (lf 11677630510) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110882003) (lf 1022421579755667488) (lf 122610110882003) (lf 122610110882003)) (node (lf 7852564565) (lf 8191210135125922136086) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 57349) (lf 3293449) (lf 1153035864822644772) (lf 57349)) (node (lf 99517145063587) (lf 688135) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325103) (lf 139651667968076) (lf 12819325103) (lf 12819325103)) (node (lf 1859747) (lf 1022431477373730878) (lf 1859747) (lf 1859747))) (node (node (lf 9731956875) (lf 3359035) (lf 8560226106682844512324) (lf 9731956875)) (node (lf 6862972516324592599178) (lf 1080981565829988359) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012103) (lf 9372081021903331885156) (lf 15638012103) (lf 15638012103)) (node (lf 1007727) (lf 7231844329804901122060) (lf 1007727) (lf 1007727))) (node (node (lf 118207768879251) (lf 3457381) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 131951999451220) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418185) (lf 1044959918052671508) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992432) (lf 1153009475469443092) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12684894357) (lf 131951999639664) (lf 12684894357) (lf 12684894357)) (node (lf 12819308695) (lf 7527109350565335220276) (lf 12819308695) (lf 12819308695)) (node (lf 53332287348821) (lf 1022413883442593828) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580601) (lf 6936768489915630878746) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1646727) (lf 3277077) (lf 1153043561538371622) (lf 1646727)) (node (lf 10846892702916925472774) (lf 15301640199) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13624713411) (lf 14630518874) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 140754334285892) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5435957261) (lf 3342661) (lf 1153049062854688862) (lf 5435957261)) (node (lf 95119232770189) (lf 126450683084807) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698520779) (lf 1022420478901846028) (lf 14698520779) (lf 14698520779)) (node (lf 1859787) (lf 7674692288364302270476) (lf 1859787) (lf 1859787))) (node (node (lf 5972893717) (lf 3285391) (lf 5972893717) (lf 5972893717)) (node (lf 8855234388183685070992) (lf 1035953269224816740) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728595) (lf 1022435872735952918) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 1153035863748902932) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 122606352326807) (lf 1144008871808172039) (lf 122606352326807) (lf 122606352326807)) (node (lf 1405154423310975000) (lf 1135006070466052148) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12765696389844703002698) (lf 1022420480646676518) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2072827) (lf 8560027928508030550048) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 90119) (lf 1711436586065756268) (lf 7674638256163890004000) (lf 90119)) (node (lf 105014032031895) (lf 963865986829303854) (lf 105014032031895) (lf 105014032031895)) (node (lf 1515673) (lf 9371909858729212428340) (lf 1515673) (lf 1515673)) (node (lf 14967070923) (lf 1130517866820010022) (lf 14967070923) (lf 14967070923))) (node (node (lf 1253521) (lf 3227927) (lf 7674692308155511570480) (lf 1253521)) (node (lf 15503532199) (lf 16107044869) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 139652607492186) (lf 1613893) (lf 1613893)) (node (lf 65427989127239) (lf 140752723689542) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10805715087) (lf 3293511) (lf 10805715087) (lf 10805715087)) (node (lf 103915728511117) (lf 138547391594592) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 1022431474018287628) (lf 14698504387) (lf 14698504387)) (node (lf 9224444023323630321834) (lf 1153035863212032012) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805780631) (lf 3482023) (lf 10805780631) (lf 10805780631)) (node (lf 3959857203) (lf 95669054717996) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 140752723296278) (lf 14698602707) (lf 14698602707)) (node (lf 9445818463007429755056) (lf 8559982887014198624278) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1204359) (lf 14093884496544365527102) (lf 8560181050895361425440) (lf 1204359)) (node (lf 158331889188880) (lf 963869285229969460) (lf 158331889188880) (lf 158331889188880)) (node (lf 105015911211163) (lf 119859250413626) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070935) (lf 140752723509296) (lf 14967070935) (lf 14967070935))) (node (node (lf 11476770955) (lf 3195173) (lf 1153049059767681072) (lf 11476770955)) (node (lf 7046897705) (lf 112156629106695) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 981896875395989580) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 1044959923018727518) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3422773267) (lf 3359063) (lf 3422773267) (lf 3422773267)) (node (lf 26941189316623) (lf 1144052852273938439) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 1022420479036063758) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484325) (lf 6936723447322287325198) (lf 16980484325) (lf 16980484325))) (node (node (lf 1270064576834265098) (lf 3441021) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 31339638464533) (lf 1080958476085788716) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317923927) (lf 1044959918455324698) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056419) (lf 6936768487716607623190) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1351813) (lf 3195139) (lf 8560118002699601379364) (lf 1351813)) (node (lf 12013887651) (lf 918836583665713159) (lf 12013887651) (lf 12013887651)) (node (lf 12685107373) (lf 8486529196882861523002) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457315872) (lf 1022431477239513148) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 11610988683) (lf 3260721) (lf 8560262131081817030716) (lf 11610988683)) (node (lf 3959808043) (lf 131950455947348) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 8486529212276024311894) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388457) (lf 1153002877862707212) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 83418980840614172431630340) (lf 3162463) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015105872015) (lf 13691502668) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966939791) (lf 1022418280415428628) (lf 14966939791) (lf 14966939791)) (node (lf 16175194287) (lf 5903633724897170210836) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805797013) (lf 1294343) (lf 10805797013) (lf 10805797013)) (node (lf 103915996881045) (lf 126455514972206) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 1022431475360464928) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007221) (lf 1153030366324899862) (lf 2007221) (lf 2007221)))) (node (node (node (lf 139269) (lf 3260685) (lf 8560081975002093977638) (lf 139269)) (node (lf 125905692598437) (lf 14362402902) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551866527) (lf 15435874388) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280644) (lf 1044959920871243838) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10671480971) (lf 3522875) (lf 1153049061109858372) (lf 10671480971)) (node (lf 33538393350181) (lf 119855693693018) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 1022395190134030348) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 8191093036038052151308) (lf 614443) (lf 614443))) (node (node (lf 118208171532435) (lf 3424615) (lf 118208171532435) (lf 118208171532435)) (node (lf 11216124826914795094032) (lf 1080981568917209174) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396644407632368042000) (lf 1130491477466808342) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507191877809) (lf 1153018271562596372) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12684796045) (lf 810742494416699399) (lf 12684796045) (lf 12684796045)) (node (lf 12819161239) (lf 12080382004) (lf 12819161239) (lf 12819161239)) (node (lf 103971162662587912732344344) (lf 1130511269615927332) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 15638143161) (lf 7969840201240773361690) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 155659) (lf 14020088513050675347516) (lf 8560118000500578123808) (lf 155659)) (node (lf 122608365592731) (lf 1144009971790233646) (lf 122608365592731) (lf 122608365592731)) (node (lf 34638710399003) (lf 1026919677798645812) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956382669815962) (lf 1130525563401519142) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1646745) (lf 3162395) (lf 1153025970023153712) (lf 1646745)) (node (lf 15503581351) (lf 16912449541) (lf 15503581351) (lf 15503581351)) (node (lf 97926090784102505085681668) (lf 16912449632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108202919607636519910162470) (lf 1022439175163199568) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 11879456909) (lf 3490125) (lf 11879456909) (lf 11879456909)) (node (lf 130304812884133) (lf 139646433230855) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 1130525561656688652) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 1153002877996924942) (lf 7584194637) (lf 7584194637))) (node (node (lf 12416393365) (lf 3424627) (lf 12416393365) (lf 12416393365)) (node (lf 12550840499) (lf 112161729380396) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 1022407285701640218) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 7231844335302459260950) (lf 958515) (lf 958515)))) (node (node (node (lf 1335435) (lf 141304358756543) (lf 1153040262600785952) (lf 1335435)) (node (lf 1297089471455625232) (lf 98965106982964) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224218816401005428890) (lf 131953878499386) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967070879) (lf 1130506872911527992) (lf 14967070879) (lf 14967070879))) (node (node (lf 13624270987) (lf 3162407) (lf 1153035866164822072) (lf 13624270987)) (node (lf 15637749927) (lf 1035940073407561804) (lf 15637749927) (lf 15637749927)) (node (lf 12027736550504451858438) (lf 1035940071327137868) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108807456308923179341512744) (lf 140753059471464) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161191059) (lf 3178841) (lf 14161191059) (lf 14161191059)) (node (lf 91277957943850287122169870) (lf 94568603877420) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758931085) (lf 1130517865209397262) (lf 13758931085) (lf 13758931085)) (node (lf 16980484269) (lf 6936768483318561112078) (lf 16980484269) (lf 16980484269))) (node (node (lf 14698143899) (lf 3359103) (lf 14698143899) (lf 14698143899)) (node (lf 93091568025198314593337380) (lf 9371909854331165917228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641470535) (lf 1022408385615937568) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859763) (lf 7674674279463350894614) (lf 1859763) (lf 1859763)))) (node (node (node (lf 188423) (lf 3416479) (lf 8191201135623248773156) (lf 188423)) (node (lf 55528894308389) (lf 1144016568860000314) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971885) (lf 117661435084876) (lf 139100905971885) (lf 139100905971885)) (node (lf 827491) (lf 1022439173821022268) (lf 827491) (lf 827491))) (node (node (lf 13758734477) (lf 3424565) (lf 1153049060572987452) (lf 13758734477)) (node (lf 12550774955) (lf 981902375437156438) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 9372081014206750490710) (lf 7047028805) (lf 7047028805)) (node (lf 16175145129) (lf 8559964867118130970636) (lf 16175145129) (lf 16175145129))) (node (node (lf 12147957909) (lf 3440993) (lf 12147957909) (lf 12147957909)) (node (lf 8781505959783715651726) (lf 1294432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159878) (lf 1130511268542185492) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2089199) (lf 8191029990041315360788) (lf 2089199) (lf 2089199))) (node (node (lf 10403094669) (lf 10604306516) (lf 10403094669) (lf 10403094669)) (node (lf 9002839869819446395028) (lf 918829987938271278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 1022439171941974048) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 1153043560464629782) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 598033) (lf 3211535) (lf 7010609516003201613862) (lf 598033)) (node (lf 8412490009117514285188) (lf 14630838362) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551768223) (lf 119861129461846) (lf 140200551768223) (lf 140200551768223)) (node (lf 130307766132933) (lf 1130517868833275972) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1187857) (lf 3350935) (lf 1153043563685855302) (lf 1187857)) (node (lf 90673421238059478307651620) (lf 1135026961791287386) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996995) (lf 1022401787203895308) (lf 5167996995) (lf 5167996995)) (node (lf 2056429) (lf 7305703363693911605260) (lf 2056429) (lf 2056429))) (node (node (lf 1253401) (lf 3228009) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 1080983767940464730) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027432137) (lf 1022418280549646358) (lf 14027432137) (lf 14027432137)) (node (lf 141303419347153) (lf 7969840197942238478356) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 846764701211852940) (lf 918828887084204039) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 104465954029718) (lf 138550545711156) (lf 104465954029718) (lf 104465954029718)) (node (lf 14564384969) (lf 1022435873675477028) (lf 14564384969) (lf 14564384969)) (node (lf 134155989614776) (lf 8560226083593100328986) (lf 134155989614776) (lf 134155989614776))))) (node (node (node (node (lf 548883) (lf 9445872513900345131196) (lf 8191201133424225517600) (lf 548883)) (node (lf 122608365592719) (lf 12080685108) (lf 122608365592719) (lf 122608365592719)) (node (lf 94905178115550791936065562) (lf 1144013269855109172) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2072781) (lf 1022418282294476848) (lf 2072781) (lf 2072781))) (node (node (lf 1006739467) (lf 3178785) (lf 8560172052492199690288) (lf 1006739467)) (node (lf 3288670247) (lf 17046683653) (lf 3288670247) (lf 3288670247)) (node (lf 112713432342723) (lf 138553766936676) (lf 112713432342723) (lf 112713432342723)) (node (lf 1071984270166999238) (lf 140752723771472) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 14027202705) (lf 3260753) (lf 14027202705) (lf 14027202705)) (node (lf 8707709976289488486564) (lf 1080990361923141639) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124496039062568972) (lf 1022398488803180558) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693613) (lf 1153006176531857422) (lf 7315693613) (lf 7315693613))) (node (node (lf 14564139161) (lf 3252619) (lf 14564139161) (lf 14564139161)) (node (lf 1466531) (lf 11543511084) (lf 1466531) (lf 1466531)) (node (lf 64327403610133) (lf 1022424877887946778) (lf 64327403610133) (lf 64327403610133)) (node (lf 811091) (lf 1153009475603660822) (lf 811091) (lf 811091)))) (node (node (node (lf 1597603) (lf 1153061709118423230) (lf 6789194542823244169252) (lf 1597603)) (node (lf 88521290481808) (lf 1080962874132037639) (lf 88521290481808) (lf 88521290481808)) (node (lf 68723570860085) (lf 963872581281824826) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 1130517868027969592) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1155085) (lf 3309863) (lf 1153025970828460092) (lf 1155085)) (node (lf 12416589993) (lf 1144026464464650316) (lf 12416589993) (lf 12416589993)) (node (lf 14430036163) (lf 1026938369496236116) (lf 14430036163) (lf 14430036163)) (node (lf 132506789404901) (lf 6493893502061884063756) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12013756563) (lf 3293529) (lf 12013756563) (lf 12013756563)) (node (lf 105015240155303) (lf 1026916383156109358) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027415695) (lf 1044959917650018318) (lf 14027415695) (lf 14027415695)) (node (lf 8523751535) (lf 7010609502809062080526) (lf 8523751535) (lf 8523751535))) (node (node (lf 14698111115) (lf 3473791) (lf 14698111115) (lf 14698111115)) (node (lf 101716973740197) (lf 98967723868206) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 1130504672277626912) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566565) (lf 7969840199041750106134) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1237127) (lf 3211529) (lf 1153029267752779812) (lf 1237127)) (node (lf 88255274414891845003001860) (lf 13691314252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 126457528238156) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 140752723607612) (lf 1876195) (lf 1876195))) (node (node (lf 9961448974183116652550) (lf 3227961) (lf 8560181070686570725444) (lf 9961448974183116652550)) (node (lf 11745452171) (lf 1026938371845161046) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 9298194960918998990938) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 6051252709085342334988) (lf 893003) (lf 893003))) (node (node (lf 10256777027746147745798) (lf 3375461) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 62125695688749) (lf 16912728188) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978771065127054) (lf 1022435872601735188) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856913489) (lf 6789122476433113088020) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269901) (lf 125354929856612) (lf 1269901) (lf 1269901)) (node (lf 12416606375) (lf 9298194936729743179822) (lf 12416606375) (lf 12416606375)) (node (lf 999917878962077846) (lf 140752723378208) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 17248985305) (lf 8560009910810986151962) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1187975) (lf 3178773) (lf 1153030367398641702) (lf 1187975)) (node (lf 1368103) (lf 1106016) (lf 1368103) (lf 1368103)) (node (lf 5570650179) (lf 131955757547606) (lf 5570650179) (lf 5570650179)) (node (lf 130307497435301) (lf 1130525565414785092) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5435957263) (lf 3195205) (lf 1153049061915164752) (lf 5435957263)) (node (lf 103915728511147) (lf 125353251864672) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107521035) (lf 1022408384273760268) (lf 6107521035) (lf 6107521035)) (node (lf 2056431) (lf 1153018271025725452) (lf 2056431) (lf 2056431))) (node (node (lf 5972893719) (lf 3359083) (lf 5972893719) (lf 5972893719)) (node (lf 132503030833297) (lf 131951999451232) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 1022425977131155478) (lf 16174948497) (lf 16174948497)) (node (lf 141303419314353) (lf 1153029266679037972) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 122606352326811) (lf 1035922479140667399) (lf 122606352326811) (lf 122606352326811)) (node (lf 171527639564328) (lf 9371864822732938641460) (lf 171527639564328) (lf 171527639564328)) (node (lf 52232909905995) (lf 140754334023716) (lf 52232909905995) (lf 52232909905995)) (node (lf 1040507) (lf 6125057710773940551712) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204357) (lf 69826438225983) (lf 7674728328156437577760) (lf 1204357)) (node (lf 8191210140627843104910) (lf 918833289090400308) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105016045559963) (lf 9372080995515052818484) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701915) (lf 1022431476434206768) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 2885902347) (lf 3326241) (lf 8560226095687728234544) (lf 2885902347)) (node (lf 3825541157) (lf 112159112200268) (lf 3825541157) (lf 3825541157)) (node (lf 8412634141899923931268) (lf 139653412798566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1044959922616074328) (lf 1908841) (lf 1908841))) (node (node (lf 1812111379) (lf 3424597) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488437388) (lf 1144040758115811430) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980293) (lf 1022407284896333838) (lf 13758980293) (lf 13758980293)) (node (lf 16175177957) (lf 7674566188674247294990) (lf 16175177957) (lf 16175177957))) (node (node (lf 50031738707979) (lf 3219847) (lf 50031738707979) (lf 50031738707979)) (node (lf 1482805) (lf 138550008840236) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 1022435873004388378) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056437) (lf 6936723451720333836310) (lf 2056437) (lf 2056437)))) (node (node (node (lf 303109) (lf 17249067249) (lf 8560081973902582349860) (lf 303109)) (node (lf 11208532131) (lf 12483338298) (lf 11208532131) (lf 11208532131)) (node (lf 11658900734477227950124) (lf 981886979791339578) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 53332690018337) (lf 140752723574840) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000834017446539126980612) (lf 3522861) (lf 7969930291925018607676) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 9060483156) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 1144040757645852756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 5903624713299868942348) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801122323) (lf 3440987) (lf 46732801122323) (lf 46732801122323)) (node (lf 131404458762415) (lf 1035926880945750068) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845521) (lf 1130491477332590612) (lf 16040845521) (lf 16040845521)) (node (lf 8523735087) (lf 1153035863346249742) (lf 8523735087) (lf 8523735087))) (node (node (lf 102815008776331) (lf 131950321729543) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916265447589) (lf 117659421818926) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 1130507970812559392) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 7969876227838769135638) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 139271) (lf 3326217) (lf 6789194543922755797030) (lf 139271)) (node (lf 99517413499043) (lf 1106004) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325087) (lf 14362001492) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 1130517868430622782) (lf 1876069) (lf 1876069))) (node (node (lf 96217938927759) (lf 3391803) (lf 1153035866970128452) (lf 96217938927759)) (node (lf 1417261) (lf 1080981567373705302) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 9372081023002843512934) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 7674566187574735667212) (lf 909387) (lf 909387))) (node (node (lf 10671562903) (lf 3506533) (lf 10671562903) (lf 10671562903)) (node (lf 62125695672337) (lf 139648580960340) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 140752723279892) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 7231862348601457147924) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1319061) (lf 138549069406332) (lf 1319061) (lf 1319061)) (node (lf 12416508055) (lf 112162266251316) (lf 12416508055) (lf 12416508055)) (node (lf 53332287348809) (lf 1022418281489170468) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443449529) (lf 7674638252865355120666) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1187973) (lf 3293461) (lf 7674674293757002055728) (lf 1187973)) (node (lf 88859811084653856798556166) (lf 15301927012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161584323) (lf 125358956118106) (lf 14161584323) (lf 14161584323)) (node (lf 8707908163813707907236) (lf 1022431477910601798) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288604689) (lf 3162439) (lf 3288604689) (lf 3288604689)) (node (lf 103915460059277) (lf 126452897726560) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 1022421578413490188) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 7969840193544191967244) (lf 1859755) (lf 1859755))) (node (node (lf 3825475609) (lf 3375473) (lf 3825475609) (lf 3825475609)) (node (lf 1080961229026328720) (lf 1080990365010231398) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839167571) (lf 1130522263792844822) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014896) (lf 1153043560330412052) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 105014166282383) (lf 11677319173) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416622761) (lf 1144013269855010868) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844703002650) (lf 1130506871703568422) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089211) (lf 1153011675298037792) (lf 2089211) (lf 2089211)))))))
set_option maxRecDepth 524288 in
private def p42650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b343f6922f10021d5404081911ac200f492192458ae21862921ce990202490674c88010e0218640ec850b03da36ac68a85330132128405e847b10c63a244cf84c5122615a291fc4870b312bae5758ae901252bde57b8afb0125339603a8255135f454442b48a7914e1f9c366922f135e339291ec1e51bb1339637b87831d4a31940f58d610b2a39f402485230949216e42d814512fa21f24d7d22f114e1de44b68ce5192e10cc4d75231a462216291dc9332463265c48a49af8fce1aec36682bb0d3e1fcc53f8c93135e26c44d0880b101a1eec918914d15570ddc04949af8ffe32643e7873b100231fc3d48963135e1a2c90684a70c36188c2e88c7292db3a643808049008614cc73e8d150a1e2aaa453d22f0dee1e7c3aa877f0efa1fa415b811709ca065c758923b05be0c1c1808d151bee00ec150923d0d6a25b44cf88a704aa08ec70a8a7b22c948f626484cf1d1239f402d8049012548ee401923988061152454c997115148be3d386f710061e7c361922f0efe19f41808454a46f042c049523583da0c62919c197012548c664b871b173148be3d387c70d861fac1df867c882b0b0c21c8414a45b1d1c1a7522ba2161ee436b8806a4530fc41f48131031205b2913c1ad2223111c8885225873a0e6c8e251d38ffe1d448e9494591ce23c44a252238ffe1d2441a5221822608da495c99b1255473639b86230fa2473290fc197056e487608b8092a43723c44734969930e25a290cc4bd0d2d208e4d788dd0fee208c3ca8412a42f25343235215a26e2682909c75d06aa0d2a908c5850c3a17f2907c9a5129948363e7873b1041482e2b88552a413138c04952078342225c447c99d111d481644e86938d2601d2901c89b11af265c46b48db9292236a900c5850b7547fe0af8092a3fb1c8c3be46018e6e18028fdc737104147e63a38782a3ef25ec37451f58e8620ca8f9c7250a0647828e3c8030f620e6c1ce91c70c1d213e42789a2a3631fe427887192361214e07585548c031fe449e88530c0147a60d691e8a3e3200c2328751107124ee398893aa3df0b3c223893b819e0c6a429c93b1042214c3c489a1100d47064d8893a8c031fe430085ff0dbe4702413c7f7104d47b625e910092a71d148b6493d8fea26bc4d98853109e268449e91ec90a321444a948d980ea23641fe51ed8c0217fc36b878d100d47ae2ee85baa3d3200c1ca845f0855475638d91d51041479e401846710714796070837886ff0ae41bc437b86fe02241bd51e382d60fc28f0c7450e0d477e2828501007147763fb88072342476e3fb87cf0e76208a348c6510d21476632c874b097a1a728ebc4f92369204638c87b9102147568d0880ca3a7119441a51d188d620d28e7c6590cba0a428e6d10d104125de42989770dd1472e40786e9134226c44bb494390a2250a8e4c9a51279471e2838038a38b13fc27d8038a2672084899893ca3871124397831692cf259c4da51c18f2620828dfc65b0cba00e28dec5870c56183a486c987121946ee3ae91b9934626944c051b7a20a25fa8dac73122d946ce27887f7236326cc427893d135e214c4d088070f1a17f28d7c737235b1fdc41151ab8e521c1a8d4c6570f921c9c33e51a781d60b54231834ea34b195c395916ca34705ac1f551a1a31e26ba8cfc7b10bb1259e4cd8966a33b0b041ab832ca337111c214497992f21ba28ccc6e91282261c4bd5197819e0c72410c7f71041465649d89b11215464e0d68430a32324ec8c7c9b1134123064c388c0a31b1fdc1638459066220a44608987136d462e0948150a3130fec03a88d991b21a4e4be885a86770164349833b0521461e02382a9047e09c21e9c04102fa16540a443c987921e941e9518582f2047c0a1822b230721e40d3c99f113106960d3800f0349460607c8226825b04bc09687b280d301b40348099017545fe0038009034145f61c78428a2f70e341f551798b7a1eca8bbd17720020a9c804517785460a948075175808a063c0495173847e09ba8b8c2ab05520c5a8b7d16f2042132c815501da03a409c2619020a03b1324267901ca2df134c267901ea2db200c1678706a2d71d2c8b4c4f90e0d459e00980010b2a123a7fbc29b05423fda8b2c059055a024a8b1c2a307e94586165873109fa1c1a8afc5c90f6545763ba857aa2b7016c26e8092a2b340cc3ac902ca2af0c1c1c151558cb2454e3ff87b2a2a3267c453514f80220004129871704ad453620586c317d1452e0c98236a293004c003800100ea12a442a88ff933a23fa8a3c853228b26844075143859e0c740eb842ea2831ff439387c9102d44fe2738092a27b021c2f9513b8afe17742db51398ea61562887c801221d44de4d888dca26b44843225133909e26ca898c16b0445440e881860ea25f12dc01c51158c9e1efc38b9114a25b05ac2e9512b871e0f42894c5dd0c89449e32b867aa24b221c4cb8870a24713843f45121a20a252a88fc8010b0e189c281860ea23b1eec38d843b1011446e3fb8825104e1e243698808a23326cc46fc9a511bd445e1c38412a22b094433651138fee24ec49e8853109e26844d988070da62082888c2cf0859443e28185870c1d443637489b312f326944bc510b8ff244262c085fca20f11ec26b87c5094144164d889aea20716342c78038a20319643a6828f0d3943fe043808d0705) (q (ReplayFast.packedGroup 6 0x208a859d0b50cc642ca83ac395059e466a73ec62310411ba654884570e261eec3fa8a010dd228fc21b82c7070e379e20988dda28e23726a7c59524c9340e2df87b2963741d434490d895671f1c5594b079376476a374c043008e1ba2577c045008e0e3c22283d092bb0ebc4ae898711a12b3622a90509593010c023836f05960c62561c2ef1577256c4cd88ba956f1bec3c14ab3808a011c1c68403079d2abe1288de0953f0a547084a4da4be01d24fdc07524be030a4f6c74705aa11741a946e9859e1ba24f2c07f01060de24bdc7431069229e3a0869890c7465428847f38cae1fca407c39507d11fce3e286c30cf51ba6223831c8bef218c02180470bee229c3818a9f0ef20c642b886bb0c9e20043ff87f3100627b438a880f15de2c945268b1b13f613c4161873b0dd225ec4c3894109e22c1c30f91091591203e38a869f0c9e20043ff87f310061edc40789e4954b261c4ae4aa39c5637dc1748d1493db2adc5578a45156627b455187cf0e7610e44f88aa4953f218c02180490e0214cc73e49f18c3e47524f2ca4913e22a7c5668ac3157610e4161873b09e2472a407c7b70e26011402180470092193c3f987ab0f3e12343338d031a9e379c4ad899b134e203c21982ed07560f444f24e7d808601245298e991cfa143c68a486d809a267443680d4a4d71ffc401833d08e1492622c8e5e8d171cec3455245922e25f444e4859932e216403a489f923608a4477889ea46315ac744d23100e925b659a84591681218e3cf92490bee1b3c37b92450f06229c4b6926b24de1aec34f865f0fe61eac3aa8e991bb2218c3f39277012617c40c581911ac249f474484c5250200f46c4804f1c8205fc74c81010dee1e0c93d82df06de49e411c92851bee0a7c1d389af80ea26bc12952858f564a0e8c383eca5031edc389864f079e0f3412484330cd2202493fc95b1336269a93dc80324f549f66b0803d02021eac401879f097e00dc23d8e7d099649e41b7826f079e49ee22a92691cb149e66c4804f1c8205fc1488e150532462293bce4102fe3a64080810f0212345469d8097009a035493ac86d133a24ce44b918090c73a643cf926f1bb204043f68ea509a20604321856b122a244c4cb899f1266218c2f685eb0b4649d425f847b1cfa010424685951ac245d40f481091a2a34ec04b80bca4eb1c0437b8e890b5a36240c480930212154a939c189012549c619b8290a4df39146ff87eca4db24bc441c99d110537fe0c98dfea4d71bdc380805500b6154a4c6c9a5131a1e72934d269171a10dc5c45269887210ec5ed485b90b601d2933c22919a7334c4435265a4c20514931c93110f3267c43c5261899a17b292fcaf510ad497644d8230a4b704740ab496d8dee25b49228782a4b30d9c1fd925791ae23120d3c1a710c5495665284591795494e02b805907e149462bb8782931f266c4c7879ca49f265c499524d912e49064ce886c9d6308a44998cd3932e226a4b6c5f7114e49243cf896d0fda101c6694e698f9e1cec2aa85530c36129c41489670d15334e367879f0fda100c6698a950125334e32f880306ee09d4618880308aa2e7c5f7843504a2378a4b6c96d0ffe3292620c91315eb267c431496d8bee1de4367924910021c0437b880312da334c6208af115ea186c3108cc30aaa17c4084809292db323c2fb88030c3e1eac3f3896d18622bd62fb92490d9e1f9c3d58af51cd21164758818b07d53ac6049837317952bd692488a70cbe17dc3bc86cf1d5a2bd435d88010ffe1c0437b8337052200dc75885f10126128408785330c313ac631d84bf042e154a57ac6cf0fce20043ff87ab10062bd47348eb10c7648be10a83ec9d6317c404985f306e611c472ac16b07d939160ca8dff8226024a57ac7ab08ae0fa24b6c05700b20fb22fbc8a724921e9c37b879f0efe1df43f58af5056e045c2fb8dff0126459402d869912da2c722fbc5f71bff011c0248eb11bee198c73e45f78f6e1c4c08b879f0fd62bd432785f692db3ac470a86891d1117de37b87a722ca1a6415b809300b6200c5208a850bee0dbc4f58439247237fa2fbc7ff153a1f3c39d880114de200c52087f3140a11641638403143610dc1c3841311c623844738987133623c44bd898f13761ba43ce85f71051229e92487a70dee200c3cf88a712da48bc361877f0efa19ec3f5867d056e045c024809322ca016c34c8a9514822a146ff8439086e27ac1358a1a9bff39546ff86891c8948be92486f7245e490415b924b8d9e1dfa924c6f70f3e1b343be924389ca1fa2920c96d114e492464b88031cb249041bb9242a49325b445387030dee200c3c18c971cb24904088831b248730ac21c8b98a48329ec53f8092a47b0454049522f92da229c3cf87eb0d9e1b3472c923d245e10dc64b523d900630aa917c7ab0f3e2fa41e68c97008a1c0c21c8a7f1732024c1bb914d81960c6a4b6c8a70f56200c3cf8af50d8639644b687ed1c8206441e68d61074a2fa24b6c6c3192e1b0c4b64af58f3e1fa40cb87ea92db453421b8c2a914f48f43cf88a70fd61b3491787552486491474c896d0202492457a9240a4933a640808e4102fe1e7c3f586cd0fda190475688010c3217cc28581ed03d607642d185c51a2a35846d58d890076026408f804f017a055c923c863133e2212922c8012489490e3cf88a70fd6) (ReplayFast.packedGroup 6 0x43b28cbc47b097d46564a185fca31b05fc8c4516789e2442a8abc7bf232939a63fb8e6893f700ec4fd51438fea4a02884c7f72399440e3fa91d4a16b200c8a140af80aa02ba6ffc657253127c63fa89f09bcf494c91449b18fea48aa4d2c801220519ee32b867a933f1c348d9499d8e7e46324cdc651254526663ff8de6932f1ffc8e849958ff644224c9c04f24b51a2e328868a93230164938498b856e37fa4c3c7f7216910563fd8414930b1fe4908497d8e7246724bac731232d25c6266916692df043c8ab468f8ca21a3a333c64f0ccd050e01e814284b300fc12c4255807e095212bc03f04ad094e01f825289230104248448f8082123a249c041092502fe01d80be818300ec06040bb807602ea05ec03b0179030e01d80c282af013c0ab415b809e056a0acc04f02b105560278154828f00f40a340d7809a035a06ac04d01a9036e02680da81b3013406c427f80a209fa140c051050109f6028827c829300f40a444958082125212dc03f04b50a0e0288282828b00f40a244ab80a612aa256c053095912a602984a8895f014c25748258fee2092346c6510d1925664d28958914326c4450485f9362217a42ec9b110b9249e4d88926909725f442548fb92fa23ea45ac97d116922ae4be88aa90cf25f4433495592fa25c2463c97d118d21ce4be8872922f25f448b490592fa2412424c9971091240e4cb896e91f3265c47c48b3932e22ca443c997110d21ee4cb887a91e3265c481423d91e208f2469c8f111a522fe47888be88f3255423c492d92aa24b2491c9551245243e4aa890e92e7261c8fb495b930e2612467c99b119d247e4cd891e91fb266c4ad48ef91de23f24a4c8ef12e924e64778938923723bc48d490991de24223eac9490fa9251e4a4897291db252447648eb929223aa464c949119122de4a488b6915b25244564847933e211a47bc99f11ed22464cf8890908b267442248f5933a251a457c99d115d1f564cc87d48f3b26543ce48f393261e72451c9910f3922864c5879c88f323d423c485f91e611e211ec8a304792176450823c80eb217c03a485790ba01d242ac85700e9213642a80748037213400d484b9096006a424c8490035211e423801aa56b123438a87bd0a2e02dc18e82490cd9239e47388f1137620a2209c7fb082510663fd8418882f1fec20b48078fea201a406c7f5101920a63fb88288bfb1fe42fe45ff8ff217fa301c7f90c0519a632786688cd7193c335466d8c9e19b294bc725252d25ee3ff897a914f1964453528b8ae24a2a93cc72324f147be39891ee8bef1ff42fb511190064442913c803244d47d63ff91f486770aac19d518b808a462a8e1c2cf2385469e3a991a6a37b20048de517d900645f28b9c2a922e50a4602c8290897f016c25f48378ffe20da41ac7ff106920ce3ff883290731ffc41c426f808e09ba218c8030861183e400860e890b196c242469d8cb21a720b6c05702d903b602a80ec81a3010c0684151808a054233ec6570cf91a0632b86808d37196434d46998cb21a6234bc6590d2d09b6023826c84eb011c13a4271808e09c2139c04704e5127e024849e893b012424e44a38092128a250c0490941129602484a48853200c214442b900610aa216c803085910be401842ea23b1fd488e467f8cae19fa341c6570d05205e3fe8816a4f7011c93d47f38e3e1fca564c7251591473e02c91cea20f01248834ee985d60b9c7744845908a006a057c0ed015a02bc38352b380ea050c43c8856a56332845e58357173d4abe25f865b09021eca956c7b302764a92955c6ff05b60b643d992a98b12162c01c52a7a032430c32190c8a54b1bfc9524d4f82fa01046a752a58dfa02d48df522fa45e0fa2951c73b0d194a863d087e8a0a719641479052a53f1f1436187e8a53b1c5c12882ee96e32de430f8b70a4331d1432c86bb24314a6e02d85d6a533197437f82710631336e327865119b54a5e1bb9250a52b1f3c3e88ccaa50b101c9424b1b9636439a949c40702c60fb233dc7c5224619ea943c163250d2f5e39f873b17ad4a46282928f81ce02d2946c18b03121fb2945c745251313e42aa52878be2175a942c405012549f636784050fd549ee03d802904e149e63a285710f0549463a29250a4ef101c0af83eaa4cb1d1436685750ef92c1e47388f1160d23763fa88dca4bf44144ab520f8e261edc163845924bd268e90789a2a4bf1cfc411c7f51045472e0bd9188a3371e8c2e087eca32b193c4ab88cd0cd20ebc34f83f30fd545163db87130fea45128c9c7b70e2620263fa8808959b196482946e9a22e1ba45648a9100921fcc023839f14f627a421d8251159a1ba42fb82d5072a117421481d90861463e46888bd930e22f28a3d0511ee20e9c85546e98dd2445e5598a1690171fd44055109858e445a829c6bb114d258e17b87068dd301243f986e914f50cb683a827706aa0cb2374ca91073e01fc04185f70dd20de483a896308aa011c4f4843b04a241424b1c07f01060de4389864f0f760e546f38a9913d210ec1288a0115061cfc16087cf20a6115c4e291930df61dfc34f866912ae256c4d8899b12c622ec346832505dd414e023905308be271283ac6bb0e821dfa6f3c46112f51ba654887130f761fd42fb86e912f62a645009075147e10dc163838708b2379a85ac5850c4617fa411c809231e))) (q (ReplayFast.packedGroup 6 0x34ce2b884f90e8a17242a9854f042e1c8c9f38d2f82120cf493580ae8b931a142b8872309f21d143aa85c90b46465c29993e1107e1f8c3f98781056e0f6c9f6870727ea4fac68ec4f90aaa085410782031a3a34cc6d08e8d1ce6382c6bf8dcd1d42013407b809d01aa0104265829b02e64cf268ec10f056e142c06783790642347426684d509a2437268ecd2f27e2359c6d88dc31a3a375402781770536010407b933d01b134be6e48e071a5e39bc74a818100a20a6c07980d900824cf29fac80124d618ec2aa53ed89f21a142d191970a660f6c15b850b0cb6197425f93dd09824fb42a48ff727df184c31d4ff7842a080c9f78ff71b8e38147368deb1d2634b40c080510536010433180f327e53fde9f88daf1b82374c7fb8dad1aca346c02880410cc605dc07b93f390ae251c35a53f182020604321889f0ad14fbe6988e8b1ce2382474f8d7d1b96013407b8041053605cc74453ed8d0a168c15b84f9232e14cc2aa93eb819e4f429f4ce910b5235ea9f0c7230ae213e434285c90b46465c299874527d24f843f183330f014fa608793e6a7c31c8c2b884f90d0a17242d191970a661d143f18781056e4f829f3c7e30f014f9695485d2a7c71ec42e953d3827600e2197c2c7065d465e26b9196975b0adc02d84f9279a12dc25980930312174c3d187b10f5a2eb49e984a10a654f8617c8378a7bf08ec1294d6381aa02746b153dd860609ba9edc3ab1bd637bc6d68de50c86353a9eccd5d075637ca9e9d15f0e0e155417c93d0975b016c32b867d22be1c1c3d982410aaa02b495445c980b61a142b8872309f24f343a28841107e1f8c3ec8781175a172494284b318f1172627c87230ae21d140458109021e0dcc2aa8533232e11ec2e44bad880e15c43a287230f020adc02d84f9279a2eb425b84b30126042408783730aaa14cc2e4c6350b9211c49c3865709412eb634285710e8a1c8c3c0805b09f24f349e98bad06ee4f5e94284d727ab033c2994bad88ae2eb29e9d12725da465a9e8c33d02120de25d6cbad18f631cc9e7c7b723b92eb6389871b17594f3602480430a654f2e32d87ad097e18d42aa82110ba544868908648a7931c6c40653c790060e3c3e3842f0dfe1eca9c3c803270d4f168d0880ca75f0e549d753c38afe16729e0c74b051a1a729dfc143277b21e444253bb8e7e20a29dcc61519053b6e1d38edaa76f0e541f5538d85421a4a964c7b925914e2e1ca846127164e329dac71526c54ece433887ca763021c1c053af88ba4eb616a8430a75713c428b53a78d264e9a9d4d26d0bd14e9e49a85e8a74b1f0c3f453a3a55610a29d0c39508ba4d6a9cfc7d110494e7614783f0a73703f42b68c41017d4e6638c880ca72f04c40b653958f261b7c2fe535b85aa4d6c969539388064dfa9c8c2cf088e10a29c7c789100d4e362308834a7171bec21853898e5e205a9c3c3950f654c1e2ed9306a6ef1f1c9bb53858e9612f434b538384a21efc3345381886e26529bfc38d257d4df63dc880a932f1d444cb537b8f861fb29bcc39705214dde20187eca6eb1f341359373871a100c1e5537185960c6a9b7c2cb069d4db61658706a6d71d3c41a536981f2030a9b3c251075d4d962c085fea6c71234336536184d60f428bec44522f94d7e2229348a6bb111c167873122da1ebc217535b83b210c29acd1df0e0d4b3e3e692cea6af4aac217535589f24c663a59318a6a71ca49a8c7cd224d1b8e37185fca69f028c01c534d8e36201a9a5c26b0cf94d261c7842aa68f1a7c34c53458f76202a9a1c6d5100d4d06474887b02854cfe0809205a40a089a99ec85910e147ae2bf91eaa6771c1418d53398db6208299bd25706d14cd625c8038a667021c2bd5331871e0f3296ec44725b90c3e1878706a65f21e442a532d8e561a0a995c7b9250246448b353298ea61c1a993c57f0b314c968908646a6470b3c2145321871e1eca98fc7b90bba202c4d186469d133a242b4531d8e261edc403531b859e45f2984c58126114c6625e854ea62f1ee43e885dd261e191a98ac7b3262711fc24e5113a22617f436b86df100e468441053118f82263a984c7b9258e444c2fe89b326114c3e4a6894b109e4414986c8070da62082985d1050bfa4c2636f8820a60f1a7c3f45305928617fa981d1a110114c06121826ca5ff248c4d552fd82160d3a915d22b13554bee38a85dd0f7a15fc97cc48d0b32144497bc90d12414bd62ca8f7ea5e747242fe52f18f724a028ccd19925714bbe24788ef00e919ee364867aa5db1ca424d9126a5d726344d952e985aa0d4a973c94311e54aee39392baa5cb12348ea52e3815603b2970c7c3242213a43f652df85761b4296ec2cf085d4b6e2ee9217a58e485a96cc445085d4b5e42b88b704f94b5614d8858a5a70b5421452d184a2455a8d9c715236547568ea9166a59f09ac1e552cda392459a965d19110114b2638d8808a58f472442789b0a58b00c407652c3891a17742bf87bd0b314b06423886ea57f1f1c1e652bd9106213295dc7c9224d4ae62788984a56f199c951c5992533248c4af52818e32201a938d191100d496e3968816a4572144322522989e217f2908c7c30fd547de15c86d0a3ab166448f893ea3a3215c4648368a39b1c648ee51b3891a199a20cc2c7083146763a78832a1db24ac2db45518df2154283dd07b0d12) (q (ReplayFast.packedGroup 6 0xad489354e98e521264341508b8e620c72780cf01209e0ba484554e7821e045c29954e58fb21ecaa71c05700aa088aa70c1c3238e5372a6fd4db085d53760e194db0861471e3d891c6a9b71c1416c82db134953662308838a9af123433354d5856609d2a69c03304e15306566907529a20aaca6054d18e821aec3be54cf90e62252a66c7230f01532e3e8858522251e1e98188208f0b1e1c3758784a3cf1d3c31c91e6a38f183c28491c69cfb1f4473e525d90b249728b5c65922d54bd687292f521f15326882920ca98f070c9ea54c585620de2a61c63502d6175a461c0fb06c202ec57a88c2a983045c1bc54bfa35a1b8420954bd872a10a2a5dc5110ab61df2a5cc973114552de989849d08f61742a5acaa51281199e33385112967243c4af5123894a138c89154b1856a09d2a57c4e3094952b6271849e929f253c32254ab8ffe5082a54c7370e1e157c3ad54a78586104aa52c61f2419528e34f83550eb94426278910892b325644c054a1832a527e08a8236a93b44148d6549b872605341e65499863e0c6c12f82d10071525e3508666a92b100c8bd5493a20a2082a48c7bb291f10dc404548da36e2082a45c1910be54d2e395934aa9131ee440341338266062c0b685c107c6520aa43c46d02d91ba636786e9012552162bd810b0ab104ce099813529071f6c3d9415d806600b40ae93e4a9030cac13e547f874e094aa3ec13502661ecaa3dc4f90ea6510aa3cc4a928ef242443a5475a8ce2132a39c6eb0df214caa38c69d0da1148629885210e0d227e080889f0acd51be1cd82d9085d51b60a183f528d7236c43f5469898611d40a29441091d09fe344827ea2d3128424e872922d1519e4418154a8cb0c840765463807603f4426546181f200ec027811d10b5517e039807100da3ac42f3545d87860542a2dc7cd0d055166484888ca8af165423a848e8aaf04f41d38595079e2fea2a8c5510aad3f16029804f1f8951563a4883886cb215c4648364a8a7190c87c5451891e513e477886aa1f7045c2bd507ba0f643eaa26c52b0af54ec604693b0a897055400a827ca89351040a2544787020adc15c87f0a88b0adc1c052898e9e4a22a21c73126d951064778880a87f077c7b3543d8eb243f2a1dc6a1092146ee38691baa873132442c543781220e02a1ac38d07d1467e0b5919f23c550ce3a6828f0d3150c63788705062d50be14f803f009e05d4349542d8b5a055aa15c5c30be550a6297849ca02b041480a54278cea1282a12c2df04dd04de09b87b2a84704740a25421871a1ecaa0fc24304e150760a1800f0175506e2d185f2a8330f643d9541787ca1ecaa0ac8ad10d1504e43280baa823047c0a2540f8a461272a06c8790289502e00780bca81322bc4525407915a21faa02c88302ad500e23d91970d7212829f6c09727d9500657a886ea7ff050c9fed3bd02ad4fee23d849ca7f30e6401c53f7812e035a9fac91910e14fb606a93ed10dd4fc609281a302ae221c44953ed95ea02f29f5c0990176068c4478860a7cf1ebc1f647998f221e649f0d1ad27af446420953d58a0618bc307512fa5524f942e88167225d4f361588270a37746ec40353cb856609ba9cdc20326bb044c8a5533d82e635fc0928871110e055a904c049241148c62688643020248c286ec675094933ae01e803b19d5431640187fd212b49a45f78b9f086a30c280ac0a301a1019e3a285710e46019c9f34ff781c2038c2384ea18b0e174a739c5910f6532e62c2857f1971382e86290bf0c824052704c6d32359381e93f86668f2b1e5420940678e8a15c427c80670aaa1c8c15b93d10212153c02d93cd27ad3476728863d1c91019e03387230ae21d143f187811a3a085c6974d1d8ae21d1439187e30f0220bc03384f9279a1d542a9805b0fb2382470388031a3a4fd423884b306e64a1268ec3db09f2154c31a91971a3a14ca703c05b056e13e438383331c0e0f548af92ae9c130f6c4534e078116135c1bc82f90a65370e09281549b4303d407990069aff027406a4d33820203dc78d4bad89a2132c84a4919910e05522e4c2970505019e3f186590cba17242b8872309f24f343a287550f020adc033891900aa4f4410b80e70422153c9f2919727a924663aa87450ae21c8c2e4878100ce19641ed82b70cae197427c85532796135c29993dd0ae213e43a285530cb24f2c26b84c10aaa142c3aa8ff680cf195c32d84f91a66019c6bf490389a23a4a033c4f907b634cc5d68da1056e195c32e850b021e4f7448c80512296019c69b8dd31d2637cc07b818109a200fc703406780a2135414d86b31206251c48a80671b8e37ac6968181007e03cc42b40678ad201ac0338dc29233376c7028e111a420a8426880f70d6615a44a389189c0f0a547444dc39d1203dc0808d1a9b430adc32b865d0a163a2c7048e9f0536134c69880f70ad224544598da127ba37bc6d8c23b0501368632b865b1aff14cc26b84a0975b1e9c32c84f90a92042419e8bad01da465c05185329a670adc27c85530a9e042419e93d1105e11c4971935c8b9315c439184f9279a142c3a287550b92154c2a78055042e34cc3f18781056e0f6c084833d27a203b416f80950146452c94284c11afe36c46e186891b8a39fc6d08d049b87381467b8da11b5d36c66e98e931a223686321939a9aff3a0470486891d3d) (ReplayFast.packedGroup 6 0x3394a26807d09ca46fc09d816502d218ec9ed83ab1b2a390c72593411c9d4f6e6f28d8f1bde37c49a0c63f2ab93396ac6822519ca0eac6c78ddf023e1f949ed44418dfe565c3d687af0cae19743d082df06360c5c0eb80c703d2567c22095112a7e09c493d87ef012202348df944d0be604ec474c5c711d132f60798d2c888355dc3d787a1073e0f341f987e30fca5674ab495711b22110465e8e1b1b2e380407f811f00a255ba6c8c4c1289a560a65ed5712aee110465e8d9f1b22364c2ca805101fe55ea220cd451a8603fc0288440997b047c9a043d387a61cbc2298cbd03be4e4a65ec6ff03c624e618e9591063522063ac8dc6887f34f40be8dca87a7114c6dc872f0f42205c41d88410dfe565c32b86590cba196c16f88050c2e128c6e08041110221944348af511d60f4c0e981e91b160c7418d8cf1056256441cf83c3029a10fc6da840f1b7a26446d78051053224e43f08dd3099e32f442a81751aca015caba92a4997b03bc0788381067a346a49ccdb50082195c32c87a11b961fbc266818323ee216427380fd1b8d0f4e440886510f6195c32d84a30dfe1ebc3d08d3d07a6075c18e831b2b220e7c1e687e51b9654e40be81489103195c32d84a31b821bfca8a83d303ae0c7418d93932b210f4e69e86570cb6128c6e08db90f5e1e846c581ef023e031c1e98dad07a20eac4408db50fc61f946e995392b5922066dc83ab02f60a7ca3643d39a7a195c32d84a31b8236e4181959f1b6636bc028829707a65444ac58db487a734f46c5811f0cae196c2518dc10f5e1e841cf83cd0fc61f946e98dcb2a72133c0be83d31a9e32f4ab78881020603d449c8dc71a3617a42a086211b9d545637f959705be074c0f48d8b063a0c6c67882b12b220264ad7814d0176371c07780f121f60e0468d807d2a2956be28780fd018556b63318bfaab570e940bd8142ab5303c406a55a782e2569608e8154ab471ebc0ff81f907e1561e09d91beab07560c73c84cb1d252a7eac38a9f1be556861d593de99cb55dc7298de11a92390c6fe8e472b0e560c0bc866300a208ec0808ce4aae306040bc8d5691d31714ab8444190b223a4220559f8dfe565c3d687af0cae1e8402c9187237e0f341ef813aab3b55dc7298e191c5a36546a48e43054a03fca888179023e133c1cf814310fa1a4c028804f1bfa0f7c6b8559b820a566605180ecab2f011c021831ca6834d04220559581f2564e04c80baab23195c32e93ccab1f08041a9558dab1a35241d18d40ab1b0e941d38de0ab170e94aad55899c8e190c725558785420a6c6ed5585808200fc6f2558389a6133c73649af847626baac0c50f13f555eeabd8854aaff03e40808d06aafb216442a8865283b21e4a0e557b90f20522abcc52f094555de01e80411a9955d60849573867a0e02ab8c6f50dfa153aab7c03d256555b61e19510aa8f3a4c3218e9eaa37016c37f86590cb6136425f944d063a0c6c02382b3022e546caa38092aad701440268d2086cb1d641b25569aad2388c14b8e10aad30a9414d8df895fb014457e8e10aa63136ca985567aaca372c6e7863d1b8d5596ab28e8b0c7e3a3aab2c6430c823a6aab1cd570c86354aab0c88902ad557e3bc92deaabb047c6a7555b97c22fa42468bdeaab303e404c80bb2aaf069c1145555a8ce225aa88c6570cba5442aa9d1371199554671a8e310a1e33eaaa7c6631b8155360b98156aa97014c0278d76aa9303fc8e85547831255163d685d50a72174aaa1c0e10aa955063d786590cba0a4423583eaaa7f195c32e82b504e14ade38a848d256d54f62af848d1cd954ee73d85951d4554e66e085951b9517fe30e85850bfd54de32b865b094154d603f80890222045c6ff552faa5e36baa99c94710ad54c632c865b0b8612faa97c6891b890d961938364aa5b2bd405d552b9d463a5c3218dd6aa53148ca93c4df093d54260229508aa4b05c41b255238f5e196432e83eb07da11a41484cc19be635741d38e3c997f137c08885270af532f632b8659197a33043508cbeaa43195c32c807d00f61b42583c459160e2652a8fc1f907d52c0e6ef86631c612bf632b865915f22bf43508b02a89b0444a26551b832e024c15b951aaa3b461c1a5551b85660c62a8cc7af0cb2197404681972a2f0a441f6551581d246faa89c6cd0ef9490e3d084e724850706457884c837b07040de91beaa230acc138550f9b6a36b41d38d3caa1b3a0c74d85ad1b01542e1b7877e858b0aac148423d858a09ec12583890479542609580a5237d541e32b8659011e02343685505907a47d2a81c1b7036600e2a80c74f0c7220e29a5c7cd269530fe311861f186d30d661a8621187d4ea69d4815687cb013c1f28f14a9ff215c46d9162a9fb1bac379834ea9f7461ca778a318e56449a1f2c3e50f8e014479683df1e6a0f940298f3d23163c3ca7d8f41220e1f143ed8f3b230e28c47a254fba3163c3c0288f2d07be3cd41f294fd0b2a53ec79d54fd80a23cb451183a71e4a1f148c354fb87ca014c8838f3ca9e711ec2504a319e4a0e9c3318a3087cb014479680531e7a34eca7985c709b6015c1f283df0fd61a5495754f98a061552a79c05129e63cb2a7bc22f113253d643c8142a9e70f7c3f654f18d2a1fa28c5c185231553be11f826ca0c30cac83054ed85560ae434d439b87360b6421454eb8d06)))) (q (q (ReplayFast.packedGroup 6 0x1384a9b45f78dde17da8b9c04722e55bb63a980eb06a54436328910d23b502ce09b80b303895bae23094bcad470e4cb515225a38a48940d8842ea4c705f493156e986de4dc2b73d21b135a202ab72c2350466024aa74d137082509ae3e6826b12ea53a416882cd00720e4c0a683d0adc758a434b4945928a105ab70c6d30db24f82919c2b724655b7e24f803101a15b76158830307055b6e158826cacd71274b3584a0adb31344081884cadaf117496e8378a89f03f42878495289e030ab6ac5ad024a055ab69c0a30ea603b2b68c75325c55b3e027817710b14d46136935104dd5b36048808b06f21d1c1c156cb8536198cb64c23b04a95b1e3e2867cad8b024404587532d871d141c056c180e601b4061944f09215afe3788554ad7b1d4c2a950dd89c64372b5dc67504e15ae615396b783062162b5ac7250f015ace02088f910b2003424756b182124b8ab57c6fb0e0a1562b56c1a7230105261d38148ad572bd4b3656a98092044429380930056127ab53c8c7113959d60889674a27f0ae489f56a5816602c438356a3872200e2b50c03704dd5a7e23d940ead3b1d1427c87230e0d5a6e38c84f10a2148f60c3923ca3eb20fc8fa532190064c82b4cc75108de20d2b4bc3910726477ab4ad2dd22da5a4e0da81b1237d5a4639184f925165a3e1a0968d821202bab45d1b90ebd5a262eb919b0ba15a1e6bf812527e90d46920888301aa003c0aa434986a21bec1a4568588be4d7ab41c6510e6a25dab40c6b9286559fe4dd8826acfb26a4552866ca5a70e5496954978e16525aa6ec7b10c0a5372b3dc2d10169569608e95a4ac03132c23a9600a84705c4a1155f78b9e05b2489c9132bed59e624e962908fa153a8b4c47b22d159de57a95faaceb149c0685673920e22dc14156719112055209cd5e7097d04de09c8136acdb025cb36566f81e23baab27c32b2c9d59b607880bcacd71ca433e566985fa1c1ab33c4752c45599611d827cacc701042658692aaaf555c05e566189b6024ab2fc03b020257ce0b995f2acbb1f7c096565b8a1657eab2cd3fd0289595e4848074acab23fc25756538a1602f2b28c4cf2409593e3448282ac9b0264b12564b89b60654a15564990ca02f4b23c50b09390fe604c80fd149a589218fc3a707f10c5618a86f3063d59160c596438b8e17cab20c1572c7f5164256563d806a509ab1dc643045d58e69fa951aac6f0654ae9563583ae04eab19c3990f6517a62f4940d126158c6118941d113158be27184a0ac5b137425f562b83d20c6a518c26d146209c2aaad555044d581eb038142ac5311ec26b849cac4f13842f9562581fa143c05e55fb813202f248ac6332b99244e48a891311e22bd4afd9623898a12a2b10c17324ce055ab0fc2bb012558760ca961b820e08dab0cc195046d585e0ba82a702aa58561fd961391b6222aad2c171028a21dc44195a4a72f07c49cb561183ee08daad4c0972b51583e361960d8e3e1dfab05d47d02d958261139203a4060feab03c8792c0b226411343e387c61ecab01c83f12f558062d984a8abff04a4108816cabfb0f543d949e3856a456a4f0c9e313c2024aafdc013017950e60299438803f007c0138092abf300740128092abef13142b355e584125792a0ecaf5283957d6a358148abe7013c90255f1a8fa56daaf7c47d093d57b6029847525dd4576273915cabd743fc16593b0878b0edc13843b982a20ee41e287b2abd3465caf3c74b0d3102a60bc9410814f029c0548706abcb1714aea55e389ca062c2e285f2abc319d424f542789c6509aaefc32b01ad53be15494eeabbb226c113485b807a216aaedc4750d1212aaaecc20b25c5575e184837a8edf14a43b795ceabab062c9cb55d38086043404955d18a6e150c38355cf89ca15eaae6c74f1071572e319919cab9311fc25155c78c3207648a055c58a8a152c3834341866a0d0438355c384124e5aa0ac0c1282a4f7aae0c11f074e050aadfc2e9017d56f601b84b9052156ee14c83f4ab7319cc8c355b7831617140b655b580a2132434488572b6722dc14055b1806e09c2ad6c03f02ee013c26a938cab3f05cc092926702a9498e0a292630bcd56762e5813502d944f6045913cab1b0a4401780ecab170a5411d8256ab0f0aec159867c800b241434980050951460e1149183028944fe08b913eaadf01042668692a81f137ca07551b813a035aa8ac5ad1b094f6e68386431a15398673086431cb94d0674f863f1d4d4cf605591be947303cc99e49399b3e190c6cd44418dfe24e21e9c4032a21032e1e9872f0f42114c40b883b10821bfcacb87af0cae196c40286170c2a128c22080cb063a5644158939303a60f0c0a68a2f254a28ce02b805927cd28be0848381144b0cf419c83e8943f01dc03e857b0cae196c2518a7f14be295c53b953d151909fe02a807706a60e02065c6570cb6128c22086ff2b2e1eb43d787a103ae032c06381e906060f4413f8a1f237e04ec0b28b3a943f195c32d84a300fa28945198a39145e287ca26953c9a8f38d43218e3887f30a7c1fc427f86061bfcacb87ad0f5e33943f1827f00b20f7cac34ce5ab1a377c71683ab1a8d09fe6c883032b1a55dc37f959705be2a7c6728d5d1a9a350c6a38d410cc6014411d82b70fca09541c09571114a454419088af10aa09fc0808d512a36354a672c7af0f5a) (q (ReplayFast.packedGroup 6 0x1cec88656e38e825b8abffc1cb04415ff60e68220a26744cc8b3575d8d6e4e12131c26904c60a42898c46922615b8e35b96e3224d5416234836f0e8e03ac9b753638e2a5d749b154bb8e2a123427887430e42541430d916712822a9448691b30d3e52eabfdc94322cd5fe68e486e2afef1d142b887808dcb1fdc37257f5889647a2bf9c62326115fc6075928aafdf1cfc8d654bf83724eba3ced49d13411e66234917a8dcb1b943ce898f243626d4a5f46e58dca1e62b73d6e713295fb686490bb0b2a3dc2b42c1ad2d095bfe3a396feafd713742eb57e98f461762bf3c2ab06f15f96b489278afc706e49af5437811650da8b0c7ff0ea24582bf0c62d23395f7e2368834afbb11b44bd57db905e10c2becc6b70f015f5e22697d0afab15c4be9c4f90a655f461b782cb12755f3e2368838af9b137c25257cb88da18dc41c57c9889252f2be3c219105e086abe2c74f29b14efe08e8171277d5f0e2379500a647112499157c182a616eabdfc44b25a55bae22582cf2dd55ef6165897488030e340a7840107995eee3a48696a6db1cbc065936caf73138425257af8ea25eba4a8c95b12a15ebe31b97aeaf6701240238682ae6b195cbd9467dae6a19f2bdbc4672f595ed611281eeaf674c841c7858926ae19f40da826325515ec63a897af88de20e2972c58125c9162e0b4858b027506fe1ca845f2e2206fc92981bb237d5eb60d6935eaf571bf43d957a98f8e0e3c95592d8af4f176cbcd57a58e961a5a967c44d259d5e8eb5187b2af431ee43fa857f2eb55e7e34f979aaf3b211443054a38516528abcdc7c708061fba248c66309215e663e294eaaf2f1e8c3f752d9871e4b62bcac4d310b148fe2ed923eaf271d4c2aa579183865c42bc7c2d508c610b2bc6c7a50fdd5e2e02c805b0d395e263828318af0f13c428a4c419882159abc2c39508615e0e11f83ecaf0308fc14845618ac203e43af86df0a295dfe06a977da49a08a2aabc09901f2555abbdc729224d4efe9df8154aef3047c0a154f7823e05e4a7b5777807a01042cf57758e5219fa488c62511ea2442bb9c7cd26ad5dc64329594aeb71944bad576f8a06214a94cd2990cd95d063de870f2e8246cabb6c48d0f7a193c278870f154a24344b991b30eae14429b9c7c726e55dae234939ca3ff11a48d1419982be066206fc21f043a037c8ff5769a9664eaa479c599124623cabb3c5870f655d960b5821caec753bc1cb91e2aec31d4c2818706aebf0404b10575da532167a4acc9590eb525164a29742aeb71f4c4c7534784ee4d1abacc4e109395d5e378870506395d56023804306295d4e3a8846b1071516e06680c901d919f6a2d867d2ea3138c24e4cb18e1e1c2c658574f806a0712ba6c13703894d863e69360ae9702340438378ae93043c0685747856e0de298dc25f0639110e221931aae8b536c8e3842ea75b11949d6573d8f7a1234b9e97438b025d0a95acaa5121a4ad2ba1c4f10c055d064ac875cae7f22844ab573da96a19b2b9dc4e109415ce639c875cae6f1ae434c573584c600e2969c45d25a55c76a75971d09395cce23e849cae6301d448d8566ae5f06440a8572d80b612ec01c572b855a0a42b94c6f90c1d337e3508cdeae4f062c0b6572585720e0ab91c5810c055c8602b805504415c7e08b83828907120c2c8571da9d60244271826d0cf95c6e3fc858113195c660848382ae2f06b4b885715a9b6471c21854eb8d0653ac1365713835a4ebab88c39508be10c2429c75310a55c3e16a846308614bce73e85850c464bcc4d9570d8e4a1e0ab85c18902d9528e3a6834b29461a62a6fc1c329bd5c26094816cae0f1c4c3db8668ae0b06b4b81c38f25b92e9e390872f174d5c06160929ca4271d34a19828f0d3e484aa74c9a10dc253a2a5ec2cf29790cb61968accadff0b2c392870692a71c942818952adfb06e41ca842ea79b1cc484593cd06355bee21d82c106ae447494e88bf13594c0e98191acadf3524490a9380a94f0e1c21a94a6adef212c44a81a2adaf0e54b6b46e98d9a1ba2897c635225d4d5e4019356a747200c9d14e698ca239a2886c7f7221902ce38080b2922703f4489516989ae45a22f4c17d0bd157b626195eca82b0a54a0a55b5853656d21dcc18f077109fe03d827e800b014c002518382f2460aa36c17b28d948c60c09230a557200c95552af80b64aba135c44d04d5513e265944eadeb060c1fd56b989aa5ae2993c7b9264d58860929620ac9f0a6cb275633a39e58ca61fc173045130d661f8c3482bb02040ae546182e651823ccc6db0f314b6e30e92daa3ab16048ea52e58f7a4b926ffc6ed1bfd461601e9184adab05dcb6a414982f60522b54c4df2d5148f602b923cab8305ecae055db81ee35faadfc0fb2b7d568626795daa85b05dca16547f852a568211ec64f0479515e0bc8144a7db03c49f65403898e515a42fc29f28fd217627194028ca7194c42f46558caa217223cc65308f15b7608796dcad770ad4b5d43c585660f12affc1852bfd578627195e0a8531384a1453df852a4f7aa9ac6ed2a6911063768440aa33062ca8c545d831e5172a1ac40328695bce07893f6a7bb0ac49ee4da181ee3682699c1031a65266e3e7899a932705c44c9468b8f9e1a2a4c8c2ab132125be15b896eada70414b6943e5809a0f92a79c4d729e55bc62369500addf) (ReplayFast.packedGroup 6 0x1f4488954e9814a00e29e7c713279d239e40097668f371e6c3c9845911ce1062981d6e1260653a440459098f8e011c02283cea68f15ccaa1497d8e721c3440389a911820d5c4be93472375641e43d884900c2050ac3dc4f930f5641614e8361118a22a442c99038016094ac80c613184d26be02889aeae535ca441c44158872105490a9192a9b7109ca6d58ff88722e82b74c7252dd163f6375854eb1f71c4c703931cb1f307b429958f783da5f52c77d8ef236563d639187a10f3e15c4b4e97d50f02091405382f905b963ce27c94e6b1e3042419c97e6a64f123497892ff264d057e0af83ecb1df49fc97858ed8e8a153a922c2f301f60bba178d2450c9203fc07c82f0a48b040c07e82f08ad349142b4530ba3824c2aa49c9a10e7e524ac75c4b70a9d63a6a198bd2a78717749e153c188b2209a171c6e705c50cbe0698355065d1e56c2484bd26324f040b491de8dc3209c41286e10f29639e382854506a5639698e89a7123e26a44868581091a4cacb4d863d0b31638e0478236a8b715c427c87452516153ca2d94f32fa9637e2bf98deb1c31604246859ea16742cc82458df8bba1662c6ec4f10b021c5424687f70c9e63048b392e5128224fc552890d12e6247c8d985170a221cec2cf82a109a603f40be9532aed31234bb493b4b1b709dcaf348638e16123427891670abe218abf9c7d12fe5636639b8826b0336064a4458d7a36649fc40458d58d4261cac69c5dd2145634608f98cf82f2581a99ac74b051a15542a780e726696336281860eb1971c34a4449a39346202ac64c05300a21a42c62c7c53189631e361878485c70b8c28b58c58e86487aa99d5330d65630e2af9134b183459ca5a93b4ac1f1d3c2a7527189b612fa914c7190f261e249389228a43f1c7c361960f253e19ec3be921f0fd54536392914cae9b5a94ba658bf82260e0ac5ec0ab0389587e273961eb1771cdc97958b98a0661d2c5bc639233962d631098b38fa247eac58c4f509ee6242c57c1af27a962b626f9484b153187c98458318c3e44caa61c1af223d4f9630f8827258e26ca110c24507d902c60b586350ea603ac2349131044260c4c548289050a62ac9f294c30ba602c425987b1069e262c1f558ab832a024c26d84e50aa162a62348635233e478cb7684b705ae4fe2c18c0eb0ea604540899830b14f153c2a980eb0c7526be14a89aea897221c459944aad870424b61968cb14b142cb1458a38452628666995a6b13f13840248055021248cac4ec7df0b821ecac4dd0a31ece165484c414782fa047c0a35899821e0e0ac4bd1b3091a5da233fc69f0cfd4b9e3fc92b90b0a4b9ac4ad11d1741624e0a881eeb123212c44a81a0b087447421d82513086269ac47cc9f270a31ea8fec5710e8a47f2994c2d526516236b83927f2639622e5269594b113047442d588789e225cac42d1a929de1a62c41c43717e1604e3d79812b103133c248576190025d82b7ac2a72de9532e30f94ca82bb01e40ae57d98e3e5f629dac7bd27691a463e78690afab1c8cbea41bf8dfe06fa8d9c7bd236532c63868cb0aedf18bcbb753838e2e4e0a1e2c243078961fe02894748aaf0fcc2ab53a982ee4ea24aec717270609444ae587d8dd6205a36ac581045a202436a86d7131e24fc885587b8ae2153ac3cc61518dd158607f8560a5ef4bdc28b5877a3922612bd9c7272f6561d60759138b0e71cd43ad58718c2e3142c37c48730db1a7c95d586b97da2edc1ab8b88b0d306bc10d53ff823a4ffac33c2c708256196646861f1905618e631861f18c1618623d849eab1f080cac7550b8e4a1d1ca85585f81c20462c2ec7450aa51e5e3cb9228b0b7157c387875eb0b31cdc3ad57d98e825f62c2bd6a7044d4d663a29358b0ab193c38a87fb0e7e0b1c4b9585381fe48129b6c7fd26d9614602b805504354dbe3a9936eb09f1d1c1a6532f8e0a0d320a3d32f028d613630f9228b0971e5c3015849897a1762c23c2cb0699611617a83050e0d23ce327848d11e51f3616783788cfb1f3433e5303adc24c0a9b6c75326d95dce3a297e4871f0e3cbb9583d804e60f24c6c7250efd1ade3a086b68f3b263436a86db0f3a201ac21c8cf075d6106b96869cb07f1c34403583d80f20542c1dc4b70909595e02b805504311b8eb2b9622845b269c4d0898f23821b8a115c22b00d608b2a51c2d329451ade38f86b69c130b0c21c981b242a104a4c6c7f5131a263c4d989a71c1126c64d389b0aec71f24341976329d560e639b8e7cb06f45cc1f64abb95764a72aa9c3870586094420b955307654f8622c873f058e4f82c1ac10b2b9d60ce4c7893f0bf960c6429982f8e0a0d3ac16c7f70ca21ceca5c582ba26e255a3e5c7cb08a2205ac14c61518f91ade35b877eb01b10e4c0692c8b04f334c0ac50eda1da26d2c12c1cd223d608e37d831ab0431ec49fc85070c1d38267048806836f06dc284860e8d231cec3484b638c462d8abf7c4592fdd607e2308914b03b0e1c163841684c71f3413183ceb03710e496456e7886e5b9ac0cd19126c9605e3858972af435e844d3581585560df2c09c7a10cae45cc1e5581183724b729fcc39727f1603e38285070a12565c01c580da42a105233ed7b30cf9602e1dd87b2b013076430758078b0e18a430758058372447ac01c047008a0f42c00c62d2b995c260c29708a21b))) (q (ReplayFast.packedGroup 6 0x657c9ee83cd02525c24aff9919254954ce15395852a9e05fccbd80512b6a37ac6f481010d1254caadac663047639b473581012b6965ee6ed86631c01655637a86ed0d3e0d7c3c086fd0f5e196432e83e92eb70a4451296bcadef28cc3d7836f06ea0c1c8e7997b07d12abe21d8aae88ef65bc34f86ed06be1bd423b877f0f02329437f83d308061f945f885fb232644742198317174117ee1af8a9d1532100c5f883d307e60ed45d095350aea4a121dac9a7119e26a455287b70e2610ec1288def0cda0ed42ca8c6c88ef2a7454c865719320adc1af8ca50d3e0f4c2018407330a1f943bd998906de473c389840307e62fc45e699551866620ca488659193e26b411e89a1226e269c46789a90e7a2a5c54d87b70e261fd43d7864d070e0b1c4ca841707622d644b984570142047c8f18c7b2eb611dc2fd96f6b3130d541f9996f0e261edc5f88ba10876094488e9953331230cc6d681bf24414d6e9ad8454b313269c46789a9154a09446f78deb0cda0ebc1da86430716353acc3d693085d661637a86ed0efa490c08b9284b3071ebc32c865d07d626449f35981842211c2aa7d54f1b5965feac48db8b2fb65841f6597b8dfe1ebc376831919be0dbc1ba83ed08e265640b282112549337e37f86ed06320dbc1ba91ce99bb337c66e5979874e51b2346c7d30d1951c615a89e309d251c2ca5c2132b6d53fe1c38437075d23a61c388a086bf0d7c651865711d2210c065840307a61f8c64c94ff1742547ea8f8bf0aa7b35142ca8e1aaa3f09446f948e986be328ca7f8eaf1922195c64c86fd0dda196496f87e709ce138ca958c6d2a7a3174245c1e30a650d7e37f87af0cae1bb432c87a10916541ca8f835f0fda652c27483ed0da20ad4474944d06322e84cbbcdf51c4e0ba468948e991d217cacb6cdf51c7e0e9c6af5189855e473a1afc6590cae122c3f0951f0d3e328c3d7865d0f42210c0658813321a0f2c64c8c9f15362a5c5d08bf10e161cd412893831bbe37746f788fd03060d7c1518983231213443ad41fb8f5a1ebc3d387a103f607d4956596b8cae1964cabc08b01121b42ac0c45117e1547e32c865709161e8415c91f7011613a41c187ed0196210a245cca30f421fbc24594ff8cae1964cb58c988917655ca7f8ca31c7a37cca8f8d370916374c0ca996d1c465604cbacbcd06ae2e82ac0cd371c4603d4026829f0dea1bfc1a7834d08d20f9c11b8d850116045408681752a6e3a4c6888e792b060ba4ac0596d8f5e0dec0899221070611a414283e88917013471e94ff1be60a7c01f80f302fe195c2458c98aa3f38f4a7f8df3053e00fccab865732da388ca8f8dd302fe03fc64c8a9b091731b48c484c1091654dc73c551f832a041c3d7823703fe547acb9cc7b192265c630e8c86b2b7656c11b596f8cae3262cb6ca2506f565ae3508c9eb2d3112c61659678eb2389acb2c31703ce0c62a7fc6570cba53fccab8272b2c71ebc1f4841f01566464ca28470a9ff195c32e94ff056209bccabc0cb1086655acacc7af0cb2197414883e9323211c2512c7af144953fe3d787a132b20f341cf804719461bfc32b86ed0cba196ca4d996304de0c6c49d81db018e128c01c94ff00b255a2cb1c7af0f426564200839f194602440448293055254dc1f483ed32c253fe32b86591932327c54d8a9718da1a8471e8e231ba639e40bf80ff091653facb0c1fb046d65663d099590fd5657e32b865d06026576158826eb2b71bd437f84692a4607e41a7595988a2210a440cdd3110236cacabc7a10fd5655637a86fd0f5e1bb4b4a5953870e1efc1618251253a463c1d7588b9b8234046cb80f902f2622aca8c00f28ad653e3519188b29b1fb427491f6a67b04c499e594b8cae19643d082af0fda652627486d0b28f195c32c80890aee1b42ca2c6f50dfe0a141a659438de61bec3bf594181f264fe0bc8226a46f044cba3496789ca48da348d20d12ce1a42c9ecfff1dc20ba4805593b97820d5c5ca56bf8dd65afac92c1ad08be0e540b5842b03ca6492c9cd3f90f6564de36686cf012564d62c38b66b22f140cc8b59338e9e13e42ac520b8e8a016c02a84f9241564c63a4978ab25f1d1437885350ef9479642991e4b25b136c272854eb24f214cc8a9874988b1aec34b49e3808e278a5a1c7c3270d2b6e5a1980515b52d9e02b805b0bb12b6ec938adb19462d9c3108b7696035c249c94adbb24e328c5a181c30c363114a7194e11602447c56d4b018c36070ca7194e10c422c02622c45f1687649c6258c450c4230eca618b42b2570e5c3d95927b24e2d542338c2eb25306bc8de59278c36573252dca5b14be024abbfc0972efd649631a821cacc3016cb3048f38f7a23ca92cc2a324b1648e0c495c2b24326d446789b7117a2a9438b82c3070e10d43df825127060bbc1d79245076619b426782a52395647e2c2975a8bdb493c2f6591d88720b0c22c88238e7e208ac8dd4c9134164661f4820707d9645e3a78558af2713e4bc9591589b212fabd1c7c710021bf428497a2af572004bd5860e8dcb15fc3e886e4b2271f3c41453118b024c42c88c50501ce1562c0bc64f302d4576084838091bb237420b451982224572289c5190dae144a9ebcaa52705208e41199110f1e4f5ac88d1ad0f12208ac87c7210f95643615a826eb2171f3c3c357678fa21e1ab70c5850c46) (q (ReplayFast.packedGroup 6 0x1e8442086ed102e10cc0e88bf1155e64dc94283f6a6d31bb43d081ed102d4a3e32b865d32b917ee6f58cf50a1e37921dacdb305ce36e20f3c1bf03a31bb43e541bf876a10cc652865719321c4c54c8a9d03ce07440df835f0dea1bb42018407326e1f9c3f18bf1155e1e0ca9a85fb31292abe1aa837706e62e845e6825127060b0456143b59532329454e86571932079c0e8835f07a6100c203993717e20ed41bb8aae876b07442018bf103ce1f9c1e98ca50cae32641f986ff0dda0c5c5d083b52239079e65281e703a206fc32b8c9917424a3ca88951ea51f100c0e841e78dea1bf43d786ed153a2a64b4a81d1080630cc0df98831ca6079c0ec8da683cf06fc61998831ca6079c0f28dd283cf06fca848d5d023e066c72981d12a22195c64c87b70e262a6454e82df02f22d649478d8503ce56940aa952331ae22146888af526d14a3e54c8a9d0dfa1bfc32e865b02ca00e4063928eaa1307ac0df86ff0f5e394ca849533039e10bcaa4cca52a77620c6195533837e0744a888df31ca61bfc3769532aa1306fc72981d10dfe1bb41e18ca51be65424a99cd11063a0bb45d05509953a011437f87af0cba196ca84842f186610e45d0814d018e00e2a97c6f50dda1e043f18782aa47043c18381d508aa4ebcba353d399fa390c2878e46964b54ec6af4a3b99e236cc1748dac88ef09bc1df831a83a311dc0e88a3b0f5e1e8459281eb079d4f1e1578290a46b363c6c982e919dd079e3d686ff0f5e1bb432e865b0632079c06381d527a52c9623b81d114761bfc376923517e2329432b8c99037e2e8458fd38311fa269c88e4a3b8f5e195c3d083cb1932646465241d188ee28cc37f87af0cae1bb43d0998303a20f2c64c8ca515322fc46728129237e28ec6f082511742293e063831c94772fc454c86f50dfa1ebc3769883087630ccb4a8ba0941f36b46da83a31b7107460e884470f5e0d7c0e88477060e337c1f4845706de660c37e87ad0cb25bdc2389909164a28ec58f8a0f149e48bc0b587f50f764e041c3980915c62384c8f8af283a3660c23b8a330f5e1e849e3845532120f3c0e8814d03ce4a9451298f133020fa29e3d3a113ca5d2ccc18477146606fc1af86ff0f5e1e842229523086254bc1bc93d10116043c952812902d24f1c3bb85f30fd954be15c81eb278d548e51987af083e5a4c1f4807f2fcd4f1e6608bf0a4d349a465253378862115292bcde11c320ba467e4e4f9c2e377c1748cfa9bf30a7c1518ddc8d4b23fc2544477849206fc32b8c99311a32921fbd28d33050af63d087ef0eea1fb2142c2a301fe0da20dfc35f0f421a7c65284770fde1faccb795330ef606fc14282bc86c765f41f442bd89ca0d7c3aa87af0cae196432e8c9f0d4a0d8c137917301120af21b1c0471466196432e82df1bf20e7c1328e4f27ce548c1488321294236d46d983f724ae0d8a727c4e5031648f40498db51b6603bc99b83f69bf313943d786570cba09c48c39535057b02341f483ed32aa6584a9742858d3e1e843f784e506be1fac3bd87550f5e195c32c865d050a09c4139918705260b7c1f69955193e2a6c54b86a31bf605fcaa48df8850b1a7c3d087ef06be1fac3bd87130f5e0a141e68433232626a445e82bc9bf338743448df89bf737ec3448e32857b1ebc3d083cd0866092432b844d22e62e8415e83e9016e0bcc16182c1186611745e642bd808e28cc3d786570cba09bc8b983e907da0af4727816516b1393e72792a4857b1ebc1f68a330cba196ccb1813100710a1602384e514661ebc32b865d03220f1c142826f22e62e841f483ed025246fc15e81d30dfa1bfc05a8e4f84222d6215ec7ad0f5e1e84a8480a3278e65142388c33042a05ac21c97ab32e6393a142c0470dfe1bb418d82650222024a0dfc69f08ee1e843f7953309ca0d7c3f5877b32de28cc3d78659037e64249b983cf0322077414282bd01260a4cb77958516065d6caa742bd94661ebc04481110216473c1f483ed02524a9420f9958850b1ebc3d083cf032264242728a33050a024c4b38111029a074495241bf86be1e8434f84770fd654cc3bd87ef037e0a1415e8115032a656a15ec69f08ee0d7c3d087eb2a661dec0df82850fde1394cb78a330eaa1ebc3d38659329e0b7c5649535012605bc2f8818b255e5bbcaa595851606553cada82a72a921a8c64f4285850a0af2ca7cca532de1e8434f84770fd60d7ca99877b323206fc9d08454b2331bfc3768317323106fe34f84770f4254cc1af87eb0ef665bc65286ff0dda06fccb281eb32332fc4557caaf174106fec8c869f08ee1e843f7951906be1e8434f84770fd654cc08a82370fde13943bd8a3315322fc404981bf19ca0af422a81e119bd64661af87a10d3e11dc3f595330ef665bc3f786592dde5614581954f054e5d6e0bf95b501fe327c54d994eab6b37743318e1aaa6765bc1af87a10d3e11dc3f78a330dea1bb43c09983031656d4caa8aab2dde54ca555c6570cba011c1588aab04dd54ce37a86ed0d3e0d7c3c087550dfa196432e953305565d6aa99cb030d3e560ccc187af07d26464a9959558cb2196c2e384beb233044ccb055b58d3e11dc3d087ef0dea1bb41af87813306062ccb787550cb21974042808b012213042f784e109b665544c899612b6a54cc58155b58cb219744c8998314661ebc32b87a12b22) (ReplayFast.packedGroup 6 0xd7c73c5231850601bc91887e71cf26654264997d1cd62224439853d1afe34a2918c111008639c4ada9465098e39e40c48e6b0576456a72dce5b1c3648c4cc5811f003a21e40a1839f075654446f2523183260a0c0888043003a45440be81711ce235d42729165247a38041598de503c2390c173947e9cb70a0c021811f003a21e415b8e5b028605f40b88e711aea139491e4e5b8cba195c9ee8de50756662a458c2831b2e047c00e88791b8205e40a1839f2a2237941d58e431162386c4b7877b26d2548a458cdc102f2365c01e80ff10b221c44588d292a360c9c1948e0107b6396a458c03d1b8205e407f885911360a0c2a08e75045218fccc042839162386cac28e01007a014414b988b1b8239b41419231330339c43f28e7a85070a0c73d588b9162386c00e999f15ea66249e5959333314f2e32b865d05be0ba49e58de4916300748a895851c02667c57a988b1a52669c68080971162370405d82df251e66946f248b1b11634a4cd38d01012e0074ac28e01333e01444588af5007a05e4cc08de5052a216443880d4b34f622c69482b72b0a3804ccf8051116200f432b865d27ba043c6f28295334e0c1c0ea83791b2e0c8404e81e11b8205e442c887101ad669e32e865727ba379400e88791c860eac0eb81e31b2e3704cc2c11f3309622e00e999f10f20154cd48de5334e37040bc988b0086028c8df811b03da390ccd0c3ab0285622e01e95851c0200748a8999f3352379414a88b100a2669c6e081791a02668472199ab05be0764c4559ab9bca0a5408482b706f20c8496b59a980aa0adc00e8af50cae1974023951104de4f741cf82df1a025074ac981711b2e4cf46ba59a7803a4544ac28e011bca078c68099a583ca390ccd0c2ed28fd667e73680fd020234040f18dc0ab0b22c473682ad239e561408180f71c360ce46945585ab0a0f7c6ba8171333600f434988892b4d561615691cf0642668444488732b0a386c19c80d91a51561614e9584803b2214cd0801cb33307346cb597d9aea196432d84c1116251943f38e79099239ac25f964f8b46264aa32c4c10f5e1e9c32c87a11ce2131caa2997c916339b426895830fce39c2141c7590fc639e213ec1f9046d007670088b111321bd4ccf83dd003a20e40df99991cf20a6c14186891cd6519413e823b2b0b0f4c6f254659cb61bd441c81bf1cf6062437f87af06420cac19284591a52386c15b810907021deca328431040a4b8aa32ce6d168228fc0fc96611b82559c0bc810104510a0e72d865905060a0419284590476386c6168de52b22110c947401d87ba396c458801d00e205e40be8dc11ce2592c0fe95b71cd600b4a3287e71cf15196b2786891a520a0c0839464803b0f7472d88b1007a195c32e99a7003a39e4cca999d334a08ec6f280472a220acc13783bf0886390cac28d2901ea03c4cd4558580ae196499e8d97081e561461659a5a9020a0469495858d121524735401db34a0f7472d818900a222c415d83d31bca08eca40827d1a520c84192821301da386c00e80a32bf23404260958510a966a668093dd1c35669e14d99991cf166960c480570cae196404599a5052a0a5c14d8de51c3639e455592deb34b03bc1ee8e5b00a222c442a99951cf20f4c3f38de51ce208ec26894811cda042c694599f910a667acd1c5a30cb2196c2d485b31ce249c473559a187be667ead38d74b33b014414d8854b33701440278e0107be35d2cccc7e31cf50d8e13b999902260fcc3d78362b3330fcc0c393e6b32f079440b558581fa03c47368d2900aa44fa008c01101754b5e0288de52b0a08ec96b544b81b2512c4385995898256d42649993b2aa39aacc8c7af0f42657c1e69590b31f05ec1fa598d83be3702959c11d2565662e0f08e42b313078c680598785721ddc368598582f2050acc0d28f05be02eacbed2af1cd565ce17693deb2df0a6413e5965835646facb1c0ff32b7615c1b046a397321a8435191d0b2b303cc07f8d22949f1bfc3768a4eb29f29ec9c189e8b29b015402c8352b28b1e843f587ed032264dab92c7772e49398639a91ba9b7b39846de591f8cae19643d0994d0fd56466b598864b213011432e865b015604ac01c5725b2d65c92c6bc0f3312b035cc15d2412eb7225c11356f7b2ea328ab4ad6951b89240e48184d509a63a2a481c9031d3d54a632b865b2a515a566d786891ba554e6a9c8eaeacfb1c4c3db967d263956d626784d51ce1560632c865b0c4e12faaafce6b0cc637a2a9ecd011a16165467455399c261a247435535856e5c7aa99d5391a79547e7578e7b0cc637d2a84d54f1ba549bea9e8e209b27357caae8da8955f55746c945798dfe1ebccc3435f8cae1964273955e83cf07fc8a541d18fc60aec32b86590f424b7c937952e837f06fc1af86f50dda210454e8a9903a21dfccc2921083a306fc0658ba115322a7432b865d06be1e84420927d04de1bd437686cd03a21e0c0f39285022265da0f3c6f50dda0d7c0df884103a21e0c366953701962e8454b8a9b15322a7432b8c990cba1e8493e826f0fda2abc0f3818b247a2fc4c9b825101de15e46f28ddf1b5a31742448df923192abe1af86ed037e1e84420869f01962e8432b8c99102e1ebc1f593e708ae462422e8c332b020fde9c1982b294d07461af86cd0d3e195c64c81bf01962e8438b8a99153a))))) (q (q (q (ReplayFast.packedGroup 6 0x39ec11b4e75803a54a473a4e7b8352659273ac01d1aee1bf437a80d30aa539c60b898889cdb061ccb04e438cae19647214e6b898e5ada721c77923ed38c632b865b2c5d370621c88089b2f3abccb38e969aef195ca794d75a24a264a6a6c7b731f53406a868d010b4a16a46bb4d019d0216cc6be48b1830e4e5a1e6c05702620f32351d40101750d8e26d9954803b00746a683631cea168c9a78e711aea173c7358053098e074c0f581df03d2365c7218dc11a02060401d80f90d465654432924f10b217ac3218e6d1cf622c4718956d07be1f8c54f53e781f258829e5c7ad00ae016c2ea534f9cea0d8c2e28d749ceb00746a6934f2e1235d66ba801d1a9a074c0ef8e751b2d4d3e1b1801d1a9a011437e86ff269e015c0c281292b86084c8df81e901694d3e6ba93cb269e365a9e5c363003a353402287af025606ac1079253237d4d3e00e8d4d03be39d673a8dc0a46301549a74e7991065d6a73ac173003a35340f581e91c86340407c86a32b2a386e57a96049c0313942f94de58ef643ea463c129237d0d96094994a86c700746a6836303d234021b1ce75003a35341b1819103be370407c8e7b0fc21f9473c8e31054e05fc11388971136220c46b836507fa0e7c0a8436386c639d400e8d4d1ce218fccc64363803a35341b18e7103a607ac0ef81e91b2e390c6e08d010302231a694c0553211279632c865b32290d8e1b1801d1a9a1eb427281910be62d9ccc6801d1a9a07a4680819109ca17cc2d181d31b2e01143d787a101f258846ba812923164a940f589671c86102471883cb02fe0ac4aac82eb1c350d8e1b18e6d1cea00746a6864133190d8e00e8d4d331a39b400e8d4d02020d8c6cb89e502fe38c4ab68de503d607a41158e431a0222641768a2595ea564a4f2c3631b2e00746a681eb03d2390c68088c7aab21a8e16f82ed05d637949478e1a86cb00746a6811b025235d4cd1954c86c700740e98d4c803b0d8c00e8e31027a0a8c14f8e1b332237921b1c6a3003a38c40bd83631aea04744638d0113ca050cccf836493cb007471886570cba0e7c1d383a51bca390c1868272918f0d8c6ba811d0d4639b400e8e3102f6195c07e836502860e7c1d38de5230e4f9a1b2c11d009e39b400e8e3102f600f432c865b10ee21f444186930982131473584bf0b46055a1b1c6a31cda0074718817b007a015c91888c710fa0d8c5128d29009a21548a883651bca0e9cae081431b2e046c00a8253079a340417689e4879b197432d804329d10d963518e6d06c648c400e8e3102f6289469488c710fa04f43d787a106ca0e7c1e68143023e07646cb4365803a04f4cc88e1b009a38c40bd803d0cae19748c3953f04e6380473c82df06c928963518e6d06c6231c43e923100ae0074718817b007a195c32e8a251c364f2c6f28047267a365c08f8143073e0e948c3953f04e6390c7008e7905be0c34cce8d0115ea396a9e5c8c710fa289470d86a31cda0d8c9188057003a38c40bd803d074e57040a18d970012005499e88550086454468082e904a5289600e8e31027a66446f295c11b2e081451296b086c7007471880ef020603dc07e81011c3634a46808dc106c6028c0fc8e01067203b2463c6a3333e231a9b4c2ab25af0ce48e748c7807a1a8c7369231003a38c40bd869300a23804004801d1c62195c46391871bca0e9c50c52318982134426299931ce1231e1cf946c8d471a8c6cb811f003a38c4463839f2461231e00e86a31b2e047c71888c7246322c4a364e5b813203ec05d48c78d46365c00e8e31116205ec09e803d0f5a1ebc3d386570cba1e841d383a51bca390c02399912a7e49ec1399187061a386c73c82df1c02340407d80512b26219442c9439332a39ac29e92ac8d471a8c0e68dc08d470074718817b027a1a8c07f80f901e6386c6808d293322010c0ea80550a824cf46728e751aea668c9ff48b18cae196414982a7054639e470d877909ce1b42351c01d1c6205ec113801d1c62226c44e88c70cce3794458839f0d4522c600e8e31027a664470d82a302f600f432b865d2a7e09cc8c38e7905be3804a1c83611cd60c9c29e8d288d470074718813d0cce3794cc88e1b0546226c46b998e8ccf226c46b831f82f60c7a00ec01d1cf5029638a8666803b00740528dc102f222c401e87e31cf2386c15280ff33361bfc32b86ed0cb2075c0ec8d0106364f2c3518b9a93cb0764721435f812e02ea141c31908a902960e688b0803b22c400e88790cae19741418d01008602949ee81d51bca390c1d581c91b8205e40a1811b023a46fc02b8d7485070a0c00e8af528ca0d7c69480971cb602ea1afd46524620a0c1af8e791162007443c8055335202ac6f282a126d237040bc941d02860b7c08d811d237e35d44f2999531e20c8496b8e00a8cb22c407c80f11b8234a49b4c19303e6488291ec33d2bb148c61cf95111bca0eac72181d91161396e16f8e5a916348f49188dc1003a2bd46cb88b11a024da470d8193023e0a0c43c86f50dfa050c035817d02e2564c7388d752bc60b7c27299550ab248dc0759220a6d303ec9e59592a47b48c46e0839f2a2237941d581e51c8548c66cb88b11a020a0c00e8af52b2a0b7c9e58e1b1cb70adc08b83830ef639ea458cd97023e666c141801d10f2396c6e0817902860e7ca888de5246222c414e82a11c36) (q (ReplayFast.packedGroup 6 0x27c8a7958b0b5e188c4b98665034a10444514c479aba197432b93dd1be60eac660896f1ca52db632e8d430cae4f7472180a300aa010c8df811b02a6150429e88470f5e1e843d697ab26d201b4077801d090e1bd46b48e0d1072311c0df80ed06422db4cbd955f2b421a24b394b6d8cae2db45bac61f16e93836108833d01d935a63d687af1ad1311e0518055008646fc2a0822502ca0872423c7af0f421eb4bd58d4326d2017c00e80410dfe195c32c8e0d1be2368c6c08e831d4e08ec23a86630d1256845be8cd5120208444238431033e311a721c4e71c85054e0518055008646fc3d687af02a635a26bbcd7702ad38c623a84a89aef222448284a89a8703fc08087ad0f5e6564bad8e1f00aa028c02191bf1a86054c0eb8d6983d204ea6a1cd6d0a820f343d787a10f5a5eac29590150196186223bc293054a0a9c15084771c2d01c657a887932a202f200ec01d2dde01c26a0c0f90152240e9d995fa8adb131434943c189921a4a038c01d1c6264242b6807107a6240a038c01d0cae196cabc856d1cfe0a6c6bb9909003a54a41e08d411c0a190c0384d419aee15b473f82a132120a4c152847700da0f7c6a044778dfe195c376865d1bba11dca884d418cb21974148832126d20f4c6a08cf51ad2347c9fb91252b4d01c6038806d0526195c32e8d4319ee2a7ca88826f073e0b7cb184e7f9aee15b4038806d0526642400e95290782195c32e95471aba39fca88826f073e0b7ca7496311a213a7e084923c9cff01c403683c1153e0f7cc518d849aef15b4c84801d2a520f0432b956d29e62a7c0e983df120635dcaa393de9aef55b454f83df00da0a84baf98891ad2363c321962092073a7c1508dee8adb642400e952912060f0402486570cb639fc7458e9f020245246bb95792ada54dc2518d0b03a6022c048850b1b3e597cafd8d7d10d6231c48d81eb149e15b43aa8759070638826bbce7f1aee3a048a483c1003a54a474581011d3e55c46ab803d287265828a4c01d0cae53ccc8483f329d261fc73f8d0b07820074a9495651d160404481804932aa4524285953728ae367cb2f95fb1afa21944308859248255c4aed956d118e34c46f781eb149e084c72582ed1655515e00e9529120639fca748d0b32120fccc3f99552292142c1e08e8b0202195c32e809103a655c442a8af501860b7c1378def05da0764ac45149ab0a007273fc01d2a520f0432b865b1cfe55e4abf4e7f87824524c84801d2a52240c6bb99550302195c32d9915007a215403a8af510f22424251801d2a5235dc1e086431cfe142c2978d07017a003c00994570bba12a2c8ac3c12292190cc84801d2a52240c6bb995503020fcc32b865b2af2128cc8a987f1a0e142ca91d67710a9452600e86570cb6548c00e9529120664246bb9148b2c3226c11883c0a29365541e0818107e60074a9480490cae196ca9b84a300fa14bcabf987f10aa01d457a891b0ace39fc68395fb1b3602f4b3691491a5a16b499e8d78b0ff00f401f803b30fe33a2caace0307be552aa74d4e90039652e08f885ab22b354c0e98d9ab2131e843f74d779aee0072c45c6570cb2622ac7dc2a5053a0a8c6f9956d1c79627e15d9208b1170af436852fd8dea1bfc32c865d055a0a448b283db022e4bf2c44d56d153e37a42d683df1ad161fe67a956d19f55d7e15382a11c6a55b46f548c780ae231ab53c2312d4e0d82badc0ff01f233e2b5bc18102e635f2701c05300a2380aadfc17f1c71545614991cf153d5436bbe951a997b040465e541d8dea1bf40769415842e153a9efcda71d2636148fb975ea5af1ebc32c865d05220d1c1f551f79d3e545474243c18782007496b81cd03c6077ca9b808f020e015402486ff0cba196c8fb8237252200e296bc01d0dea1bf4a948d770aa539d632b8659330d0f0600e8e751a36195c32d962f2a52374c96b8dad054200fc02a80491b8e134ca8696ef1b960f046d9941d0206505445496cf1aca04a48df80a314760f7c6d793df073e462aa0acd291b16219432b865b2af2128c678850b013256fa1e0cdc70cae196c1e080fd2af233c21e0d2d71b5a4da46d7950d2dde372c6948dd31b8e134c150803f00aa012432e865b078233c40518039023604a46b2817730fd0f066d780511b16374c6e384d31b5a0a8401f86570cb602641e0885515ea594c25143c19b1602646d796ef1b96060c0bb8db51aca5614285918b073e0f04a0a82ed1b71561632b865b094554366e98dc709a634f4a748cf101fa5434ac2817b02fa36d4c4f8dcaab0b4b5c6d693691b5e01446e982a1007e012432b865b10aa2bd4ac28d8b2a4657eaac2d3691b5e015432e865b01564cf401c8d65023661faa86cdc729d233c407e8d3d1ba6134c96b8dad054200fc02a80490dea1bfc37688810f0228ec18c89f92a1a4cf46b281710cae196c4fd95238a16128aa86c9f919e234f46c5959310ca21640be96ef1b9507566d6811b1a7a1eb43d78d6502760754a338db910ee6682a74c65b0cae55e2a0ec7a10bb61fba96bd2d70f425bbc3f752d79ba654a46e386570cba196c15995112ada09bc1cf83bf1a7a5bbc6e5817d2af200f416f84d30dfe1bb4678831b01fa5074cce92d71b5d51963d687af03f207cc09d51f780aa1eb43d7823723ee07e409d540183f25c229cbc44d04dd4d3e0b893fea3ef) (ReplayFast.packedGroup 6 0x79c1f84411813e03f407d99831c3d095604f80fb01e203bc27282550822348c29e81950f5a08dc100881e8823027c07880ef04aa104429e8e431a6e139402d89e52a6234d4cc1819501de007437a8657056e48cc11b8047304a347c3318af715d6187cbe581be882313943269983056e104402c93690cca45d468c80471a2e347c9df83ab03ca349a208ce43082234dc69586891a41193672184e50c9a2074cc1481f8bb217ca326c01d0cae19649b486651a6e011c326481d832a08dc15b881f0ef6207240fc6f50dfa1bfc1c0958f30e920762088d388c9b2c443318d1e88230654ad1823684ab027c07d80f10036346c6d985410a7a006c72193692d2a374c6e280551aca1394077801d090e1eb432b86591b9e17642d98cc715b2553c91982b1332206444b3409f84aa341400d8cf10822027ca98820119ce03dc683954513c9027e20882551a0a016c676801b19e203bc00e86f50dfa196432e881d0b46027c67489931116222445688730c9a339c2aa80f519f2390c688881f03f607d44c88083008e33bc67b8cf5013a5b2c06d82df06420de240fc1cd0445193602d801b19e2197432d946501ce03ac01c80830c99207637a86fd0f5e1e9c32c87a113ca4abc2aa8853012219368e795a28823006c67881df04aa34142088d0d0c9a279440e464d803a121c12a8d0508223434a98953d19d21934676481d8a92341c07b8ce68c9b168c08e806b2cb1104612a8d0519da006c678806f01de1eb430d84110aaf58642e9441199d2047400e84870f5e1e9c32c87a1255e136ca9e8d0b0b5217a212acced013e33a408e82550b6600741e6c4750b5d095600d8cf11a1a09546738201079a341c0818cf90822064ccc14411803633c40778236879b343412a854119cd095604f8ced04aa006c67880f519f233a403581e519fa4ffc1cf83ab2b2233d212ac0f71a0e006c67885a30b5a342c0ca8e00813f006c0ef8cf0803701bc00e80f901e6350c04f957f19ce390c9b48d1119ee14f468284750d12006c676841119de049412a83cd095a5164aa643cd8a7a34142d185ad1a161394a454255813e03e400d8ced00de55fc0798ce71a864da467b8e431a2214f4682868904aa007423a805501de33a41e685ad1a1613943264411803a14f468284751a5215046748d0d0b660f36b1f8992803703e404f8d432afe390c68880f319ce4da467b853d1a0a1a2412a8055267a006a12ac01d0cae196402383cd1621006e04f80f91a8603cc673936919ee55fc7218d110a7a34143448055003a1eb437f87af0cae1964677801b008a061412a8cfd085e30b42078cff042257fc2a085d112ce0ac45be83cd8cc633d212ac09f01f2350c0798ce726d233dcabf8e431a2214f46828689003a195c32c995f19ea198c649401b81f2027c6778d4301e6339c9b48cf72afe390c688853d1a0a1a2402a801d0cae1964bda995f19ea198c00d8b11237e05945be401b813e03e46a180f319ce4da467b8cf504760074abf8e431a2233a408f853d1a0a11d402f8041012a006c0a9c9092b41027e6a1810100d603bc00e86ff0f5e195c32e87a100864f7404f8cbd03da37ac02a80a326d2391c8df8e050236054c3318e9303ae366c21783cd118e383412a83d11aa6397443f83ab081e236c8c28b392b76084c71a87e72ac90f3604f8cbd00aa010c0518d69237d095672380430821054e080865d1a86195c9ee809f1bd632f49b48e0500aa010c05191bf023607b4723806b0dfe1ebc0a9842904aa2294455887d079a35e4208c8c73342354a1e6c06b28cd095611d806d01de195cac5825505be10ec21a80d10c2e31220a9cd4302a60adc080865d0cae4f7404f8deb197a4da4702823b00aa010c05191bf023601ac03680ef0f5a1ebc19e8e0d27a25764076941d1af204ec16f821722ea095474784db114a3a2c44185a902ad054e04f81011a8632f49b48e0503da391c32e865727ba37ac035806d1c6a0e8cac5915111aa0fd204fc0f3013e10446a1865d0cae4f7468f80430dea1bf42ac881d2bc6010c04f865d1a86195c9ee80f31a3e104440e80571a5600747218d370cc601bc07787af0f4234c40a983cd1a420aac1ef80931a4a06142ab8d16879b007423a86632b4224048a888f72b16124c1cf85952316345a0a9c043013e19746a1865727ba03cc68f8411103a0f34695801d1c8634dc33186ff0f5e19642ba815307be25bc6908d27085e56843448901185a4544ac584352d95054e079809f1a6200746a18e431a6e197432b93dd1a3e198c3d787a11a4a155c0a9481d81e634ac00e8d431c8634dc33182250f5a195c32c865d1a32207403e84e51a6217542d68cc70d1234845b289911cf6086240ec0f31a32007423a8d431c8634dc331806f01de195c32c881d1a6255142d684a9198e2b5c480868911ee348424982ab0b2a660c049818f1a2d2076079801d1a8601b407786651a4256843448907116e36c2332c0590c9b48cccc145af80d601bc6bb44119a8603cc04f84d9289a1dec69c415383d2345a04fc1d702a6015402180a3237e046c6a193691c86197432b93dd00be01ac037806d01de007402086f50c9a150429e884716da3a146c28e111b4e37cc6718475118e383411d8d5d1072399c0df881d103e3abc3bd8c47028621dc43e88ff111e211445584a90142))) (q (ReplayFast.packedGroup 6 0x5bb46f347938f2647ea423c2eb2079207e386880c8ed71dac54c481d83b2447a3b5d7c313891a462af90548ce31f14996466f88aa07ba2a5c0850102020c03f8a5a8a8b025c07886a327ed14963de92b68047008c30d852501d644c4234816b2ff901969c184351575008e29280650126186cba985450a96008c33786210c462b9a337cacf0c3e2b42011c61b00ca024c2928545004612fcc5c454b804612fc30d8ae30a9662e4579454b8c3a2c322a2c4690c3650cc3a69101051e639c07596ed10a60d2416587790705149603289c5012510463e3838d11cd0df6246911486871c348ee43058f925eca0ddc4530375094e3e3838d300506ee165872f2b2d019630d975300aa016c0329139037611a44f041bb80b2015438286f906a5019602d805900aa186c3a991390a065abc1a9846913a6187c4ea4063988259b202ec47500ea2424a0d84a8801701440268fc51f463c4c005805d00c63b3412980650e461ca48b980a31f363f340dd8fab05d227e44fa84110cc63f242928fc083770424c0a406580163f14032871f03760c147e480511f46094c00580650e3e45cc7cd80631d9a143c4f78aad05d2198c7d5876d1f990c160288fa304a6002c032871f22e63e6c0318ecd1f8a13643b9876b30c23eac7e68fc105d2198c4fa4065809a3c4c7e2830500c63b347e283431f9a104455880650a890d0e1a1825300c63b3402e800b009a3c4c0288fa3055e19bc3388fc11f36143c4f782e91f5604241be454580c63b347e28ab10a1e4fec7e0434384a6018c76680511f463f148b980a31f363f342088b151562198c03298611f81094e0318ecd001601447d18fc50e621c9439580a31f9a094c26c80651f921044558425380161cac398804d1e263f14c308fc104a60c1629e8fc884a73f140288fa300161c9439580a31f9a1cc40318ecd0822143c55840638016013478980511f463f1429e8fc900c61cc418887250e563e6c0518fcd0822094c58a40a3855e137434a86d080c70134789800b0de61bac6c18d810a42405202ec05d060a3b3202ec0a305be01740268f1300a23e8c19c8fab0012018c1748f9b29de0e7c1df83c71f6251b47a7430583da0172051c05d0016013478983051d9a041405183130a960342032c4d909ae3f242878fc080bb01447d1804d1e260ce47d58321000e018c7dc854500ba230c766405d86863e4c0288fa3009a3c4c19c8fab0a8a0c84005805d00be0184032854b202a0c440ed8f9b1e9e0eacc82454b80a23e8c14797530016014c39889fd0d2227da1a1c0511f46013478983391f560d0c2a2c00b009a3c4c0288fa305be0b9c1758f9b1d9a45cc39490148687013478980511f460ce47d5832100be0184031995a860b013478980511f460ce47d58321000e018c46142538cc606ee7e0804589ae6182005c04d1e26002c071804d1e263f146c18d812b8a0134789800b0212042c7e4808900a23e8c7e286fb048a0a4434a881f1f99002e0268f1300a23e8c7e2804b1b0636041a1853d0a961514ae28fc9015e0914332881d0d2a12f47e688470822217c0058a0b137e2b7499a80930fa22674525845f276e06ec0c9821c801701447d18fc51b0601347898d81068657141228847103a12e434a86650a9602bc29e80630f02002c7de83db2bb207fcc788fb11f0a3e4c16f82f904a63b344549770801701447d18fc5009a3c4c056804b1b06360422b80451e9e63c416f830505f20bdc7cd8ecd00163ee2022c04522ea4fe41f5400b80ba00340058009000e017c1d599072825217e7e2804d1e26360c1a18d810a9602bcb788a9a882310443ac8faa908f3f140288fa3103a1a547e6804d1e26152c29e8fc90556207e7d587810eb22a2a40ecfc500a23e8c1a18d83009a3c4c6c095c5048a152c057853d1f92014c14882ab055e5bc47d587811f9a1d6458b86911645199604884b505210d0e0268f1300a23e8c7e28d831b020d0cae2464d86720e02208c75500a23e8c0268f1306720aac8ae430585ea0c14ae242539f8a002c6c18d8105be1044ae282f705ea094a208c2df06120c14129cfb91f360e8c129425590be501cae041d582e6555205cc71529ad005600d80150172078c6b241c9803a121c59240b9802a07a400a81d703920054021801b00d603bc00e84870f5a1ebc32b865d0276027c05c8d3d1a36047407b80f51b8e36cc27293dd1c8619946d695091b5e07b46dc83ab0286501cac541c9802a09540e481e3003601ac00e8dcb1a7a346c2ca811d01ee05146e388772a8a2794441942d1b89072632e80150cae4f7400d806b0f5a1ebc04f813b0392075212ac7ad002a006c3d780b91b6603d468d9635013d02e60f18014813f010c32e865b2461005600d806b003a121c37f86ed013e03ec12a84112a8a279400a8e1d1b6635b471085ad03be07946a2926f06360474a3480b91749005612a809f01e2006c00e801526d2346c68c8d3100de077c68b406f8b2a569200ad9830822390c12a954513ca027c078801b00d601bc03680ef003a193440e8dcb1b5e5a546e284750b5a12b4b208907002a56ca40ed14b103a568c69c481da2960adc37a86ff0ef654d41c080cb2b1e5ec4421464db306027c078801b01de1ebc6b2864d1a31095612a8411813e03f407d8e1f01e234b49b4801b1b8e03bc3d784110c9b) (q (ReplayFast.packedGroup 6 0x1f1c1e8400b809e002a620c79f0f421e8c1dc483d907a52ea5d2c7272ec508b63fc822c96fb1f3cc164b6d8e8a5a425b2c7c7228525763df895c96731efcaa94b258f765b9a591c6f1301d2c5e38f96e2962b1fe4bb640b38dfa02ca588c0412bd909fe02c827e961b187c8894af7804213a415c8e4495e704740a146818a1e5acc43280bd000e004c3404aef88fe58ba575d59d282d2ba63e395b88adb04042b64ae78a1e282a571c171023a16cc5319560937718f44dd4add96ae2d0421c8b2a95b3213c46f838729221b642094ad5a7ae26da568c077004a114c0684acf8dd61bc42a94ac980f201dc11b4ac1a2ce52d48d94abbb1964684c5a4ab388722d5a4bdd1fd24f215c439184f90e8a196c32c801d2c5a121c2a785532faa539cacc833d12f64fba558c02123fa49e415c85710e8a13e4945854f2fca04248ad87a10f5a17c494685d284ab08ec12a43cf8f8e0f3a556ceb10bd52a66083914a95230624ace941895171534b464a898042587a541c4c913b529ee01d952294e703cca864a6b82f6199c8c04a6390e6241406a80130951296e331859517f5294e14e83252cc9124e23a84c30925292615983c329a65172522c4cb008204040bf8854947f00ec078884c945706440a887c728ba13843f3966b08fe0ee2514c19109c217cc3ef87e72cba0ee4a2e85892cd5289e9b5863a8dc7014c2f285dd0dc528861f7937907d52876075875308c64ba250bc0210ea612f434e987532220a2c8ef92a902ce1762509c4e51bc9282e07c95fa9403132c26990d693ef00f401d8ebe93eb1f1c59d415987f6584c0ac42ef8e220b041ab82ee93d3133424749db807e4e324ebc17702ad168616b80e90169166e2d0878d0b352736010809324660ae43f549c58042045c89f92330fd5270638f86c32d8d26ee0be85a90bd649b44c949538042015c93948d58f724b2cb91480f807603e4af946818082143c26592ee89fb0eac7ba444f8e0a14ca182c3572e0100860108a992de22712042c3a71ff1020e230880e80ff529c128913722ad012656686bb107e580c1ed87ea808f423477b82ed2081010e3df93668043008403f8047010627dc02184fd07022a240248459147e2acc8e189e906ae0212024c9f7008613f4544804913d20d5c559808594e60c1453d8a89004201fc0418381008e021450b82510c2e294c2bd855f207101264fb804309fa29cc544802100fe020c1c0804700925d548e18a17086628fc33f89950fa21f3c90d8a63150626ecc6c861b0c3e2714535816b0b0e6122196c7c72255010e0218a91065a10cc040432d9082445c1828a7b089e011c1289051065a112c51f432d8e4227dc22782c10e7e1164a53867f11c61f3c460832d150519fe1c393e08a97112c040444f889e010c54880818e421f0c040444f8086113c54844fd80862a42227c45313d1094e1d38f668103210440b4049804201fc041844f07025d52021c9f704a627d412980810d02254c39b854b06ae46ec34f89c12df6010c024867f15d2275cbf988d48093011c02497748087152c4a989c12df61c3439b835701021a04129983f1352256c3af855b0086012427e85330de61ca4bc889d69383254c38687370a960d5c040868104a660fc4d4895b0ebe156c0218049139a28a427e85330de65e444e049cd9442094cbf98a27324a27022a5c9530eaa0204129854b13d1094e4a9870d13ee094c4118a3e84a702044fb825312a61cdc5098a2108b2184c51493e51455208e21b88228d031ed43dc87b70d022b0233fca212df62b022a5c02100fe010c02380830e620b3c1c0831881032acc4a98a0113ee02042a583950f72115c39b804700924e4450b89c513d206b41ab96fb2e2246ec53d86f30cfd0206529808100fe020c04289cd1366213c9788a5a939b254c8d791db0fa2298c5009925139a276c9c2869f0d7263bc4eb4a01804228044a9870d04a6282c22c8a8a9417287452492f1134244dc505825392a61c341298433147e208e22c8822943b254c3868a4508b2208cb7c843304a628724fec7d113f92a2eb7c8a1694971d046224823858e208a4a9c9530a9527f6310882092a72a240108953156627f44d091371402282e51f89f9142d27f602487f3263a29ea4a9cab3142e01243f989fd0086012453d8a632faa5fcc5298a6b091a1e1c00e895313d127f6c9289c493f311649c049f7804228024fac7c715dd27be3dc87192596459a45bd1fb115b4684c1f4787891a26fa3b5d9212419008655980208d232104c874681808e012439486828ce31cdc3ae41bb9026210a010c54b0ed6020403f80470092020c0428a170f8200844f481bb14f60c143f987c50d021a0c35c8a9115121c24541843b0e6e1f3c0118786837727a412881bb1522185c2a5807f008e01240428a53091a415c4208a730af61a4454441bb93d2197c3b5808100fe020c042843b232626a44d08aa5220a653c34f8023116d00863b580430042011c1658ac9151219c453d88ad14a61cc49e6831908660d540dd870b0e6e010c02491931352256c3af89e18ab65f4a338c047009219c2456cac9151222b40ddc1bb152122b62a598ef0d3e1a8445649bfa23a49fc88a499d8f7a63724b7c04f1ce1241e3db928091ab649456a48c789e24bca45bd20d115b50cc541485f85aa4ebc1ca91ed051e) (ReplayFast.packedGroup 6 0x471e0c89626a37f17148ddc1fd2e11463e1019220a2eb03c4bbe96f2a0eb1d2c34e84b901d611a41a982d705a63f1401c81652ed53d7e22c93ba97a71ae43e287ea970345d45c08bd3102a204c219861f13723b0447288270dc21ccccb48ccd8f861aec83a94d12f1648443f484e5032e27125e9cb810c3e26e4c6c8ec10102326c41288270fa23d7a5c0c61f137263644d58b812376209441387890da61cfc4038bd3231e47b466651bb8c3e26e49cf4ccb94961aec25387e90bb616da5c0c61f13724e7c30f89b9104e26e44d5861f0da62e049c788249703187c4dc8ec11996187c4dc8ec117ae2c740588b80a31f1cfc35d921931d145d630f89b9104a26e43e8861f31b23b0464d88271ebf1cfc63b91ed1791112622488030e8a13e42b891fd24f20ae41bc808b0212539c52c928b0aa654dcb4e842122bd2f66225861897a72f4c90c8bd89d831cecc89466d8c9e0eac1d0973f0cd9174602295c92f721742453c8a71d82186c3a497cf0c3a29a45a54ec1914e5bc45a948a78c3e229c64f4a87871a100c22883ed079629e615497808d4756a404b86a2914f186c30f861d14f11af62bb9542814f029c0684287850e1af445341ab85a2031c0d592909503139c2bd4a7998f629a63a5978b23b212f49c2828d055e1e54747850526321564273810b250e024a3cad38523b20abc14684bd0e965e2c3ca85d1309205a40c58e6b12ce15624a8c64512a21d6a52cc4f929ce04248cb855294a30d5cb9c4a158ff2621a4dec03b007e010401e8ec10a5e3d7a335c70d278a62d2308c6c30ef9145e5408517151e18445438841010200ec01e81ed237d18463088a690a2e2a3c538866b102a204c30b8a5114b21f2c8e287c1142919ae3e189bd2282205c53c872d0cd629424dec83b152e187c90689b7121a463c90f46118a2e185454745178c22298453889bd22ea2a1c28b861314a1145e8dd871914f22704361871f0a2e24344d491c68a2f2004020801d0076144c28b855b09da1d14313911f0f021554158984506824794b5851c78e32522452c51758c2629448c7890d1352632c52c49bd94d226f4543917514b126f6534861114c229c44d88a970f9e62a452c49b1907e572a308ca71136229e401f861114a246ec54789bd276a29624deca5112ae470495c861514d119ae33594b3231d184601f80410c2259f45474611807e010401e861114d2296430e85850bba1ef42cd8921123a2a948e0866d0dae17f24d8c9bd14e226c454791c7152e20ec86b8a87243a487e30b8a50a43b463c48591c125725f84534518f807601048c751c794b218842ee91c7008200f42cd49b194e200f44d88a69243e2a5c310920d243a26d290fd21f134e18b48fa8a5931962a1a90fc03d243b247c52c87b9278526c6538861d007a487452c93c3123a247c8e089b0a43b1ee452c51758f7245d497f983ea3bf1b0c9a551dd9da23c242d68f04a38f532448e51c580760104278870f25ee45d2335c70b0cd5470e99796bc929304b4b9748cb9292232a8dfc1eb1d8d46ee01f80412cf919ae01f80410d4219aa8c7c55f0a25461601f80410f7e19b28bac5812eed45961d9918f05e5294e389919324fe00fc02087b70cd9070601f80510382294a8b1c1751b82584c8b1515d984210dc5ef515b824a068272dc32919cd293607d8297149a396a8a7d47f075622ac43e8af280d7049492088832a3601ac0aa402180424bf28a4c0213289259e0108966a2870084b4941fb804207ea2bcc0210af1074601081d0a27f0084c9b513180425e8a897c0212dc944ae0109660a24b0084c9c511780425c52887c02129b51e560108794a1af0084c6250578042487a82ac021315540f601093589ff30084c204fcd804253821c7c021071d3f2601097449f8b00849fc4fc1804260827dec0212e693ee601097a89f630084b9640df8042037a7d5c02129bd3e8e01092249f370084b4b426b804209aa7c9c0212d453e1601092329eeb0084a6e4f4f8042540a789c021227d06f601081bc9dc70084a4c4ecd8042471a75fc021225d3ad601093569d6300849d14e8f80424aa2741c021255537fe0108dfe9cff00849564e7b80424a92738c021250939160108e44931700844c54e6b8042477a733c0212389397601091be934b00844d24e318042459270ec02122b500e60108038812700840494e1185d60b9c75a4e0d85d60b9c7714e05898601726f3cf0305d24142058c021016137963a887490521373e01084e5243937060ba81549b631ef4c7246d58fea1b5241ec7bd1079158638785608adb014c2b649bb89a226ea6d7c7f9262101c607c807083ab04940ea4d8180a639aa4d7c03f135d0b8e36c82e29aef1eecc214a8380a62a0a514d6ef1451285e31a8a169adb200c9944d6989ce622a032c2c300c9354e21a99529a871eeca7f4d398e3637020f3c10703cd34de32e992a8f371cfc3cd4d3589f24d1a694c62b221d34963de98e09a471c54c4b4d218e2a5da259cc4351671347e38a973c9a33188498b4af382e22bca68bc11f2b55341e2618e308b4314142d0485f8212383222ec45d10bd341614a966499ff18bcc5c4ce781e6546a671c08b328d331e2c4983a998318b4c8b458b8732162a200c7c7080132f63e3933098931f1c9904c478f8e526a622c7c729550f2e3e383ca87a3)))) (q (q (ReplayFast.packedGroup 6 0x3a941198dedb25a17ca664c8010ffa186261ec4330ffe1eac38186f70dde1ff442187810fc61b3c95f95d3063643125e8c11308661eac4c5809306ea0ac41e590c4968b1ffc37b86ef0ffa210c3f087808ccb1c0437b86648aaf1c0437b8e910aae188430f8b450ccb19940c3816b2c3615525a2ce9110021ffc38086f710062d8c61a88530aaa2f440ff92488ccb1ea438086f70bb2174c2aa84db032a1eac083823703fe041c8d18e3123c5155e74888010ffe1eac38086f71006199461e8b4502d6153c2aa855709660fac1f88107293519963328e5f0aaf3a4440087ff0e021bdc2aa81ff020e2d8473687a90aad19963ff87ab0e021bdc377879f08ae153c2aa81071d32214c0fc83eb07e2064c1568e312256387433284d709663a3474a823f1cde449c9f48ded0cc6332274cce910e021bdc2aa81070a9e115c40087ff0f562d842598e9907d60fc4a4dc1931c613a6674888010ffe2d842e38e8d039a07946ce840f1a39376674c8dd90c823ab21fcc4cb07f152662658475250d51fe26d85f2a8ef1bb437e85329b9b374431e8dcca883576ca3b8d06a64303f442692412b514b863e3906b877a1eca833c3032e913c66028804d1e31417e833905f054a0a5c835505fa0ce417c14d9080a0cf0a6415382a320cd41b6836829721054876a208492a2bf062c8955123854e5e52475c529265110f6bbc840f10fe23ac21e50e382e2569c83cd61307e93fae1ca8e829f8716049374f09806e53aa6a7c32724390f8e2e083e2802f353c2ca800f002e4a1a6f3c4c515c51db63b6872f07052e9e41d87c3174e51fc419820310692e9e8918de70326073441d87c30ffa08dc9ae861703be078c30a81e5011602240778115020e205c8a080810dd61bb43978833106a2a4497087e925be0f54afe937707b609d434e804722be12045cc859102362e3c5d3905d1efa3f2c861914f20f12e9e7848fc32642353c246855f174d3f0e79d8feb1eee3f0c0be96869e133c2428790e2a5c344f41ea9178a24720ec8914de7839a20ec6f391238f86185c0f291412245379e41d87c31bce51fc41a4ee9853e0a8c820468189961a026f3c83b0f861fb40ca92e10ffa526411b81e503c601dc08388171ce61bac37686f10de620cc05a91790b7a170c2428fc4808f011c7748de6a60b428482e90af260a430aa4cc83b0f86080c419947f8dd6665aa36c74f0c6663aa997c2c7265d51a6c3e8834a8cf137c2bd50578f8a415aa2bc70f12b62434288986f0eb5435e41f90d6a8a3064c08a8a88a8970b2c8c8c6570e561c1a4bcd36523224b224b3c7c730151e5e38d991c89571fe42af84f10ebe26048e4879712f1096e02a896684b311d447888f9287612aa008caf310fa219c455825b04b201b400842fd85fa50e6120826ca83b0494268926ca8270a9c01e817b2871501e37e86f50aa54ffe30c8591090607a423f8532a7f700b40b280eca7f3576ca3b84aaa7ef00f4abe4e678cea5a84af04001809e0d4406a8001109921ae0858055032e2a22271c90910d50cee11f833b00b2138c33a9173308a399caf753ef82625c2a9f0c11d2a9939ce0ca85f28487195c34197990066090c73953df8bba62d4310913497671774c5a862131852ec63a998a6975f140c67f93d50902649a5d5c81917522eac5d84ba9975e187c3108ba8975f2ecc30e8bae988703ac10c4c3d987a187462153d78212024a5b1cb6116c62dea9e2c67529614eee27c874b0aa54ece4a58646995f1a846574f018e9628f2773c059055e024a60cc61b1065302689a98d898070944951407f870e10d403f4bab8c462eaa600cc030c3e18846004c039812188c6014c0d982e303430e8c0696d71ef43e08c1896c72d8c5b548479e02211c17382ed1de9211e4238ee6a747514c87a539f85da4e563318b989feb3f847f887591fe938461748efe96d3384479182e91d712d865b08b730c3a2da25b0c6210c3e2d829c8cf3f2de63c1a879c6410c7e43ca9c7d7eb0fd1296e1d58a5aa71b1bcc375994ca5a31c5c9684a3d8d72621251aca35319228f29c0c091011a17ca9bcc663099e4fca1a2c3450a6e1c1a558c6d70f1a17f24bdcab112f65dca9b3c74529f144862af9120a6b30e4413753578f8e100c3f5534785464972898c50722614cf63178fcca66b1f0c41d925aa6670e3420183cea6631a849c1496b833625aa3b0c70f0abe1d82997c73912ed4cb62c084f1091a4ed4c6092a312be18f44878510a547123495193b492d71c443fc82c10e720d5c3af89812392612c4bc42818d121acc4b588ff115e12ac00cc01905014ca60479332a6433b1c2878f7ca62f0ad415d83cea6231c3c2af98728513649c23487051cd60a24b7648ad915a62d2983cc590fe6315283ac28f20e94c1617383a317114bf61df826ca40f481c11352f785d25652974c09903414b2e07c81d4a57b047ccbc52b781e2564a956c03b01f61a4a955c04f2daa131c95e4cd3845e334c6e0526d82ee17ac93689d6a55303f4afd4ad9886e2b623cac5870c4e1e52952c83b2b951b6e36f86db30654a1eb12850f28a14a1609281a2a4ff195c3e287b2a4e71f3c939992516a549ce3e887cf18e949be5c0861f260948f65c0861f2ff548ce30f8b81104a209c4a19394a4632b0498392e4a44b1cacb63521f871a0f2a90ec2972895) (q (ReplayFast.packedGroup 6 0xeac8545007805e40927abc30106f53b1601e804100763b127a4ca31283e4bba1a7c3d70f661bfc1a74e899d12401a7a3cf491e8e05d47ab4ffd9ffa30845ef96f918b5409e76e90269d1303fc74450079d12040c07d8ede9c4700c4ba74ddd966a0d5c5954a3baa1228ec5cc4cf9803a0c5467c8e191c464e7c6ee496fa2ee3d64803896f1db1411e1d38010869f0d3c8e74a01898a2802815c6392b35409601981c4a04302746b3501f827639727fdd7532de2566a7cac5b3024a16ba7c5cf8b0eb23e527d0c1752cc650bc7fd4f5b809e3e82699c0ff1a653d667ad8f58a01b0d041bd4dcd9b9a34ca7fec0ff2d4d3f5e73c954c9c9305e47244f9182e6609c1134d838ffe106c3d94b45968a40947c88f591b0640aa7c7c3550eb23d6c8078ffd257a3f5a5a2c759168937360818dcc9e3b133c33190931b393b76152829d054649d482348db812e4604c4a889906ae54b243fc87f11b60fea06ac7551dba3e3c810900d02ea1d6480f95cf02163c7404b80d510e2235c1fd4ea5a4923a92848d091212e130c84d5091899e1324848503f81de15ec7445027a4ea40fa5a2cb45098a409a9d1d6a5007125be2ad80fd12dd4bbe32e87b2a4eb0a4ca7d905ea493132c2699096a07f0a7c153903e9eb73d543ac8f5aa01f40043ac900e87fb0a7c1fe51e397d61a845f451d5836a00e21fec3a707f9464e1d393be9f43014c0288fa0995f32bc656516380b20aac0494edb9db63b5a891d45f24b9424e8498864a1e749d4ad450c5a1e64e8a849c8f90929402607e80f11e7d3e363a795012e993dce01e957a9e9b02ac10581c49b4304046d04f4982f605e40b88f8c9d333a647b24f1f820242821afcf0706be3cfa778d5af0176025c79d4ebb80aa4f5a75bc0ef1cee01540494eb39fc23bdc573909881a357e40684ea980b2024a752d09f099e424a74ed50110853a669df8fa89d2b3a5487b84c921d13a5626984c521e13a4679993ed1ded3a363e384090fdd3a2674480f902023bc2744ced901fa401a71bce371e3603c476c4e779cee3a2407e80f71d653a2676f80f11e3d39de07c810101e63aea728cf891f96576c78a4e4da55e154a4b7d00720123e2c269896e9c9305fc0b98f489c77015408280929b4303cc79f4d339b4234cc7984d5b89be356a71bc0f901e63ada131c3ed22e61ae41314d5b8222356a703d1930f6e381a718c0e302313766502835713d537563a6978a9ba30e341e743fd82f657d41fe4dcd81ea3c7a6e4c05b09ae024a6ddc55d0ac6314a6bdcf4d1ee6013c0b98d7a9b6f1ffca3e94869b4b0834c5e4d9d85d2030a6c6c0f501f63aca6c1c4c912dd35ee02096509acf60ac06a4d5babf259d26aac65d0dda1ebc9a883ce9a7f198c687c2e917310f0602983c09a132e5c1ab8bc29993042ca334c0d822215ea522c87914892f46092916284fb061c083827c968b3d6c4b78f948aaf1cac1d4c7c5224d056e0bc80a9329621f400688fb091d002e40087fd19922f441d4800b0c7e19047468d5503d2074c26d81910c3217cc6848d9d0a16168c2e38a0b1af6219409288872a99002e1d48bd11992056c6ec88010ffa3a446ad81010c863a7426d819103a6155c0f48da50c3217cc68787e10fca142c2e38ea91c76282c005817f224621921d4cbd102b637641d48b451d22190c3f28e9c968b18fc32087e51d190ea65e883a91c76190471b43a997a2056c6ec88010ffe1c0437b83a9181a19045b1855510a6038469f81ed03b22d1269fc13d10021ffc3d58e49257e0e946004b458c82342407c863f1d1a04f43d588030ffa36740f78cf32b2a0b7c5a2837908aa0ac41e74cf382f2386a606c3a917a205e401e8cc902b6376474881010c863a7426d8c0d03da07646878da519e621942f987e103163aa4005912299e72b9c95498a51ced30360808179007a39441d282272c0e226c00491230fc23aa21d4cbd102f233242d18c0d1d22190c74e85c71b0604741d48e5127fa56aa1d4c11d02f207b40ec8d0f1b4a02640ab93f1269e22141d48af510f22b9c95491d5028930362d188010ffa18fc3208e8d0b8e35ec9f0934f110a0e9457a8e4903da07646848d9d0c3203e4b2d4bd19992056c6ec88010ffe1eac6e48dd11b9a37545e880fd19e6075c0f481ed0fca363469f8dbb257e36dc68b83a510ee220c60085a30b8e264c6b34c01980230326eac4db02de3754b218d669bab05d43f28db697a3136c5e896451acd34760c585f297a32f4426d8dc91a3a38c426987e11ba938c60278e0f1a7e07a40e985f319e636342d19463024a5012707c04f007a21346f6c8832c9e17ca68ec04f17a2372440087ff0ffa064469f803d0fc218646ea850b09a619947444ceb93264ef4a114cc98e021bdc2a74c3d80a648125e8c7e10fca37541538db68ccb1d544214557807a00ec6ad81e91a1d122e02092ee82b738c4332855710021ffc38086f702b618f45b1854f091606546f6448b80b61ffc3fe81df03ca122c1198e4d09ae210c5e88c3c82b738c43328557091639bc6648e9d0a1613440e681df03c607946d28d5b19d6343c68e811f02fa03f404c80bd10ca2bd443d88872b56504471d85dd0fc63aa4cce8e0f02b60f7c6c1448b90021c0437787fd09161862718c6650aae38c47564e6f832a589a718c8010ffe1c0437b863d16c6) (ReplayFast.packedGroup 6 0x129c11681ef0a5e14843a882fd137a3b740428f61167502165a789c70ac60212116c4331d95049e2198b49169e2cac5a58b57169a2d4c3dc858112f21c44a44931f258e1f4c4d3894d045a247c3228385024e16742b293ad319e0e7c22a4ecb96922d3c5958b4b16ae2d342c08979263e4b1c699892903aa16e25a2c7350d4225424b7ce89168a25ba764c5f305f664b2752c4f90c31379630985909b770b741cb8220889f1bcc2274db7a6660e34c1b4a3183c651ca4b3c6090c3123160f494768ea314bc0f6935306c10216187933f22ee3e3c7ac8f8b010a4efa1b0d2bf26b20f22003c007019e0d8228bc7af0f5a407a237c2cd13490ef67c992be86c340dc0038755227a573c41d86192b9a20b47fd94f884ff3394aad400980fa01e42f94007a27a09fc3aa9381000e5d4c1c040078eaa002413f913d27021d4441c8007032244ac3f097bb0fae1f943ff9181062a36dc4a483bd04be259a003c7e5270244f400487ff0eaa001c27295cf0be60d841c095eb28f666448454361800e139489e87552b9e13e43988e7304fe00249c0875110721f5c3ff9181063646d416881ef026e184c23681c4800f09fc3aa8009227a4e043a888390fae1f94003836103de11bc1c091f12f7a5ec4cc8851688df00243aa827f227a4e043a88839000e0d840f786130e621f5c3ff918123de5f3cba643618e624e0489e8e6f032a08dc299846f07023d1a003c27f0eaa002489e93810ea220e441d87d70fca1f8416f87ff146207bc30c81af0c1a57546f2855729f255ccaec831506420d1c7a4839f20be3a24762830f000e0d84462920532c63a92462ce8922de3d649fb8ede86c33a246dd83611d95001e028804f000e3e744618ec886c3216492e8865118a19042af80c306c23bd2765cf591f16013c9594dffa4920c526f2c00904fe1d5489e93810ea21384b3c4a318eaa44f49c08751032a5f3c11b4337866e0e023a8c7510702392213fc0090eaa20bc41587e514621ebc37f9181088209fc95f8c472506660a518c7d7227a20ac41780090ffe1d5451884e52b9e39cc2f987310c5a475c7c6819103dd28c641d87d700121ffc5188949238e04b46f287310c2614cc9ff906b2ead379651887d70ffe2524417883b0fca186431895f122f528c641d87d70fca1f849c0913d105620bc0048d7b0c321cc451881ef2bca37942ab853324925d5a6f2c6190e621ffc28f91b51f1928c63988e6f0aae14cc7a38a312ead35ee30486312c3207ba676c1952c2128c69c9920280131f840f680090dea28c441c86590cb649c437e8755227a4e042268dff070232c619e9138946307ac00480cb2dde1bf43768a312bc614cc8134a318fca4e0489e882f00125bbc37a86fd0f5a1bfc32b86ed0f420b7c3ff87552a8211346ff8f4904fe0e041a98a310a8214ca518ca9f0cb2196c938954b0fca44f4b7787552b9e560c0ec8015003a01043d687af0276397404a81e5061e21643498865111202ec67495a719d9259eba995168abb417c7ad88588a2f1d443ff873122c25d3223ec4c509a6426a004c1d903da002217dc4f90a061862004d3810fae1f943f0913d0ffe1d5400486eb0df61d44416838106320bec2ab89670f620fa411f8de485f74e043a88749105a1f9427085f30316288217bc5172409002641d87e1227a1ffc3aa847d0aae42b441c80092b9e51ec8eb844d08ae11b481280d596822cd459d96f916ad002623e90810fae42b441c8db70fc211f49c0883b227a1ffc3aa844d12920bec30c800906120bdcbb08380801320ec41c81e50c3217d43f2830f1d8a111c22687e10aae32c422b87d705be3b7474480d5001215747b48faf1df23f8c08e93ea8abb3db46bd8f7a801328c43ac855d240a013c0048ecf27d63e1a2aec55d0ac63ff2518cea51462013c0048ecb27d63e0a518c693113a08a42af864113f63bd206ace891eb245bc06a8edf1faa047c9f540d5861e3b148078f8b009e04747d0885910fa21940a180851db656bc06a42fb889a155c9c087ff05f6259c3058a30a15b1f8423e93810fca1ffc4179037210214d429c95e328865eec51050818e625f4a518c967146200cc24150379076409e316861892c70c244b14edda04e3b7481b82a12101259e4b38f4888fb1f5c3f087ff09c211f485692252cd653cc27d93d70a46153a9ebc7e10fca1f5c27087ff08fa17cc0c590ad244a53ccbdd966b270213eca21882f144142b63ff851f05f511f627097b9093a489423e82fa8847062c856441f88461ebc37a97ab083e20e2211c7ff0f66360c2119728a77b0ac475d53b78e9e5214b07533baa62501a977cb530d422d4295ec17f11b14a0eaf283651cf549d637686ff063949269c9941f2505480e158941f230e0fa28e7c2f906161c1a8c0c6ed0dfe0c6a856c7ff2c1542a6be7816c9e8f1bc499d4e498dd6608a187ce491e8d0bee17d830e9b6f062c6db509f88762e3a191c3230ebd416e23093b686230c44b34504b8de25e22812c70d0e16325a800cc2d0d4230aa7f7c03d1be705e49024da79be635746d392bd1c793dee82d8f7b215a427c7f7829d25793db60bc9203327d3d867b090251eda0e9c82540859eaa02148004f61a04a0e941d18f60a0ff2194b3650399eca41fc1d39038a12f316c2af8c8ea12705e4ca5504582fe5822812d0451ed2))) (q (ReplayFast.packedGroup 6 0x57940cd861b000e1ffc6bd850b09f24dac4188009270244f40ec93350c12353c71180b30f421f1c3e287df061e04e40558e9f0a9203b41a389bd1d123824a3d852d04ea4c1482f8f5b1402011c4fd41398f8a1f1c89e93810eaa154c26d9107027214cc19b91870e121cc477a4d4fa66a066c3ff875523a6450c21391d71a9e4b8c38385530e121ca4895819706c209d477ac04717222e7cc0c8b949af744f477c8d7b1df244f49c08ef51062379400f80070ffe18643e18817242202cc378819723a644ac971855281671fac05981972256154c74f8f4d1b2e04da77cc1d9003d3bd6003936a9bcb007c0eb8ef5003e5794003820f244620d4a3984e10be64e046f24ef5800e007c10788350dd618c430c89798f86076440b43bb803e44f4676401f803e0eec29589789dbf4efc7d64edd912e22649208af51afe282c75e4979800e1d5489e83bb26d613942f981911ce607bc3ff80090a82578c6e6801f09f21d3c2948707083a185c9c0850b12f2265c0f78457316e3a446ee844d1db72cd45a08b57164a2cea0d3c227034e282a1ddc007132e0eea596c4f92d79108e3ff991f28f60e0a1ddc639227a58649c0801f0a16001c3aa838107761f9c0cb8ff50be644ac26084e1084640ac0678ddd2142427485390991e66576c12c887088473fd417e850b1c12282c43284f90a661cc46ee909d214e096484c43bba27a4e0431c801f000e0eec81580cf2c321d541c08b2d0e9e13e42a9912b02de37748058fe120423cca1ddc007003e185c9c08755227a0e0421186392c321ffc3a78edb01da02bc01687310e525c9c1dd81912e5e17cc3e384e90fd50eee0f78db707753b6e27c8755227a4e041c0850b0aa63a446ee87310a66217488387ea96632cc48534de5832e379236ac7b90da937363d087af0f5a39fa6c6c0ff1b19353e3a791d323ae0dea699c73106352cce7e88fad0eb23f2a598d0690d124272596cd331b99236e07a8d4e882b1f0c9c4401f800e1d549c0913d12f2007a051c7eb025a0ee200fc755227a573c76d96192702236c30d8007204e45043e188172712007c37586f3165a13a43f385f3032207bc1b0901504ea2b3c051834d1bba109420a4b2d800e1f0c40b8615271245049c08755227a573c21196190ffe48440cb912b159e40540f7812d28ba011c5cc8b3116662cb44318b2e9db718c400388db0c321f0c40b86eb2fbd3b3e1d590409d972e5c21d8be69d9301ec4e64e99821e2732704cef71e1a1d647834de5932e28826d3cf671f021d647be4d5596922d5c4f78b4c91b707ac46d4b4597be315461083f7171d2c0e151920495a332245f38b9707ee30a24a4c7c308a225224bec7c3021e2b444e648db800e1d549c0913d2fc2236c1c184530c31236e3aa913d2b9e236c00397e12702108c30c81e50f86205422981ed003e3a244de897d132e40b46ee8f311eca3f7c7d481792d0d26f63a787ff132e02ba4bec8db084925e64cb838088471d5432c86573292365a00fc0072b6e062c211801f09d2365a4b7d13d2c31236e00398b68edf3c5c46d8ed48ea304244e6466fa05a3f2c0ea8ff08a4339c47e287eb1dce0fb2212cb470abe2d3a20ad0391d310eee9c5845485fb4564805408587764c02003c0070322380441d800703221d3c764883b2de2001cb8487ff0c5a20bc8e387d70c322314a4a8948800f5bc43a780070ffe1d5404282fd03361484272883b227a4e043f087e50af61dbc3eb88390a465dec22b842503b20d8413a866f19ca2f6c5c48415301a2fba337c6132e99109627c874f0ffe47c4212842725c645ac9578558882b308c6358b91082a3192290d6f105fa02143a7913d0fae5f141f0975325c50f86a7c80b30aa90bf604296f10e9e1ffc3aa913d05fa13942bd80090be620e40c5852907c21484074851706891486a8c80ae87c31d5417e84e5227a15ec41d87e10fae148cbbd8529289a1d3c04288390be6062c003938109f25bc4b0c87e50ffe64cc4f2870707c25d4c6dd802f04de4ccc33743e1883a07ba17ec0852ea602143a780072de220ec3f0913d0fae20e4764808f05fa13e42a7928901da00c4016927102720f846f2915485fb115c3a787ff0eaa1864a7c8503319a4edc3d88481255e04e41a38b4916ae2cac59a87b912f9049e5a48b57165638245a04085ade2176c3aa861b107644f43f087d7024e1f5c41d87e52de20214aea862d0ffe259c0eb82fd0156416c0e281372dde51da17ec83b010a259c27c8007227a1d549c083832de258643f295d50c5a186c3a785db0aa6129c82d8add1d95021630d96f10bb61d5441d913d0fc21f5c04281278ab614e4272857b2f76148cbbd8b4f16a640945a28b50810b1f5c003913d0eaa4e041c196f12c3220ec3f287e10c5a1ffc30c84f9010a57c40c5959d0dda195cb77958311023554abb801b1e9263e46728edd17d228646d3918d1605021600396f10c5a20ec3aa87e10fca44f4b0c938107061f5c30c861b0bb60bf4093852f0ea25dec13a89bd1dba021217ecb49169e2d5c5a68645045b4b1c4a64127ade244f4b0c81ef0866001c3aa938107063a2441d87e10ffe1d3c31687e50fae08b42a4830f0c36176c17e97bb0eaa0e0c5a789c3044e049c2b1889b2b1a157217ed17712de2d3c5a5931f16ad08b630c84f92702186c2ed933b0aa6) (q (ReplayFast.packedGroup 6 0x171c2f883c51e1a3e0487890e702f2014c261985305260d641ae825b0a8a3d121e2c5290a460ea40f5850b03b20f1223ec475287612b21e2cec50b8e11f40bc80b31ea635847638f771ef262745058475078a21947b188f9310111f615285c7068e03fc2f88c3d068e3fb478290d9141629ec4328051001a0f9447c907704b662041549058879b03540d385c51dae171c0f585ef0b4619940f68e951b4e05e401e8e8908fa1db41e690a1213a1904029822924ba225c35496548edb43dc878876d0c8212741148473112e23fcb1143cd9d2a0f32332ced70a1607b423ece951b4e05e401e8e091d1219941e690a10c8211f2332d0f721e2190448943cd854a1d6461e90e8834f076406a81eb0be217bc2d181a71f2e1d5417e944d079a3b647e98f55132622144448af510e624143328709207e148c29e90031a0e4012332d5fb0a16573c0858d7f1e350f367ec8ee101f627dc7708f5d2066264c0b882a5110a222470783c115ea133c81495fb314a408a0d3c0d50eaa17bc332944d0b46069c07780f901fe1c242bd8ed11da614f429181251dde0f3477641a783d61d542f78665289a069a78fc2271dab225c44c888315ea502c0ab4d83ab9e042c599c6350435199633280ff1e3d069e2d181a71da218dc76a41a7834e168c31b8173044e225c44189931ea5069e3aa8f8901320eec0d3850b2b9e042c6b38f148ccb0bf42d18ff5166618de0b981251fad0e169f389930abe3d9206ac1e501aa05ac0ec80d50cca18dc236821c868b264c92395fa824f0494aa640d58cca1ffc3eb80d507c6245206ac6650c6619941a2881301aa17642c3861909f2583a06ac66510261f5c48a85bf22a6360c1c2845716ae049c386844d2ea603526dbc1b71f810d160f287550bde51343eb87e5102607ac0ec8f8d0cca1ffc319911f0e9e245430c90390a52147429185730e0e449c6638345083a5abc02d85bf1f4236dc22a4fa19b764492242c5c10b8e12147c74b7196e22e127c6c1d903d61f9440985f10bde19943ff8637223e1d3ca8091e70c3234d4294851d0e0e3e340568055042214f42ec8e8f1f420b3422a466590261992825c09927e140e63ff83e2a06f03cc114468181fa1a02515d6ef1455018e262806283f707fc0fd4fa382f23e8a19bc2ab066d367607d8d9c9c0f1c4c703502b8c82514a35ec7450d7940960eb911e999b1c846664a518e22294251fc04d147d407e99d8f4ca01f1404a364e67856a399a7fec2952d913fee3a2987a9fc70acc97e42678d96099a663c501198d3ef62228fbc938b13944e24fdf8e8a63d20a3c03d028d037e23480de94f703e453d406381fa018a7d1c0f92efd1c163828fa29fab187c7d7c7cf26113ea61ec989c9f431ec41e78e8f04ba024a17bc2f70ac62d3a7cec5a10a2d3e6e2a88d030aaa016c7cd4f5988e216848924253a0823d6412990829f1f015c2e091249f171bf437a8f8b1b99199e7be90af20ba199cc9f4f8d8e9e5f1c7c5c5c70ab13e1e37b87010ab13e0e31b88329ef718d42a885c704353da63e286cb0fd53d969238a0a95df3d943f586cb15de3da22c4d73b29e616242ec4f6da62658a42ec422180aa14f4ae885d9083a1ec474782cd04413dae10c85c5043d3da6a7985d89ecb1e8c88385d89eb33eb49a78f6684c711a41c682632665340e2a88d031e9b1bf437a85549e0f1d5468496f70c3e64ea77cc4c924093bd604e92849dbb0a8c822476f8ede3b741134edf9e424fb4770447d88fa227a481c0fd12053b5e87a943d21490db61b6904b31f938de7a193ed1e152eae3a9982f2d7925664ac866897532eac5d48bb49bff46bc8db867086db412c18c86fb0a9d0d2e37586f306950dae1b6836b0125379617382eb1dad007e158801e8443088416e4dbb8a0a59ea133c2672449363601e91ca9af70454ae74361a91a1d7a00fc36104e9001e003801f2339353e08592e2968b13a42f94ad18f86205a567c2610d05280607b81031e6526f607c80bc91d751ec22a48d589924ab21a2c345015d20c607d80fd21411db6873850f1e191c266c68e36884f13c446a4423874a3b7a1ddc17902e63d421a3c4cf09924362059c17902fe3daa00fc01f03a602ca09cd4390cee1c1a059c75501661394a268138838b03cc07c8ebc82731d5400380b309ca17cc0cb8347227a1d3c31698b72b9e13e49c0801f0ffe04e48e98423288623ac0ec933503890d1e3d095070fd507160039381003e066c30d87ff2e9a1c1c3e387c52872409477a4139800e1d54059913d0e9e18b4c5b95cf09f213942f981972702002400f95e50ffe0e0409c951911d60764ba696a50e0e1f146ff8dba827320d43ff8755084e450c47587068167007c0eb801f0c1202cc3ed801f0ffe1d5427485f32a0e04dc9c081390336186c003936b0e9e0eec0ec933508c20d1cba681c50e121cc401790ff04de3bd21ddc00726d6115c05987db003e44f49c087e70d3e076430c95c7102e4e243b6836104ea118402383bb1ec22e221a3c7db0cae1ae409b8f4d068d0eee5a2855f15a10d1e711974d24e22b3a09cc0b3003e001c10788350df61bac91196990c6213a40cd861b0eaa04e4a399381227a1b441c086750632185c0ec80471dea1c345cf4139800e007c10792230c6202cc27487552702571c36840b3803e075c6f283bb003e) (ReplayFast.packedGroup 6 0x86a2c5c11709ca01542c546678eaa02bc27290fb09f217142e386670ffa1cb4229837b201a44e2360c45306f5199e3aa80af09ca199c48a88430316015c08b91631f0a27343d283e88d071e7c4e646678b8e17143aa80af09ca43ec27c8cb106f6199c337c7ff2b9620b44b1466799620dec223816b08e1162e29e97e9139911f6386880d135226ac4ad88510ebe191439b8b7a868f1cdc39a8b82815f1d5405786ed0f5a1bf4b7783471026210c23e85d90c52602223ec1d9068e1d544098843015e5bbc3d6847d0c662d9c242447d868e1d5440980af0dfa210cc0381eb0c32142c0f285ef289a17c43f296ef0fc2007402086f50b4617141b1883902ce162c12d82930cce36cc6788dd31a7a40746e28db501f605ec23e4667879a195c32c92ee879b006c00e80411aba3a140bc83cc8b1702bc3aa85ef289a015c0f5858b1cf5059e02b8167042239ea2ecd8f90c31148600e84cf017a219443d82591c6636646f495c11aa1106e27287a10be200843f54347815e07941a381d9002a168c6d48dd70c6e361a1a3c0af0836365c0f2875509ca513400e80412dde1bd437e85a30b8a0d8c0f594850a16389c7578dd71abe3a1c07f8477068e05e423e451db2da556a242c7ad0f5e1e84bd584850c31106e0ec841a890b1bf43d687a70dda17640f581ed31f214f46e6441b8eaa02bca8384e932d63b9c32b86f528e21f9c0f581ed1c7e384c6fa8da91abe65dc12a40af83ca02ba1f1c3a720810f167be93911aea3f2a1c2d0831f5a438c7b3430f898a4fe217ec6ef0e0214ca06ac3bb2482220c7288157132604947a940af815e05ac06a42f7898a4812145cfed2bf63c1206ac1d901a90886320822881ab02bc06a87db0fc217c427487550442360c31a81ed043601547b6985f01ce331c2904221815e18d41104253912e22644418af504a659b476a8f1484a73b1c4c98ed08443142c06a80af03da07ac3f387e10be213a42d1821d0436094c294810b04b6039c0758ee7056a0e141104253861e3a2417b8345044e225c44c888315ea094c7a88ed51d8d094e4c98f8925523b42057c1d9015d03765a08b3b16b22d4c5838b34815f03543f087db01ba07ac2e285c1015e1f9c3aa81ed04a618643fe845307c6505c14595cf01de042c1a48ddd20163bdc7f08f33078a02646b3428b9d120a2c212902d1dba42ba145c4252141094e02b8db711cd0376057875501ba447c30c845108a603543f095cb2b9e042c2ad87e703d60c3c0f6869f0bb60bf438782530c362d3c4a886450e6e25345af92cd16e5094e3aa911f0c322054ae7807701121f9c3ed87e109d2168c7b6841b29de094c3418ddd0da216841458e8f3091106e3ed87e709d21d548ec86d10d0602141f6436da23e186217bce891f9640b431b8ff081bb02bc06a81ed1d121f84212866e815f037406a84e90be202bc17b80570ae6024a17bc0dd015e03543aa84e903b207aca26850b0be2096c3f087e706d902be06e85230eaa0354274944d03d6076428e85290fb61f9c3f082b5055e02bc1c285c70b8a121417b96af01690e1670a8dab1ac239046fb8aa304a90bdeae880ad090902be06a87e10eaa0374274944d03d6185c0ec85290a161f9c18782fd011201ec3ed85410a8614f42ec87a90f62574405793171d0623aa06ec0dd01aa13a43aa82f70da20e142e29354870b035417b80dd0eaa13a43689355070a170c9dd43459eba3b847ec83451f2d0e1627485f100aa024c3aa86d10c2e07b40f587e70fc21a7c21985a323b213e4718834b04a637743988533090e2d447038b56869745cc226918685ef035406e81ed01120bdc2e285c70aa213e42a794730ea64b14b1742f781aa1f840f68e8903b21f9c33782b503d6168c1a5838505ed0d2e7ae90111f2e464c7ff42f781aa0abc1a585c31eb607ac3f087e703da3a240ec866f061e1b0414982f6869703543f081ed01ba1624a3988330b4607ac3f382b504a60abc0ec807b0fb613e4663854f31f216fc39887b31bba0d2c20d8f5881bb035436587e70fc217c427481eb03da076406e825b0a1615cc049805706db0c3c17e40dd83da1ca406a86cb0cbe142c3ed85f109d213e4299867509320db402b85c50b8e024c2a7855101ba1bdc7c7436d83b207b40f580d50fce1f8418782fd06da3d748088ee11ffe64f48238f9686db03542f884e900aa024c06e876d01aa13a42f88055012603740f68e311d1207640f587db0fce1f842d1866706da16f43b783859a2a36ac6b083851b111dbe02a912486db168c129836d1bb91db602a81ed1d12076406a87db0fc2168c2e185bf224a36ac00596211b110d663208b4e85fb1c24748876f1dbd03560f280d4834f264c531888881ab03542f885ef0eaa069c2e085c50b8e0d6417e876d03d61d5417e944d0a16148c40e901d1dc240cc81490231e42096483f481d85fa096c149901d13ee3b847ae9033201640a481180fb04b20f34432817b2022030c159993c8edb573c0858f870cca1f0ca0c921088fb014c42a807511ee242423e43cd80a638121acc755079a069c2e385c501aa0d64ae7810b1f0e3ea49088665903a18621e2c179016635847d443598eaa17bc1e6944d01aa07ac2918ec50a16069c2e385f106b23d9c77b909d213242440bc80f900a63a4412d829300b90d660f585231d8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd41bb8092860f1c0418380af151a02c2183c2230d8202bc4218b55015e31a4a618306879b161c3338454860f02bc6418635086602bc2c082230bb60f8465087b90ea2106c30f8b0d079a3ab421287cf0ab61864183938d09091d460578ca287c302bc22b8ca10836328a111c22313620f84380c0af16a9199e898852887c35bc4111c2230c2a1684111c22307c21c043a885f110821c844e486668ea32d3c5a684330c3e19946aa8b468e030f845ac46f7901a2ac440543e1b24a0f82377d91b26f916262ed8ca50b12321a341c7f70f9e4bac90646678e8a1dfc3f09251227d199693c87e10c9b1c8cbfb44098812024a300c4690c9915a625b8ffa87c3088c1f08721108207640f285f10e8a18d4928877f0f061b3c89f825b00ae086a1f0c601044610cc2ed94c30ad231ac630986318c609642ad86650fc21d1490c96b518ce0f845c846658f0a631c35d8c6518ce1c4c3db873b321515a62198569191e29dc614937d1342441490c80b11916199c5e14569815e10cc2ed86650fc215a46428c2714de4df44d09105243202c46408bc10ccf11648ed45698b02187c33387b926fa09644f79217134e040448f859d0b3264fc26585688ccf1d1490c8c9d0e761f3cc188c5b0ae25332332d2790c3119360b594948c03088c2f785db18da18042288453108218545f88ba10c2e321c3e08c5d010a16046018c988c03324463682230bb632942c48c870b43184c332458988664df44d3891f0f7216042cc84870fe632646d898f718b91536985894a8a431ae42ab426382d6098a111c2230a42112c33245218446199430a84bd815e2d540578c69015e11442298ca3151a30bc6418c8d173a2fb462c85810e3a0b0c1c387c1247a13c45be8425090b285c64d4223815e088cc928b548447184c0578b550c2e02bc65084f918d202bc64180af0c6a328c2428457084a61d407585c704451216646841b8c3e106a212cc2f08b22f2220dd2c7136648ca131c40326ae098ca4a43e18e761f3c4f843cda4564df21e2c71310450cde88c8f5e810b17dc3e2871f010a561c7b443358e262e6203fc71700fd02164e087c50fe6021498a4309954a445212cc61f04aa09644a5878d0f124c2a12cc9a304ab187c32240af8612204c05740d5803a121cac18dd31d263444b2f8d84815f02bc06a825504b10c2605780d504aa1bf4376801d090e63e418481d9300e1862184c755108609663d085ef0be20a2c80f425586124a9405780d532be1d542f8811709ca1eb4184863316ce3e1472186590cba24544c88a9f21f6142c00e84870f4e07940ec81eb03da12147c5836310be0cf419a809506f6133c16f82550a42030400d886504b2371212accfb19de33a467a825519ed0c2605780d532be0c243aa84e521f6185c4214335879a374a184ce43003a121ca8f8e430cae19643d0841b0cde016ca9c8b12860f13e41a0979281ab03544098755015e035422987fd12921f0c2f7837b064243fc22583370b46185c4be825305160c1c18485c5084a0f12184c7530bde0a2c2a88d0307c2016c25b85a11f890c1e0ec8f7a851701543a84253a1fe044c76498be81ab076405780d50c021d5448a884304a615342a3810905160ce419a80550b8a0c1c4b187ab07e10c1e057875521fe17bc37789cc8517042402a8755276250dc1bd868312c5035612986270b860cdc38081d904a6189c2c487550c02245442185c5015e0a2c19b85c30b460dec16f830703d6186428580d484a7076419b85890eaa180448a884304a612f418480af021201543264309a23e02bc08480550eaa50dc1bd838101da3e14184850515de176225ed11f04a61d540578589066e171c25e87531d4a153a25ec10906f60e04076830904ce00c4282973b0bb1094e0ec8337223e094cbc9866484a7180448a80af0b120a2c3aa8843066e154425e83470b8e0d5421985a306f60c1c73b86650a1638dc76f81eb16e20eec37b8253044118060578589066e1d5433385c30c66189c300833d0e032cb430c46678b120cdc05787550cce210c41687011a5e0cf4aeb47018eaa0cdc2c48667108620b494494f90c31199e05787552b9618043a9833d29f25e4c30c458983b218d433380af0eaa1c04075810907020ae41bd8f570c6a0cdc108911f061248942c486190edb13e4c7c470183b20cdc0f28f7a8c030dec1a2c44708e10a2e0ca922081ab39dc1a280d510c2180414546ef8f4a1f1c99b464d8be21932333c1e52ec919362f789cd06d61e943e3935a8c030d7c06184c51d8e3b440d38ebc8b1705ac10d45298b0e602223ec70d0c010cde3aa80af09ca43ec30b833686670ccc19f8706866f14a40578337122a156c219858b0c360d542ed847d16ad162e3aa80af09ca43ec2948337122a045c2ad858b0a7a193421986668cdf17c44e2464da3b253b4326458b922a13e405784330b16199e1a383550dee2d5a2c5c4bd0e961562294c755015e0cdc48a88430cce18d411180eb2762162a111d7ff04450cde3aa80af09ca43ec2858529066e023487f93b12aea0c1ca3d8d1527da34ea294c755015e139487d84f910861ffc416866f06f60ccc2948706866f199c3778755015e1394ae590fb0c26045c19b91d908ae156c1aa84330bb60d1c37b8b71170a30245bc46f78e1a5a2c40f46ef83ca02bc31a858b03b2) (q (ReplayFast.packedGroup 6 0x1f4431189909d4b0d5c5df4e95a6ee52542ed97c08d0719443414e938aa2137437846bf8f8e3a4a25ac74b096a1afc34b4483826a120a749c4090fd93a4613b94349bab375483a4e898fa21f4c64f4e878f8a1fa2742c7b90f762f82741d7d5232e3fea73fc81f0fe6126401c4ac38e2e09448fe92790d3e0d54561938288931c843e18841010253042244e51936a26ccbfc8dae9c835cac1f84e378c36115c7184e3385565c7a718c1c329c63f32711d0c91f7616a48664289a0ea0a223e6c2d50f9926566848c8c866f116419b8994843f087c1ee821a9c2b3e8c78141bd8f5a1ebc0de97aa9c231bd44f285588df330a4648845917851bc637886f90ef9343e68790849c1f53f48fc4e09b25e6172703cb792459381607896869bef0a6415190689bd307140788f20981300ec15182eb18110a0614d82809b570dec9d784549b4f0074243947687df0acc1f74d99807a00ec7614d89856609b26c2d71f2a6a0ae43f74d8398f2309421b8be2905b20b46354d7596562d5c21d8b3a9ac332f471183bc96e72dcc6b042439e12090a6b3d44b05965472604c1031812157c8e84b73a18a2dca6b0d0c5205d35763268ffb10ba5f52687d0b32092343c77d46c58d8e1b140494d55848265726a8ca5d0bba2992697c4df262533de26f97329963026404e8ebc987b1bc437c87809813040c15189fa980704548a54bfb8d764f1a5c5c54f2da215425c2c5710e8a5834a934b83899e130c8754a81822e1de45404b7b9c925ad25bcc6f30df61e025b9d0310c7a40b25b8c17d02852d7e8338303005e5b6a599c77b10852c4e0788ef5299e35fa237c8010a0611bc2de4b0196762d5c21b8b4095df169426385ea959f49346bf4abf8fe21fb43e294ae8e571cac5674ab189ce3032554d4f315475a048cb44a3894a128c04895b091bb1eec1c388dc803f0c0c00f4003874a633a000c35100022134438800312310b9e173904d1c224222531c3a531a1285e08081d48f571eac1f549f78aae09c24f8c753289527be3e3942085cf0b9c77982ed20750b9e17582e71dc927660798d6693ab1ee43db87bb17f5097612e83ca866b1c6c19a49cd8de60d324d1cc8918c6123462949918e6e44ca4bec40326e645cc9174045808a62b24a8c62132e125265c88b99091a2e3a489cbe525722f7a475d9571501239e580885f871a100cc1b9372905b2e4421c8c22903f09844e044098816102240ec7a30fd1205612082b126a11e7e026876f85424de23a8c2cd00711c062ee93268d830a94349466f900247ca315c0f3204118a66478c29086e2f9a2dec72523c109663a2857104b249e22d0c2a5053a0a5c81a458b874e0ba45c5458982d611a41f744bd9f8e3f443448fa4890b401c711813127450a160bf98570509118e7fd901508371d142ac437389d213943c24167803a133c2618e84810b0dcc30a80850f5a059c5b3861b06e6195c2ed86170836272c4e989cf25ca276220dc08502ce1eb431a8b66879b2afc57d848d1551059e1b9861502cd0a2e6348c95091a31620b3c37302ce4a945a783730c2e059c04281bf0cae0f320b3c1ed03b20dcc40981e503d6021437a86ed0f4217c42f7846302ce0a2c925841a82cf1eb43d787a70f423dac0b38e7e88c70dcc40980850dea3e0c30b844b09790dce0ec911f03da0dcc2f780852a6e1086bea861888370a2c12d878286e702141b986fd0c4e14a21b9c0af16aa021405796f1037e210c31a98651d55098e5cb8be718a61e1c64442538c5247d2042c253010a2d3a12cd68f0aa50216c928253169e18d40424223a43659fa042c25304b2088c2f885ef04c61ff43e1884108a6185c14580852f720dcc4ea866f0e8a15546818cc70a0a3f121b9c25904c6076411181e50be217bc3e188410516162a131c253169e088c12c82630ef60dcc1c9c05500b615421b9c22304b2094c8fa85ef0be20f846488c8f18522e5c3cb80b117850c1e146803884c7088c12c81e503b261442f885ef07c2098c22a4259815e3234129c25308960962129c5a104b20c1c3eb825317b2200cb4e920b08423a0a183c30704b2094c5ec88032ee616f4401969d23fa1084a414307b24a0962129c25908961c0412c822304a6111c183425384b2111c111884304b20e4c23185f10bde06b4b8787a504a60dca1c9c37b04450dce1458f6a84b309644d887012de20962183d7af06f5096612c845304b218541c9830704b20dcc2f788410c2e02141e6cb490bb62d3430f8b4725ca2d421c9cb5906e705ac111830704b207942f885ef0f86210414581d91665096618382230be217bc219837304b20dbc3154259860e09641b9822308aa10445a485ef0be22d5c2c4841b16561e5c59a437396b2096618382230be217bc1e68485072609621b8c37106e6024a333d1a1246509662f785f1079a10cc2ed8c6b1846318452f825907c2156c22a8b910e8a18d43e3879700162ef40758f9a872717bc2f88223060e0f34242843308360e4c315c30107c2270454a8a41140a483c53f441b86e20dcc895809314962a545378fd515090e4e183822308aa1f1c20d87e50ef61d943b8863500163e6c02a86350f8e3e6cc7880e7072639522c4cc31184e62a43e7921918590f36315993507c20f32242cc6d0b120c1a1c9c39107260b7481e441b889a098e0f5826287c3) (ReplayFast.packedGroup 6 0x47d45278fd5088e47c44ca4a4f955e00724d1c001002e07bc06287e3149e006c21f801d0082268ccaf8fa90ef614e454f8afd1d024972527cea30039268e000801703de031406e85d58fc61bfc3d78fed105e0f36326884281bb00743d687af0cae1e841e686192f5618b45998fd501af04ec3d385411b99031600b81ef0002195c32c87a10fd2490c72192df24f21e843f48e43003a1eb43d787a70cae0f3430c97ab0a82373409d8fd4802f00042958fd0802b195c4d140018002007424386fd0dda0054ab3952b0c121f8c00b997f018a0adc0eb8533034a259c0658841251e0decb8c83211cee175404b80d710de2bd405d966d05da17ea062d52b2ace182400b997f003a121c37e86ff0cae1bb40eb8533063606947ec8cf905d6252200bc01d090e1bf43768f9a802b000400e84870dfa195c37681d70a66268a000c001056e195c32e80172a5600540f793dd018a1ebc1e8997f0dfe10bc84a8a4f01ba015c72e8165160103763d783d10dfe10bc6fc8516802b005ca9587e300020adc00e84870dfa1bb4caf88130bb217d40f68fa9153e069400a80dd247204ee37f87af07ba10c206ec189034a10ccab3843f0dea1eb437f87af05be4b7422683dd027662bcc00854906a6037209dce8b003a010424384eb32aa3adc42a8af506990056caf87e31f522a7c745843f003a010400a8d6b01aa215457a889102760d3416f9238869b0074ac995af1b3506969ed8cf082770054caf801d0082103422284471b561d543b781a51b1d005e00082b70dfe1ebc32b865d002e3f342178ddf03de4f741e88629018b032c420989880032ae43f1952f0dfe1ebc7e995671fe210bc0f78001018a3f64065893b204e210a062c7e307be55a4cbf956715ae54bc745843f003a010437a86ff0dda0c5c71086150c2e20ec80a81bf1e320d3404f82151b7a10949028880813f1e9c3d08eef0c7500061e98fd30f5a1ebc09d8ab91fe207bc04f85d532fe1bfc21787e315ae3a2c21f8e210c2a20ec062821908d25454026801d0082213492080011ac5175668d8d2d0c8634c2062d5670f5a18ec9e585d50966145c0628e709fe3559ca9786ff0f5e07b44098843105e3fb62188fd588060a0a7e9cab90fc62b5ca978e8b1fa60f7c57e95691a893f4e55c87e30dfe1ebc7e6842f1bbe07bc7ea8fd31fb3007424386ed0cba0acc9a84fd5803a1bfc32b893b018e0f3428b4fd39c42185c7e8c657134600727e6c01d090e1bf432b86ed31f2268a56bc01b1b8e040c6d94ab9aa56005e37f87af0dda005c2178ddf15a2100c3144017aa56005a141c6ff0dda54441414aa1803a195c5508ab9091a2b5a740ce8100393f2e0eb85332ab53f06201956d231635947e04fc7803a010442a925d15ea371c6c5964d19e13f0637f87af085e49d484a801d090e36e49e98cfd2aae36527c6cdb90302392a751cdcb1a7a55746c54e218f5e0f4437f86ed062e42526fcca41143610dc54a4d93803a364c7514ddf803a392c6a4955d1b29351621f801d00821a4c92e89351b963e8c9304aaf9c422abc6a2434f87b60d3a14ecf8d1bf20a746ef4d65ad6e35927c7cf8f2b7e372a695c053009a34aa7d5c6570cba54fc226990c9d17007426584cd1d153ea63d3805926d20f7c6e6443faae210fa06ec65901b9005e0f6801d1d46133400e8ea31d2e357c00b8d129f4b1e9c1ee95751b993e8e00e84872a653e8607a8d1a9f37204c2ec4f979b5a36e4678939f1ba5146629585189f1f060c0c08db49f1b37e470b4d659b9605dc6b24d6b80a2013c6b54ddb853a0a5c6ed4f8b8ea6470a7c4c07d00ee15ea7c3c30329893e0ea8f9977173135be6b78db502ea35926b7c17302fe35ba795c2152e113ca6868864321a53c66028804d1e323ca43218f2a9f031c7c8b94df79bee41b27bece49062a3d1c8d282709c8339041f54f7b805e009401682d120793a0626184cd1d013de68d492bb04da00dc24e40af815e001a7bbd4f32fa53daea1c91ab04e9359e6b394ee9ed339247a385529ddf173ca038a90864b0c947774f6585360f027b1c1012cc53d7e8508f5da13a3ccc84c94411fc12ade3798ab687c70e141f18f669e1b0a9c15090429deb1a549e34ed7910e275a423d0cb209e42e44239394864b0c947864e0ba0de42141938f368627382c77a8ed682b305d40ac42ff85fe0c4c38345d38f46174a7add4f304ce37227acc29b054a41927abc4d10ace48ec77d4f558be217bc0494f538d720ea27a8c49928e53c46027804d1e213c6e0b593e323453c361948f269de7032c7794f098c865072782c2cd1d1d3bee26885ea9deb18fc31e901288cf119cb014ef3859e1cbc7248f470e0d3bbe8308f2e83830a5c0e04eed832e17ca773c2510e2e0bca718c62f0a06531c3a28e311d921eb488787069dcb483464d4edfa6164eca76cc621224262d2666c8410e82333276bd0c10c86405a111c4590446619a592cb2517813b56c9d8c829da7117c7184ed18e8a13e43fe88410102032c4b192788c231c7c308499f8c3e267c91491fa9d9b1f1436492ec87c70f8c841473d83fa1cf24acc70b12b13b2602a805b08353aae3178eaa9d8b16142c08c5e86af0d5c5de473d83f2155225fc6510e7a285225cc037097d0c1ebd295e709720c1a121c7c504853b0e38c8b8e9d57070c7668faa9323))) (q (ReplayFast.packedGroup 6 0x386c1a640c59a564da47014015818a07a400a40dd9d161bfc3d7813b018a00047c799090cae1bb432e814332fe051c18d81a5321a0f2c14e80dd1b8e36d45078dad076a36cc4f38c0881bb3a2c407918b01b9051e0f480c48287000409d8ad71d1603147c79909003a121c37f87af0cae1bb432e88c503d20c6cc8683cb053a3f1c4f98aa7145a393c2fd83a327a504ee0f580c481bb35e43218d7c818b0004c8487a10fda031406e851903dd037606e800132121e843f697250f4200043f699090eee0d543d792bf2a7e339434f8f8f05be032c0a3813b1a7a3e8c6da83fd1b5904ee745801d0082006cab189390276047c0a1887d10f222ac0c7829f1a8d063ec818854828f195c32c8c0f18222fe46098c150f7a398206ece8b000264243d792bf2a7e339456b829d028e03745168d44828f372c69e8d8b1f46051a06ecad72ac6634449c40c5800264243d087ed003a1bfc3d786ed102603746b482bd1c86146414982b5262e0c6406b818f018a372c69e8d8b1f46543c26681479446051a062d9090cb2195c15e88eb0a161bfc3768d69056a390c18c87af262e1e843f6831f018a0efe37f87af08aa5f6c421431f8c7e355c71c8def14d6342a0c7c0010f421fb4c8487af262e293c22a8843275a265206ec7a100021fb44099909003a121c37e87ad0f5e1bb42ec97ab03da3eac06e862d031d037600087af079e3e3c00e86ff0dda2b5c18c829d063e069406e8dc71f461a0206ec01d090e0374ab189390276554428795c11c3e21f443392f6863f2b5c00e84870dfa1bb42998e8b0cae351455e89f316122be455387871459063e3bb884281bb0a74745801d2ac624e409d815b0b2a38e4ae0946b063d000600081d301ba0004ab6801d0082195c0f481eb24ea063c3f1843f07a633e406b98fb0806462caa28d6513ca65547409204831f000406e81e92ada07ac93a86ff0f5e10bc0c786ed0f421fa492188171c86008406b8e270506384c6ed8477077e053484a447780a20074020805700b6359474092051b1633c46f28a4c88cb30a45cb8439191d10fe15b877b2e3d0efe544810b1cf50a0e00e80411c9636547c68cfd1bc238646fe84cd05d2014452640dd8002074c06e80012ada007432b82830fc60efc0d281eb32fe49d41e99547273e04ea1e9d275003a195c7cb43bf81ba005600e84870dfa1bb4299801485070374a9582830dda1e8440b8fc100010a0e0f58000827737bc3218dea81bb07a40004017803a121c3d687a70cae1e8415983bf1e91000609d80dd002e00040eb87a10ef636140ec8282827703743f1813b002e075c00e84870dfe195c37681d906363f6451d413b802e00040eb801d0f5e195c32c80dd0fc604ec065881310823f64a9a83d119f2185c7c49143079a0a2caad93d9200210d44a443cd803a195c67e8de11a7e394a09dc0dd002e00040eb87a103b204ec3bd8d8505070f4c93a413b8002005c06e81d90fc6075c37f86ed06363f6409d864d03931bf432e865b0c32259c7648f4e8277075c32b8cf90dfe1bb418d801b0f5e210c0a9850b027638842bc842908ca376454641538cba196c30c8f891e9d04ee00e8e4b1a9233f46f08e530b2a3c7206ec0170dda25e432b87a10fd21964000924325be390c00b81d70dfe1bb432e81d90636643472b8e21037215e4025d20b0c31005e00e87af0cae1bb43d080170196012c40b87e31fb20f4406e8dcb1a7a374c6dc8a5b1b59037600b80cb0dda1e8402588170fc63f643d38001010236143d686f50c2e07bc80a944d01220d3c54f84d932aa00742438d91087e006c00e80412409012e00b86170cb2195c00087a110261fa447592430dfa012c6718ec91ce1012e00b80011026032c32e8fe303da150400087a10fd2390c71380d70576357c921843f0f4e338c29c89531d02373402c801d0082376cab5885510f20724a118d86802f00043d687af0f42005c0f7852b0c325eac0258e43254218b4599404b8f5e1e843d697ab0002044402587e30c5a210c3aa80dd003615047d08db281bb1bfc3d7842f07a610fc00e80410dfe1bb418b8e21202a3784693879f1ca5012e3d787ad0dfe10bc0009243315e395c58089c90811005e000843f003a121c32b86590f4207b400b8e4332be3ea49508a9f0ef62ccc6c282df0096142c09d80dd1f465424b4a8cba82770adc02d89e51f4a245206ec01b003a010424399551d0221544fd88792a7a33a40548cee80971eb43d787a10c3218b4bd5401783da005c000843f003a03743f180d70096142c09d8dcb1b163e8c6e98cf1099a57ec23b99188277142c3f1801d090e17549a095b508ee031431f8d9f1a1629ec02699550a7a34c2062c01d1ab23a6c6d180c51a19012e0f687ad0f5e1e8430c97ab0c5a012a06bc01b1b6603ec678404b90861d543f18fd5003a0104243844501ae544402b804b00b2016c9e58aa1153e3a048fb807527e665ec0a9955e81bb000432b86590f421fa492192df24f21e843f4800124863eac7138d5f03da10fc37e87ad0dfe1ebc30c97ab2b021504caa8e81016a1c2406e801d0082015c1ef813b1cf6376c141811b10aa0e7ca7a40dd8f5a145cc5781c9139d03162ca8d40802f005c0f780c51026364a062c01703de000437a80c501ba268c1e68117056e2ccc3bd883908d60e021e6c7e3079a) (q (ReplayFast.packedGroup 6 0x354c52040d580360004ac880150fca007432b955b1cae357c1d58df48037035400a8001003a121c37f87af0dda19740a3852b01ae0c6c0c781530fc2006c1cf92bf30260f2c0e9956926a201ec0a68e7b0a7a059c70181c91c06059cab480d7003a010432c828b257a385c71e8cfb1bf60a0a145c6591b6633c4b4a828385d62e6a0e4c01d008236e495e8e2c803700040a987e1002a1bfc37680d5028e14ac18d87af0cae19741398cf9079a07240e9842f0035072606a861701aa051c2958015031e00040a987e10cba1bfc376831b0cae09cc6728cf9079a425450d857882a700540c786ff0dda03540a3852b06361ebc32b865d0f42205c3f5990d079607240e9815283931ebc1e586ed0dfe0c6c67280471711063e00a86ff0dda03540a3852b063600043f287e7031d051e06a8015003a121c3d781470392231495f41c9828e03546d380010fce07240678fd88393005400e84870f5e23141e8414781aa369c32b865d028e033c139414783921bb400a80d50dfe0c5c1418ce50c2e051a141c01d090e23120a3c001028e1f8437686f50f02005406a8da70dfe1ebc0eb842f04ff195c32c8bed212a478c7294147802a072406a8da7003a121c3d087eb2a7e23146728a1903ae051a0e4c6ff0dda0054a88831700021f943d0881701aa369c3d781d702a710bc06ed0951cad035600080d509ca037400a87e50fc2195c32e815303a60a0c0658081143e0c64ae79835181a39ec044812904de35bc1e98cf9246a18ac5b4415380021f9400a801d0f5e195c32e92bf02a6032c13f4153802a1ebc00087e5257e00743d686570cba1e8430c81530392556c0f797ab19ca578c139927b018e145a0a9c6192b9e054c88f913c81ab000406e80150fca1f8400e8041090e1bd432b86ed0cba2b5c3c095830506032c174828b03d2220418c80d504e645cc1cf9569055e4af452e8a7d091a295206ac7af0cae0f2c14e8cf923160f34706875901a90c6600e865712910ba6065801d0f5e195c32e92bf04ff09cc13f4283800203743f0801d090e00543f286ff0dda197414181d303d2186418d82e926a2447c9c042e98f5e1bfc376831b085e195c1e58cf9212a0f32141c0150f5e000406e87e5257e1eb432b865d0cb61e8430c828304e609c493d9181018e4e047a785170b8a5eaa141c00101ba00543f2801d0f5e06ee95f813b8cae09fa06ec13b0f4206ec3f5956d03d203720ddc13b002a1bb43d0881700021f9c00e86ff0f5e195c376865d03a610bc0f4831b321a0f2c84a8de11c3233f4174894882770a0c00087a10fd604ec27286ed0dea1dfc00a86ff181a06ea15ec65d0cb618647a781ee85070054000801d0f5e195c3f392bf2a7e09fa0ddc31b031f3f6406e413b8276365c37a86ed0f060c6209dc015000200743d786570fce4afc141827e812b462caff9434802b07ac00087a1002a04ec2728085012a390c08b87eb14261dec29581d9270200242f9838103163e7204ac6590cb6000409d808524e2139400a801d00821bd437e81bb0fc2059c0ec81ed01ae0d1418f8007107e52142859381001217cc0c7834b02de062c96b954b0a2e157404a8865017a0af21a5c01d090e1eb43d386570cba1e849cb8f48863f06ec40980010276210c042831e868b000409d808503da07642728541031d06ee3d080150fd63eac3d783cf003a195c0dd86170a3906ee3d080150fd6000409d808503760c7e0f681d909ca007424386fd0f5a063c2a09809084106ee32b86592702652209dc01d090e1bf4376813b00021e8400a87eb03760214003883f31f20c6600e865705150af667a876f1a2106ee00a81bb0f4204ec3f58001010a204c00e84870dfa1eb4376884303b207b418c831f03da076415e43198f5e66441e786ff0862115466f83e8857b00249c087a7057a085410b8dcc857b407c9e8833d068906ee3d0801502761fac409801d090e1bf43d686570dda07640dd82bd06960c6418fc60f0bb10c663d7882f07d10af63d0801502761fac0dd801d090e1bf437681ed03b21bd43c088130f5a1bfc3d783cf063211541df841f0bb106ee37686f502761e043d0801503761faa157ce351c2e1d6471e413b802a00043f0828303b204ea141c6f50cae1bb432c9991056a1e0cca4413b802a00043f0813b0cb2196c0429271034b03140a3418f8f4e17cc004818b1b99051e00e8dd71d2e37d46af8da91c7e0a7c0a1ca452b8104ee00087e109d21bd437687832a0e02142f9401583b2005206ec6ff0dda0c6400e84870cae3e0a00ac001002a139400bc0851dd9005600087e7002e1f9432c865b010a49c4caa81ed002a3ea454f801d0082375c74b8d5f1b52344c0bc83f8802b00043f387e50dea1bb43be801d0cae365c6fa8eaf0cc63252000c00103a60052000c00101ba64243d792bf2a7e33943d087ed0cae196409d8d69057a390c28c807b11d615e430b86ff0dda0c5c7109257171104ee00080dd32121ebc95f953f19ca005400e84870dfa195c3768fca81bb076400ac00132121e843f686ff0f5e195c3768659027610bc00a8d69057a390c28c82af056a23ac18d82830796006e30b9094802b0004c8487a10fda037473a84dd002a051cb9281a5003a3a2c16f801b1b96371c6c58dc52b5e026423a8865250e23c42ee962280370b7c0d28f8f0036) (ReplayFast.packedGroup 6 0x2f02371d83f0f72318221fce8f087d090e3fe872704851b760388930800300047bd46db80023daa17fc00105fd11be000846e8d470004970425980020962340c001239d19be000866e8b7b00042de466d800227ba32ec00129c9196e0008b42890b0004242433380020cca32cc0012c15195e00089628273000409c40a38002028a188c00106210cee000833a814f000405345fb80022baa2ecc001152117560008a8a8ba700046b6458b800261122bcc0012831104600084108abb0004892451d80025b0a28dc00123ad146600096a48a2f0004a3d44ab80025bfa23bc0012d3911060008b6c887f0004624434180020d0209bc001026d10c6000916888430004ae2441f800257421fec0012bf90ee600083b887f30004b2e43d3800251f21e8c001188904ce0008132825b000409643cd800245e21dfc00122d90ed6000870686c700043d9434f8e1a61621a6c9a1220a26a44b4979f23b6266c22b8e9086974684c6c434580024e1a18fc9110ad50c663c4983e862f1bcc37d877c85eb00c401b850713490ba66db97aa857b1c7c3c042af871a0fb2156cc9b17925a0464a42ab9d4a2e4a14ec7a50fd90a2e21b88dc84471cfc11142839c121542140cb850f0909fe0b98cd283f7200c71841d1816e37a20e4c0f10d4506fe0b58798804317bc01041bd899a2e0a0ddc51b19ed069617a8d5480bb010402e404d809a4c820c7c2ad069d059e26286e282a71f1c7de41478e1e12aa0a1c12f27fd04ee3df866c81bb060455640d7807a0fe206ac03f0edd032e2b98a5881931b7436d40c582ee4aaa04fc7bd265901be07f8edc8043174c9c7401d8f7a4a8a00dc4c90501005608b84e51f09000600e801b00021f945194001803628cc00a87af0002078c00e801b00f201f43d687e7004239cc5b3918f24a50086376801b00f61bfc32b865d063609bc0a3401d800207940378617013e1bfc3d781cd085e078c0ef80210036016c02a86f50dfa2b2400e9181166618e42ac406f813e1bfc00081e50f5e073421781e303be008400d86ed1f121dec420806e813f006c02d805700024f2c0f18da7154234043d78ac90406494a010c7a10fd2000437f87af0dda07940e681df03c6205c21780211c8601be18d801d8f5e006c03d865d0cae09bc1e88057003a42547258d4900de35c2010c001039a1ebc0f286ed0f42205c0f187ad00361fa4a9087ed0dea1bf43c18da70c32183c9cd92528037000400d8115002a1bfc3d787a1013e00840ca84e503be078c95f8441018a27148b1877b29420dec0fd96ec818b027c00081df002a19743d792bf0cae078c22082730af2008400d80c50fc233e41e690950102185c6bd40c5813e00040ef80150f5e4afc0f184410af21bb43d0881701b9008604f800100361e843f699091ad2146404681cd03be0084a4f409f8002006c08a80150dfe1bb43d08193018a13943f280930812262c40b82b30af2027a062c0010036300c0e681df03c6008204fc31701b9006e00a85790002027c0ca86ff0f5e1e840e681df03c6369c06280c9257e110491081fb003606f430c8081317e0dec15596ec8193000400a86ed0f421f949ae8817003606f430c40c58002078c6d381df0dfe1ebc32b86ed0cba0c6c06492bf04e60314174909481931bfc376831b0fca1f9c7ec8146813f00543d7809f0002077c95f81e31b4e0074c84953f027503163d792bf0882369c00e84871c3235246f08cfd27a6162c716409f8002064c00a87a1039a077c0f18da7013e0adc910801b037a18640658081317d027e00080c503c600542bc87ad03be07343f186ff0f5e195c376831b1fb233e41e883cd212a2e9c30a81bf013e006c064912d18022ea421a8c348193007432b80c8813f1e9c54c8dcd013e3d32064cea71a1a4e7c6f840c58f421fa400081d10116005437688170f5a1ebc0e681df03c6369c30c97ab2296006e3d3801a80431bf437f865d2522397428b8ebf28ca07f4708401b840207f46e6401583ca00060108a3300020314010801b002a1ebc0e981e901920f2c62382b11cf64da40848f55012a006c01099828193031400d80212316660a062c0d5003603140008a130c2e008400d800101aa1f8400a80c5142614ac3bd8579332249d467287af079e09fa062c0d70c2e035c010801b002a000406a87e1003a121c37e86ed0a6666443d783cf0dfe15e44ba80c903ae42541b18d951b7235247168de11ca6391c78680c50285035e00d87af002a007401099910375035600d87a100421fac721800101aa015480f40d580361e8401087eb000213a4c8f801501aa1ebc95f83cb03222aaa06ac01b0f4200843f58e43323e005437688170002007424386fd01aa539c29991490dd2062c064c0c903ae145a06ac01b2b221e8401087eb1c86005437688170002196432e865b01aa17c40c8861924e23d3c0d240d580361e8401087eb000213a4c8f80150dda205c3d783711d32462415e918b07d900860108001002a1f943f3956d03d249d40a340218806006c15b8001032e1f9400e84870dfa195c37687a101aa539c0a9816709ca00844e2825b056e035c1c141678002006c15b801d090e1bf437694e70fce1f9437a877d0705054e00d80d52b2200540679274828f007432b8e571d5e344c9cf8df481af0adc1f9835506f229fc50d89eb13da)))) (q (q (ReplayFast.packedGroup 6 0x3bdc17b900b00ba0a4c29e821321423eb4509965e887b0bdc8058aa102fe3ccc315900a870b0bdc8058aa107e60a4c0f4843d03da3d9c84683a507090bde550842b15163eb417b8f3303fe3704442887911220d4477b81e103b6423468b8f6686a3423c2158fad013220c217bcaa108563eb40ba81e31c0a3bda02ec2f7201629341a88fe1013200ec550909d05ee402c2158fad024a16bc4448885112205d402e86cb01e23ccc0ff908f1063268c52246cb80a60a4c044809107821a4c85384c709861314851909921425ee4363857a8b5f10ac6e08fac85ef42740298aa1052605fc2d78ef7007603e436582f721411b2e048807b011202341498aa1213a01742d78ef701f200ec029857b0d96429c3628831098e130c85197b9213120c607c803b23191b2e550817f00a60a4c77c45af8b5e3eb455083511fc2017421ec17f03da07a48468f67074a63440798a551e660b7c108843d211d16be84e8aa103da07a48468f67074a2a449a743518b5e017484e81d71dee20c48058351098e130c26490a32132429c36597b890633bdc7d680f910622a462d185ad2702428a418cf911f5916be550842b040a402c799817f03ae43cc77b44cb80a60104261925c80bb42740298aa10526017477b803b0996402c2158fad02ea16bc8508831098a1a4c1a888891fc228fe0928dc08b5f2a84265900b08563eb40ba805d1dee00ec84e85232132130c23a83511fc2049451f80f11e66080485285b30b5d28fe261805305261a4c444942d02ae428c2d1938086a32a842158fad02ea0a4c0f98f3301e20d4451f44cb80ba3bdc01d850b213a014c550829302fe03e426590a10a4642642618a7b1fc2074c6f98f66899703e401d909d00a6131453d94631fc24904b9895a90c822a44799405d8a164274550852b0a5e428484c805d0996402a02ed09d08ea2a842158fad02ea0174500820103e642947ca8fe0899705fc080805d80a6132c0208293109a23fc588808d0122599cb98805d31a52a86841808900f602447384a9f839e3f82053ccbf0e8a029a140d0a709a6133c26490a12132427465f847b05012a6629e909c952308348524a8b88563eb4092811d145a3f8253ecf670982139426f84d921464264c4d909d02fa11d42d284a9120350344804a5b8fda441cb444837874a4232215c42b039a3f82215c27d085639b40ef8f6701de3ccc6bf887110f6296c522442b839a29f441b839503ca10aa53ecfe1211e103c5224837968230a40fe816b214a20dc6128621186529ae0798acf206d17b62f6889a94bb0a9c1e04a5b9a2e29661ee908294333f8408f908d1dee296443d97791a2e0e7c1d5908316024104159946f1431296643288932b262acc9744a5581f203cc77b90151e65293e0e98fe09477040461f88972c4249042d68a3b213929360f18ef6948b07948464a3b8a923ccc519ca011afd28b60e38f66944737b444b4a1f820203cc850825b1e652866846839f07563df46c49040942f0a6c1ed9068942713144bac549213912960eb8ef687b3040407990a10a823cca1b1c3a503b24232188ce2b030205fc0b981792146420c7d68f6702df04a4b8483d9188217041b140a79c56044429384df014e26340b785012bc207b4a18416f8a4e137c0b784a485ff07a47b3416f9c56044429384df014e16f4166831120820bfc84684ab131a0b7c32f86b70d8e4f1c8348ffd114a22ac920887d02de482471d80571e663eb48a78f6703b6073c8058fe101e635fa0b7ce2b0222149c26f80a702de38ac188904105fe42340f48f6707565de43b3c1d71fc1029e053871f2dbd1c16acd85370956405215dc2bb1c390d7e804835f20123bc21cdc5751d250cfe28d84470e0a47bc1cd82cf12ea098401b80cf067e51ccb6284a0867f47bc19f8447059e25d415881170ece0e02507c3a5277d0e761ce81b125b91c1644080cf088e0b3c9e68705234a25d48f782b10e62200c28b81b1036a283c01c87671ea1283e38293b10702054408994e703de12648ea49f39d0a4a024f7c2cf2f211bf663686fd190d27b638c89d51011279e53f8a6f14be2b0452b410f821e3e1a4f2c0850fdd268e207915a92f30ca4c6b49638d025d224a4d28d0cb124e602b929a922313c458a82bf2569175eb148f6d0bde175a3a1c74329b1237628584872c52144427685591992153a462cb4f107662da440c39525b920e6397962a902f4d5c9c993770d9a522a409c19114f24cca134c2691381203e2298080879f07ac1e747b38b0e44c48de47af94ae1f0c62787d10fee1ebc61087b318b202044208ccd086611442298c5717be2e3c6268651070e1f042bf88a125a21d1482b8c548f67313461087d10f6611645dd8b4718a618848fd89b5137224ac3d6913b18a2129c67f47b398a61f4431098d913721eb430a8c508f5f5fd45a347ad8bba1e62183d7a500b60c1a3d3c61f1dbd1e8622f933c8f3f0e349bb935724ee2d123ccc94310a224b42ff86470c8a285c90046ed90764daa1c8c3910dd91e1e3e88e7d0c461614876475185a21d423c1cc2708722e5238dc71b1d851dfec7f8c328ef713a4378992c8edf1d142aa475984220fa2384d43514f24dca383c7c70cb2217a37fc7c70cb2525237ecc5d1a3e32621dfc725077d1bee73598eb00711bd614e92be8ddb097c1e546e988b2) (q (ReplayFast.packedGroup 6 0x374285850f0b4a4264b14909c845707cc17f420f83ea01cc7998213214a01b4805863f03e63d9c0c2805500ba042c04984c109b24274103c5a501b907d6036900b03e63d9c07c81e91ded07ce0398f3304264294036900b03e607d410390a30c7e08aa103c06d201601740c58a1e83eb07cc036993f201507ce036900b02f204f40398f33042642941028fe11132226c43c924f015207cc851989b0c7e2bbc84e96290a1614bcaab8ef683e701cc799820500da402c57a805d0316096c85081f3010a17cc27081ed1d6507ce036900b00e63ccc10882051fc2084c852805d0316096c8508641211e423420791e9185101ce0398fe103a601cc7f08f6703e6225c92081f483ef39e44c941f583ae56a477b407380da402c03980d381a63eb206dc8912c09034e0b980f32d0d01ce039806d2016034c0bf8a5881a707d40f48ef700da43cc805407380da402c079809d0336034c10c8073211e0cac83480db10da225a06dc06d01b6402a0facf6700da402c0bc862a83e701b480580f3327d01ce036900b19ce01cc7d681732482225c079822680e701cc036900b19ce490444b80f301b70f7c06d41dd898e037206dd08302fe089a039d06900da402c6739241112e03cc113806d2016339c438888700e63eb44598d05208205e40bf8f6721060f0c8c5407382e6370a036c42b1f5a01b485281f70402080c7f08f33211e0274039887110de221c44895a71ece268c0ee908c80e701b4852820103ee3f84101908f00e641a4799832b013a036a039c05900ba44bc0f9832100e610ac7d6806d214a07dc7f0812504023ccc0fa90a302ee16b484e84d921422804b1c41f580da4294101820103e6139426d8baa83e7016403690a504023ccc0fb8fe100ba07cc851820f05221a140fa84e509c2136c103420f83e6428c02c80730b4610ac7d6806d214a07dc7f0812504023ccc027805d006e08e411f9041007e0a34938909d225e027427284e121424264aed84752581081e84e90a1213211d418741f380da42940fb8fe108563eb409281772ce201cc2158fad0b5a427403690a503ee3f84100887302b73ccc29c8d7f140242820acc4dd1dea1a5425c407380da42940fb8fe108563eb409280732146275c0ac90a104023ccc44488731465056603690a50406423c1008f3302b207cc02c815a83e707cc0fac05d225d07ce2158fad00da42940fb8fe1024a01cc85189d71112241426f84d903974264683909c82b301b431a90a480e701b485281f70406423c1008f3300ba06540fa8073022a024c754906906920cac31a8a0680e701b485281f7040207d402e807300b644ba039c06d214a08048508a0108563eb40fb8fe1024a3ccc715909d1ebe13140ac81a711123d9c6e08a29210501b62158fad00ba01b4851819500e63ccc02a810704b644ac04990a1213a13842d990992c02242444681ca80e701b4851842b1f5a017403985b3213a016c26d912e80e7034c039806d214607cc0fac4e509c2136c7af41f380ba44bc039842b1f5a3f8402d909d02b222240e5c993287d056643989052b52576c6838ef72142029c84c4073945a07cc79980732142280403690a308563eb402e8171023a379c84e805b09b658dc77b93f52b5101ce0fa908f03e63ccc03690a3032a186c2158fad00ba0454272912b1d52024c84e9069069216cc195919f140d01b6039842b1f5a01b47f085a9024a275c4448873110a22440f18ef706a2079cad48f3280e7077c03940d98b5218f4a0e4073a10610ac7d685a900da3f8409289d7110a21e47b38d17148901b62158fad0b5207cc799815900da01cc0e5818d03263d9c8418df713262b8c1538ee911124274853823f10e63bd419080d882b310ac7d685a902b2420c0c981cb838e07d484781f31e6610ac7d685a90bb6186c02e8f67023a26ec850811514fa024c754893902b741a41a4832b140d056621581591f59017602e842b039501761c28f6702b63f8455083f30526017485282091f5a0f8c08e82b52c2e429a02ec15b1fc20bdc8058aa1070a3d9c01e90a30306017414980890c7e29d410382051e6603cc117889b113a2164b5c956f09a2429c84c90a108f6148ca5686c728cd081e17b90a3201618fc30d820715420fcc7d685a91e3631c2103c3851ece2a8417b90a30306056c7f081f5040e083c105900b1f5a429479985a90c7e03cc21ed26727c10e160ad8a4e85ef056c7f082f70949072e7d6815b1fc22a840e381cb1ece283c84642f7816e056c7f0808d01220bdc7d681cd03a6402c7b38a2332810bde0ad8fe115420a4c215820520160714822415b9542056c17b900b08563eb40ef85ae85ef0bdc2858aa102fe0e1421e8ef6870b056c55083851f5a07a42d7cf672702168c0428837269d0e160ad805d0b8e4e020adc2f70a162a8414990a303060e147d6842b201616bc0ad8ef68b5f10ac805843dad5a282a0adc50b0a5614bc0f490a12132626c7b38101175a056a1c2caa12146060c17b850b0526013c21e900b0b5e2bd45058ef710620e144444831947e2a822d7caa1024a16ba21ec125087a16be4428dc0887b2bd444881e31dee59b479981ff06a10e16295852f21423d8c84c42f780ba2a8417b900b02fe0e1477b843d214a16bc29e90a10c82555c2879629213116be805809913b23cca21ec43d070a) (ReplayFast.packedGroup 6 0x168c0fb41cb800605547d6806d2146034c85080a71dee03e402e83110192157c00385a31e3d0326069800300da428c85287e70f0a429c0aa8fad00e63f840e98f670192423402e8e291c4a2d745b7858126ca24fc0e585a30b864d3c84e97bb075a0e845bf8687131d072e0698785000601b4851819700ba17cc26d84b516fe4dac1ed8b308007420c0538ef701f201cc7f081d31ece072c7d6811d0192000c84640c980e603220e5c06d214601cc7f081d31ece034c850805d1c565794aea90a50b82190433683631679034e02e80731fc201b485181cb1f5a062c06981d31ece029c77b80f9062264fc44c889b15ea235cb368f3302aa096c841829307f5072e0398fe103a63d9c0538ef701f20416c50993e81a701cc7f081d31ece029c77b80f900ba0c440698f330a8214f4852909d020a3eb408e85b31fad041602e80731fc2034c79980ab0a7a42742a090a500da428c285810b01da13940538ef701f200ec188818b00461b2c44e822681a7029c77b805d062243ca053c76700e704140aa8fad024a013c03690a3032e029c039805d06221f9c853828101a63bb42d181571112276c82082b31c7628e479940d3814e041403690a30fce0a04853807300ba0c4427284e109b6428484c909d03d23d9c0698f332da6566caee804102aa3eb4027807300ba0c4471588f110f62164b0095a1330a0a8450b90a520d20e7c82085471acd034e069815580da428c02e8e2b03a9041605381e91ece07b4841807314c64232053ce2b00ba01b4851810501523eb40928ef70622029c0aa41059ece01741888073020a3eb4aee811f123104167b38105033601b4851822500ba38ac0c581d52106072c039819b00da428c27284e909b64284853909d1d66504c43241d58fbe25242e08578820b066c03690a3044a017471584e1020a3eb40c580a9039717cc04281ee820b0754039c06d21460174715810101f203cc8508ef71e66139403940a9ae12462c2e0866c814f220c49940738a561c14a26406d820a3d9c0e58fe103ba01cc1ec806d211a089402e8e2b015253dcaae81ef073e0eac84c9041014e14bc25190a10f8a28ec2ec8fac8153072c082806d044a190c85080a9014e07ba054c1cb1fc204147b3807307b2176cc4d80a88397075c0e581dd820a3d9c036908d0bb6017484183a50dea2cea0e5c0731dee04147b3806d211a07d485081cb03e63b3c0ee41f580ba190c5a741f380e618240828f670bb615047998097039607741cf81f31f5a33acc4d85232b8e128a0f9c05d06220f741ef908f20d20cacc6b41dd820a3d9c039805d1c564d3c7d689f50bb1072e02e85a327de3eb429c85ad21390416527805d169e176c0f481cb0f8e1fb477b810500da01741ee83c31f5a0c5402381252b2a2cbc43285dd1dad072e0f48ef700e60f64036908d00ba0c440cd822711322bd4aca804705be2cec6ba843522822d04a378272820b066c036908d00ba423c2078b4126be44442168d750de62b42064c1d91fc101b60f6806c815302a4039406d9dee03e40ec8fe100e607ac7b3806d0c86428406480a9815221dc92085411afe3cca064c5db313617742f185232c52150426f909d1e66127423994791afd01b67b3811f013203e4039861b0bb601741888e291c4a460ca7b82292aae556403685970b26225c44d871d213a223c92784c70342068c2f582c3070e13c42d580c9297101ce852863f00ba2d3a036cf67023e017418880f92aae460c2859629313501760398f330396428429e805d214607cc7d680731e6607d47f0820d214a16a4036900b0c7e041477b80f903ba42720fac0731e66072c850806d2016041477b80f900ba428c0f98fad02e6049429e909d1cf250b20e5c05d214607cc7d680731e6601b480581cb1fc23c2406c85ad12ea42920e5c05d21461344036900b0c86041477b80f903e63eb40398f33041a42942d480dc820b0174851806d201604148508643039504160398f33020a017485181f31f5a16b454c41cb820a01cc799805d214607cc7d685a9214a08347f0806d1476402a082c05d214601b480581f31f5a05cc0fa8883112e04140398f3303ea222448280a70a7a072a0fac1f31f5a01b48058993024e2a7c7b34105a1420404b1d405d80da402c0398f33020a01748508641214a08347f0810103e607547d6405d80da402c0f98fad00e63ccc02e825b0322065c7b39083023a569c442888310f2225cad59941041e4232082c1f31f5a01cc799805d020a428412d8191032e3d9cad381f31f5a3d9c08e908300da402c442888310f2225cad5908d03ea03e4107c1ed1ded07d60f98fad00da30fc805410580da402c0f98fad02e604040828f67087a07cc7d681051ece0474036900b020209fc841819703ea42940b985b3213a08a426d8a2283eb07cc7d6806d2016040403981f51e650416036900b020207cc7d680731e66041485281f5841a567c7f04105949e0644036900b03e63eb40b981051dee4f9caab85a30a1e471c84c410583e63eb40398f3300da402c02e81051c7644ac270909d213216ccb009459024d07ce0398f3300da402c02e82050422084c85281f31ece06140fa825b214219048478fe103d642348c5840f269230a20fac0731e66084c85282051fc201b480590a3030218fc0fa820f214213441158ef72aae))) (q (ReplayFast.packedGroup 6 0x1114200968510061c1c20184452726200c336812f26e610043e3839525b20e3c37982db0cb219f41f6847f1ea629e2069c2a3054e1d72068cf292035005e42080810e421b0c94f867b002e4842064c7c70ffe580c8fa8403071a4d5c9bb86cd02660f341f688130be5030e909828f22021d34a5182d709763fe47e281692739029e38c842680eb27dc6c4401189b650aa007c00f1e7207640078f3903ca3c5c0088ebd00ae3c549658f208023003c0f68f38801f003c79081e3002101c695880028023003c79081df1d7a016c79e80591e5a015c78a80291e1e01d4792801100e25aec7a286890d362a12038c02b00fa128478780571e2a0e7c579887d12aa016479680751e4a029c79a83b702e2003c790843300b63cf403d83e50cbe4d8433a8f4505361a2426492ad0d5e000c3aa98be80233af4008839f00e1004602b8f1500b23cb403a8f25002249ea038cf3b00ae3c54579887711fe016c79e84750986015c78a80a71e6a016479684a92b4201c47a2407585da453a008cf3b00ae3c540b8811d014e3cd402d8f3d005201ec32f80111e4a09b4069921d0289003e02d8f3d00b23cb402b8f15005201ec0b9800f01863c94136927b05be197c0688ebd038a60f478780c91e7611d406a829b052e5b047a280030a16143c03a40d580b63cf479d84c300ae3c540538f3528c2034e06a85568193016c79e80591e5a0f9433a8f45053613244fd850b0191034600780c31e4a01ec014826d00b23cb4067830300060a5c07f80d100ae3c540b9805b1e7a0f9401e80c91e76130c90240c9805601f424e40c380ae3c540b9805b1e7a0164796807900f600fc14a80c31e76034c0f48f0f229e032416f887d1ab615b479f40d380b23cb400780571e2a3af4176914f02a9030e02c8f2d052a00fc02b8f1502e6016c79e83e50986030c75e81c505da21548a78af51e1e56540e98f168187030c068c1e91e1d030e02c8f2d052a00fc02b8f1502e6016c79e807900ee01ec03e914f01920b7c43e80d10ada14ac79f400f80b23cb402b8f1500f201dc03d807d01863c3c00781c501fe368400180d31e4a453c16f852b01a1034e012852b20cd003e1cf80571e2a030c7878af310fa23ec4338879007a05cc11280a71e6a016c79e80591e5a00ac1f28f651e8a036479280ef10aa509c79d800f0cbe0354249400f80b23cb414b8003014e3cd402d8f3d005201ec13793dd05be3af41af800f01a503be02d8f3d0056130ca138f3a81b30e7c02b8f1501863c3c579887d115600f40b9805b1e7a0164796807900f60f9414a823b32e6095c2b686931d7a197c79f84c32d523cea061c39f00ae3c540b980a71e6a016c79e80591e5a00ac03e83c31e4a03640f48ebd05da65cc4d788a90986219479d9647018503660f481c4814f015c78a80d901de029c9a78f0e814f03bc06c805900ae3cb414c8f1502ea029c0ed81cf1e423c5c83c8126814f3af401d80d900b63cf4015807d03be07440a484c909863d1479d849d284e58bc2858f250cbe2704053414981de016402b8f2d05323c540ba83e511b103be014807b073e03bc792826d02920c3479c83a502ab60f4787414980f60e7c01480ef1e4a09b406c805900ae3cb414c8f1502ea016c79e83e51d7a00ec0a48f0f13260e944448f390602000c07d92ad0782130c7a296bb1e7505261cf983c81df0e9c1d18f0f03d63ce206cc05b1e7a015c78a85ad1e8201f403c941a814f0164796823b00ae3c5403b807b014e3c3cc1e839f2b16229445488af10ca65bc6ce83210702000a053c3a7269d01c62d680d2801f139c14984c7001e0a5c14a8f3500063c9408b89531e2a16b403885951e76148c86e407189ce045c4a98f15023a1de47908d3b24c6029cb8f85170701003e2638f2102f2074401d83e505321a4c42a887d15ea454403885951e76036479283a72b162dc432f800f2ca652ba06cc2b50cea4374a13850b006e50944fd407187ca074479081790076215447b8af50d2621f40a4885b1ee601c4792800f073e142c15a80bb05be399c13a8f3b0cbe124a06ac59501a71f9c7a040c987562bca053c64300eb2a0479f401185da0eac008407388ea010402982a100ea23bcc40855f01a9017602892d48007000c805842b1f5a01cc85180d30b5a427406490a5039a3f84053805d10dd029e2a4815a80bb000c80580d3014e3d9c03990a308563eb402e8879284617745a740d3814e3d9c001900b151610ac7d68993269e22140e68af510f222440f281e31fc2423477b80991a2e268c9749083211e10d40f392b71e6503260538f6700e6428c001900b08563eb402e85a91326221443c81cd03ca3f848468d1701b2420c60190a0814f000c0ef900a80e7000c80581df1ece07948468073210610ac21140738006402c0f181e5039a10ac7d6805d03be3d9c0b881952296527cb0e80ef214228648a0861715a244f4bdc96bf0b46170c7ae406d821a5862001c0d3214201cc7f0805d000618241ac90a48007000c0aa8fad00da428c0398fe103a63d9c0cb80d32142029c77b80f900ba0c4406486410452288c1b985ef16ee001c5b140c9800605547d6806d214601cc7f081d31ece065c0538ef701f2017418890a503aa03240e58007045217bc51141d5800605547d680731fc2074c7b380a71dee03e402e83110c76) (q (ReplayFast.packedGroup 6 0x10346fc881900f201dc02c805500f601f439d87cf0cfe4c0c50284570692008c599800f220627aa02dc05b00b21d2c34e400f80aa003c190804b00ee01f416f836f0a8a15ec0678d150a2d00ae015861b033600244e481af035a29045378a77037a250c4dc81b6837b261c31a8a66836f016c9069233150a11648808a0482670764040402b839a27240d68a412e4206bc0cd804b03b200ac30b80811f1100ae0048a6f08ae00ac53b92330c3e24f2015c457161649bc30f84690f362832004ca9d001220fc13f81b6804f1c540994009953a012c02d802700560154ae58cc1037a15c430c80090b221ffc3e181f307fa580a0dec05b00aa3304ae5874f3262012c03b8027005601f42bd944d036e185c291861b0c7200242c881bd0ffe49fc3e2883507fa0a720dec009009601dc03e857b0a16016c02c807b0da208ec0de8b05041641ec58c41bd801206f457f8ad3041e2bea0dec9d100aa003c025855b00b6015c8ee803b01e259b443281bd15da2b141169128837b016c02c8057163612f483d8273037a1aa4b67423b8012016c02c8b0b163a2b8456585dd20f5083e35082728097097454e804b041e2a341368281152a1c9c11d428194ee097454e820f151a0a34140828314dd0a363dc8a5e850729dc12e8a9d041e2a344568a670c4e0e4a136ca77005601f453f826d152a1edc1408a6f0c26295c24f855f21be123452f428180b2187ca6588b714ce1f3c8ec8a8484db09b4229841484db01dc02d805900aa01ec1c180031f16376212ec20f009609b412e89dc84db0e4c319826d00f201dc31c823684db001c1368b7304ff18e44e4427380b6016402b90f120f616b425e426d969e097631c839283ef016402b81f684af0b0425f420f80b60154107861b0aa108ee3e58029005645043e484530c2e5c72115d58b28123412107d20b0096015402d985d0a060a0c361869f13cd012e1c9820f100a08ac421804b00b60154303985c845f0e54929422b872608ac31889c884570e4c415820f2de2186c02d805513a6273c2a9932b09f2272a107c20f04562a3453b883b045e2a7430b83930c3601dc02d805900aa01ec39b823b07063e2c6ec8f3120c6295cc2d897f220a62d490698d9065628248ec8a068477114c30a8a570e6e29bc27880ef0e1e016c02a890d12b61454c2d80b706aa3da2117c55f0c2e295a115c20f10865bc44ef420f8726210441f8acb1652016c5258b1d1616083c570920b00b6292c58e873b0f9e2ad4c18862715e1083e39d805b00aa6174276850325e62bc2105cadf0bba2b1a0fbc403055d07d60e698cc83e720ec9bd41dd90764e920edc587100249fa0e8c4410cc9073e1bd96f70005072e80a81ff041607ba0e2c731059a0ed2017c02f1f26102412e41b780aa016c1c999331f1106ce39883b505a23c120bad385000e1fba0adc3cf079501163148613038a056c0ed8ca1008a552484b8d8327be31aa022c1db03664ca4281815b0396328484b8c5b17de0e1c54a87fb212a2004316874f18d601140038d830afe17740ba82f50c1e163c69790a90ea2464464b848d11e643842da8fbe808b31ac3a7862d0a062a544008587223e530c3ca81b703a601144f887c503a21572022cc9d0e6a1f0462d8c97008a23ac350848d09fa25620d9c50302b6076c6509097152a2fbc84a84331002073c316874f18d653e43e081dd223e245498c900f204a06cc74f8c9d0ea20c5439a91910492325c350895883bb056c0e785030c5a583cb148c6b0e9e076c650909718b62a5484a8801000e360c2ee90db160212340d798af192e0bd42c787512321076e580862f02b606bc54a909500031c94400800108dd073e84a815b0c2620040e7909719421c943378001059a2a5458081d58a0606bc31789a4839f073cc578b00839f07540e78b0083ab163c84a858d0b0e00243a895490cde210c58085870c5e43d43108d82839f163c2c6815b03964254219862f2ede0e4c92a87510cde210c8688b73046a07fc0f196bf288e0c6a0e5cc3102b7056c21b81cb2a76073c0b48c2e83a3403c25b8d4f1981073e0e7815b086e072ca9d870d0eaa4254316874f18464bc44d489a7121a256c48f86290abe23740e887950a42360c9618c2a83a330b4988869f0aae40020e7c61322b9072e0ad84371bf2073c61781cb0c5e2c020e7c15b0f7618a44568d83038b05d488f415ba12a286c5f78bdb02aa2f94400815b0a0612ac5db81c53106116439f81cb0c36209c4d9884f0c2627cc8ae41cba12a2004392800102ea11ba0e2c15517ca056c0b4c62d23e9056e0aa8be517de3a145ed815b31062fb458098af0c52161c4568be282b72fbc5f6862917c2056c0aa8be51002286c84a862d0a061d3c309915d02d2464416889a502eb06bc58041698e1a52244d3891f17d263bc961869f23c64e145f1415b97da05545f2880117de4254166815b17c6184c8ae8e85250226a455285030e9e1e548c88beb17d2556ca4b415ba12a0b343148bed02aa2f945f7870d10023a145f09489134e247c281874f31be0ed48c887312ab505565f7862917b63a145f0858102aa620cb708b0d16022f8c3e7863514d22faa0aad6f11601052621984150c5104ce2c084f125f103be30f8941136e1e4c2fe401989921a2400c84ac81b305fc07f934681ab1f1c96c8feb2e06) (ReplayFast.packedGroup 6 0x114c3fe831d891a1ef49b9866d049215f49b142f7859a4c6a0dec12d08a64e4a063c031005a031c0de42cb8f7a4a642cc426590c631ca130c12d08a60992096c12d2dd609841ec812c84c30bdc09682cf073a1854156875508a61cbc3fe8ef3063a50dc9d882b102a23aec02b8113022e07bc0d681b50596098401c865b00fa120431d85508597114c096839d055a1d5417b87fd1de64ec40a89437059e1cbc18e82b100ae044c0f781ad033609241aa82cb067e18548c3941f04e24c8c01b84570cb615f42c8838b074e10221c5c70f0e160e2c6268fc31959102639b86711bfe260c4bf87890f9e23f48828669104e2dd48ec8cd4874f115c34f83a70d3e579c657926f16b50e9e39b95e7169e616c4bf927329390e2e387870b1951016e02d936c85ef5efc09642cb825a114c39783950596092485a42cb825a22040cd82cb067e0bda1adc58118d90bde30a86fc859704b419f839d0c2a0ab43aa84530e5e1ff413397f50cb65efc1ca8881216a075c0da82611de600e403e94370a3a120431d90fb0aa104b61ad8347077a0d1c1ad8c6d068e0d6c156861718662fc462e8c910f8213c42af812d193202e497d838b0d3e623a096cc91055a31742af8755074e2f34165936d08321404282840904c200e409696dd05ee2d621d3cc91055a31742af84f10e1e1fe439c82c70726250495c916716b231ec30d8423193e5a0c4bf816b0eb6175cc36434788a60e9a17bc0eb08d24dba096c453082a1f0c30b936d08320ab42af870f09e21cbc1d387fd26e20d5409692bb090e58a428896811216243c8e0898922ce616c30d855101d60d1a096c3550bea1a7c36487e10ec20bdc0968981046647248b3861b02ba2d8a20cc2ad0eaa114c39781bb25762a0455893708813114c397841523520c743f181e91ec10ea61509092825b04b409b81ee87171a8405c435b875218541c5835b0c2e0ab420484f10f5e31346298bdf0b02187c3e083870d062d1c2118c56881310246268bbb18a6160422c842a8813102439b8c63177a03bc1c9985518c9102639b92f30812187c91e80ef0726218c22c8bc488131c3c40c86f9178631c45a782c70c6a44345348c8a875318541c5835b08a61cbc20a8617055a1cdc204841925e60ea421680ef08490ea63d78c4d18a62f7c2c0861f0f820e1c3418b470752315a216c95b121a1c3c28a875f016e0d549b8442b8c3e46545c04427944a24c2204c61507160d6c1568737081213c42af92f3084b2d3c0588c708813185c3d780b1168d0d6e30b8c5106b631841568c7d0abe4f7c204441989da4db2204cc6f01622d321d4c28f28661f8c2c4435b8c2e0ab4628835b0abe31f21adcc61055a31f49ef8c6f055a1c3c3748c610e5e1cdc3fb82df17ca2f043e083870812320432887cf23b626dc4da89b3121a256c4c788df2952616cc6a858308321a7c1ad8c7f0752121c9f585128813108c5a6438b8c2a309c611838b0812109430b82ad0e6e109c61687cf22663082213d3850d3e1ae46108ac116a10e2e20484250c2e0ab439b838b084630b2212c4530e5e185c15687370f5e13c48b392f3128230dc48883931871108e31a8a688717160432887cf241a44cc4da89b31486291c5ee8daf23920e241c59365316217f2204c61f18510ffe30b8c20855b0ab44078c8c87df01f433643e392da2d621f0c2a907dd0f660eb8880879f1f1c32c426587fe099490f43bd8c2a321a1dbc61718b90ab640782ac875b1ebc62e42ada7720eb463484530e5e0e9c30b8c590b0213c4651861f247a6134212894112860c8416589b9256a483415643ad98d25bac30b8c59194648f422b97c8874f20ec20a43a5825a05421d1c187293d0e86333931c872713c42af9456871f05acbb5438586f6000a157c18b055d0cde39f93c0805f10d419b4009801200ba0d9c00903650006004800083ab00240ea40d580120352061c00901850cfe004833e870300243d9437380121e821b8c0090ea10dae00486fa86c7002421f42e980120ba217ac00905e90056004801486c3002435f435f801251421acc0091ea90d460048eaa8693002473f431b80121b12188c00908110c3e0048484861b00241b842ff80120f8217bc00906d50bb600483bc85b7002499e42b38012627a144c00905110abe0048dce852f0024b1b429580122bda146c00913890a0e0048a888503002489f427f801244ba139c0090ab909b6004911681630024058426b8012435a12ec00920a908ee0048fc8845f00247e2422d80122c8a0a9c00902a5086e0048fb881bf002406f420f801209aa105c0091f0907de0048f7483e7002478941bd80123b8a0dbc0091d7d06c60048eb481270024758407d80123a3a03dc0091ce101e60048e4480ef00244c5405b801239aa02cc009134900e6004803880af0024049405593321d0c417917d0ae2002416c82db08865edcbf1935f088a074c0d88d6103ae0cb401c844f05661264137404b8e6e0d82015c621316a3b92014c70b31a9009630f854d0c89002600489c8804744d441040098012012c03b807d0046016400497f50056595c234800900aa00ac02b821b0e421ff402580250052203c29a853f05ba0ed202cc6170af5008e004804b0c2e3e24007c1e50101002654a80091482272422f822e8013016c542800903ee012c50d83870f76))))) (q (q (q (ReplayFast.packedGroup 6 0x5f5415c868123fa0b743eb8d36827f197c00e8c6d0136185caa485710e462dac0a08bf1194a30cc63d871310120e1c30e89a70daa247c74498df159a1aec243864d027e63cc06797e68283197c00e809b18da185c2b884f90bea2ec4a7997d5019e2fc405b95490cbe2dac6528ba118661c4c40482c3135222f4773413b8ae21d1427c87230aaa3fec005842129e6113cc7c81e30625029602d8ba08137029404d801d067e30ca052c0a5027602e209fcf772f49029604d93a11865026e5f88ca3014a1034636865f16d60074285813b24d204fc66c8bb5161e026a09fcba1070e160432f82510586050489b8927082e067409f88bb117a23f446789a927064454998804307664b2434f8cdd0b2a1d2c34b93852c2e129c66788a70b7104fe0a09137294e0b0c128870b1dce0c14922813f10d223b422d414185860944385838712ae22e44669145230a4e0c92283b3164e1aac356814105c904ee30b801c8173210c0e740a580b632945f88ca318da1c4c21b865f16d620244d089ab10a226b400e8b59014a44dc21b8a53070e1c4c067805b05be142c32787f915362f3416396f9303a4cbc22b819d033e17e474e8c910172009c125823d311a195464f869f31b502e644b886101823c0c78581eb0c6a07947638c7b1dc244a42b2993e814b00745ac80cf00b60b7c421851701d634540e48d3a81371c2c40489a7119e26a445e838704a20b0c58f8d77248a0ecc35586ad1b190076636813b003a0e7422382cf00b63174278858101721a7c052865f072a4b740cd81b52e86250404d92b50e4a0c1c66e8ce0803b0074619409b891a1efc32f8941127e250c552891f13564ed42cf83ab13d9009e27a84f71089007609d80b9014a1efc00e8661004e268404d805b291e32d204dc0271342247448580b9003a198c052824f0cc200fc1c3813b05be1efc32f84f105e631b42c093ab1a4a0bdc2cc851101fa0eac26a82cb10aa2bd4ac980bb01362512165c05b164d009e63680a5017204ec00e8c5d09e24704331824b0cc200fc1c382df0f7e197c32787f90b02459cba188a1033a067c16582ef0b62169c32980270b32248448f890d134e4eac17980fd2b262c9cbce42ef8596029405c813b003a31748e09743033e06741c387bf0c9e1fe42c088a109e2198c1258661007e0b7c32f82ef004e16642698921123e24344d393ab05e603f4ac98b2710ca23c442486530d0e12ba177c0a501720074330866318ba47048b382cb09e2197c1778511121a26a41798ca485df02e426a80a5070e10343df82ef02820bdc0c1892511a655241d842ef8c7a17ac49788f50c490b2e02d813a803b3174177801d0dce1b64052838702760b7c3df8c6d0c9e1fe42c0848d013e347c9da8d2131822284165895f0b4e243c491851105ee03f42138efa803b0d6c05283870f7e193c3fc82ef003a2282177c13b014a255c17793b518d90bce21b89ec85df0bbc02d8cb485df10dc8a2401d98ba02e432787f909e21c544bb8c6d091a027c9da8d21318200744af84d50b4e243c28880fd0eae0c7a172c2c3086a0e1c12887170f7e216443282e5027e0bcc45d88cf1b1a0eba09fc13f01790b961618435070e094438b87bf167245940cf80bc827f10d404c84f7063904ee62e8c6d0e2a02945d08251013e324205ccc5d064602943df864f0ff213c46368581238a12346918ac1236602e4292895712be157c8e089232e86349404c813f027616942d3847911420e1c1c48b0f312104ee63680a506461fe42c08d230a4a1efc27880b901fa157c26891b312ae4704ba1895f1246349417b848d027e02644b088bf238a193c2f58937125e24c447f8af50176094409d82ef068e22841c482e5095e11e44228ae5164247b450842e5a366255c38582e4868f46cc2f5893712ae1c2c3ea82e58e6a5a0c170974082771c2c172813b2d061f52191cc6d18ba160405287bf0c9e1fe42788d23158246cc29280b912ae257c268863d2382248cba18d2505ee026409f8323126a22542f585a711d20682191c0fd122e15aa17bc581091a34940be8598814b2ffc5fb8c1705ee176c052861b1582218c34f8c1d2656307c3e188410fd10bde5fb8c170b02197c5b580270a4a156c17b869f1b62307460f87210e8a21043be40a597ee2ffc60b865f16d6123427885db0bba301c191863d1b62029460f869f0f864e143f48c1b10821a8460e43238cbe305c5ff85dd180e17445fb848d0bea218c30c8c1d1082439218ec58105860e1c20b88e51286180a17bcc170abe2fda15ec73709e20e4c07742ad88ae49ba132c35717210986bfa8b4883bb13e42e941bd8c3e2d3a0a6c6c3057904b62bb8310818f1a7c0ee405b8c2e0d1c02d8c5d025a1ff415687550e5e19b4201805b08a609841c681bd03d20bdc0e986170f5e01f40638a2f1b75016e096834708a64dd402d81bd027a1ff4636831d1931016e15687370fee1c3c3978453025a06f40f482f70c2a1ff402d8c6118c613c42af92f301de256c3af83551072031c15f981707de32da02dc2ad025a0e343978453037a07a417b86150ffa0e2c201866d00b6053463f855f27be1cdc3fb870f0c3e13c4c18923d04ca03bc3c8845712b625cc8d18323166d05366688991169e33140d5807c80b704b43978453037a07a417b814d00b50e2e09681bd027a) (q (ReplayFast.packedGroup 6 0x15c5818f3902124232088c0ab01ba3dc480c8179007a03cc114889d0fce433c7b2818c81bb57947f480631cb204a47958365216e3ce406c83df231628ac839839f078642ec19587e720a2433c331822a81b34064855817f0c5502ae031901901e643240c080ab030a5c2479595c3042642dc7f482291e72225c44d8a732482235c194832b2bb6423483990c307be07cc85596f5219d02ae86484c72032014c03180f31ee2025cc918fe9023e0f748c197ed203203cc864818100c6648c7f48229112e490485b8b4f04263ce4aed8e5b21860a5c84640979ee200f480c90c90302025cbf6925d014742ac14f80a2812f40640c085ed0461018e80c80f30b4617142e790c9217a060402984c705763dc401e8097215603740558f0302220364846806322462afcbf640a381464142031cf712192131c72c850b02625fb4291852d0a3e430c0318f3906821752098c1810dba179a088d0c9098e014c80c8181254e04442a080ed1e72142c291966d21765fb443288f9059d04469538541016d03b68558f71007a43245408117219e0a9c42b93a7128e5fb4be694670cbe1d5435a40ab812e42ac15d8f71007a171486485cf217a131c0299019030203cc05592a70a823ce429581d71fd22c0c8468a81219e5ae44388d7e81573dc486484c70b4602acbf6852f157d037604b82bb1ee200f480c80f302c209c2055d263023e0a5204bc097052a02ac72c816b0bb2025c15d8f710b8a43242e790bd098e014c80c81810b4603cc08f92632fda14bc3e385eb126a1f743e290cf0946276c82840ab9cb205ac2ec87c7012e0aec2e290c90b9e42f426380532032060407992a70a823ce429581d71fd20274055800312f20f7485b40ab8312044414190cf1ee20a5c5af97ed0752414204bc2bb1ee2171486485cf217a131c80c81810b4603cc04b8209042a084c7f490b71e7232c406e811f12f24a9c84682972fda17a204bcf030b8a02ac953818905763dc401e85c52192173c85e84c72032060407983dd0a8242dc1ef8f3920e6025caef897910e2423402e81f3219d02ae80c85c521920aec72c85d90f4a3c0c0c081ef07ba04c405590b707be3ce41659072815718246d280ab297a10a496980ed0de61754928899500050a8682886a3231503ce08080f30542430a15dc5cb1cb20ace336918a8543150479c4285830a396414c82a7053e41cc867905115d217ea138d0ab0b8a43242e790bd098e014c80c81810b46037458192a7211a07cc90282a7219d02ee2688539218502de79c90192156025c05b8003054605fc07f822731ae226444d832715ea235c83980bb05be011ca77839f07e90496263863f217a14e486640c5824a013c080947480a304542bd82071e0614f485e8541219a16cc027812502ae222413890ab0a7a42f42a090cd0b6604940ab8889120a341c85d888b11921d5410380c51502433c26484a908e60142062cf030076000c07d82a317a229741b480c5073e433c023824b219109c61af8077219e000c15288d4840f078c1388003202a14f485e8541219a406407f8285306a081c86442858006406407f8541219a150c16f8755131a081c864886b050a42aa103c63f098e081a14ac1d71fd109c680a8e5904e1071e72c810101fe03cc861908d1e72071c80a827185f20c2c20f41c7820214ac861412fa03242ac01e918c814742ac72c829905460a9c839908d219e58f419d406980a60f942a490bc80a3137c24e400da1863c0c0c9811311f6003486782bb05660a5485e90bb2192143ca01801983be3dc2006c8fb120a21cc45a90c31e0603f403b800d20a20a84097805121923dc4ad68fbb038e3fa404c80692176135c85e95db1e7250042d183df003241ca034c8672c49003634f8f03218601dc15b806909ae00341e1807500665172034c86721863c0c07e807700d2138485d850f04e101a685e869f1cb201dc27580691ee220740518679149101a686490c31e0603f401d817d07823d9483980bf10ce21cc78180692bb60b7cc788f3884e357ec05fc1cd1fd1003647d886701fa3dc426084db09ae432485d97ed02fa143c4b8849513d202fc32f800d05be55bc8b9829b20e5014647d80fd00ee130409790c902fa56b44ed8fbb00a206361ef9072825f130426d84e1217a42ec23a850f092104ae08d8ae9090e396408982952192133409597ed04e242ac0c982bb217a0f4c7dd85ad275104ae14a90c902262ba41588e59031a04a4095812f13c607cc7dd8fe92c6642f486183390b5a510479c4271852a43240c183f3099a046c0168035047e121c1588f7105da5fb4a7782710606197c17790c305e6142c54042f3a8921252177cf03047e09c432f94ef05be513a172c90328210b3e23a84c3091d01e61588078852f0adc14b42cb865645d214bc4df022e254a127c4c10be5088608082208497138414a96bb278a0ad401b8241052e34ccaf0423d87ba0f7ca1a918a833f1f143954141935226dc18c91fa81cb1d341479101071e0d4c25d80e5045d04fe8d68e37104104ee39481dc800b0404002409b8e9e146a00ecb59003a04ec19f86170136121c5f88ca5137e2e8204dc01d013604ec39184f90ae263e48f4413b9922197c00e809b0c2e55242b8874509f21c8c09f86350ad21af42aa8ffb00165fc409d973b01ce10841ac86650b7e) (ReplayFast.packedGroup 6 0x3dc401e941300ba06348554005801a40640c085db00260054866803b2fda00fc85e84c70b4a2bbc497893511fe245c25784a908e6503c00290c2807f465c883885d29e2579a01dd3772315004e72c803f002642f42e6803b00da5fb48c581290f8e0ee43f6406d802a43340069019007e432431f8c6280770054866800d203200fc864863f0b4600ec28580630a46430a031c18102023d5a01dc03b0027003480c803f2192060400a90cd0c7e168c26385eb125e24c447f8af51a0e12a485d84730026018c86184df093a40642858527137a3c0a031c5a3007e4324263800d2032060400a90cd0c7e17ac49788ff095e12a42398d07217624d448b8005820200142b585670d52142cba890ce807f05ac01f405381f2071c781403f9cb217040c5800d203200548668053007e190486184e5009a42ac05485c7217a19b403187db219e01bc84682af022e458ca7682b120e6451c3448b3e80c7062c0069019051a01bc0014053801a406472c817f02f242ac7b8816b02dd00fe2e3800d2032005472c806321862d3c0368fe914d63ce401f80ff01f2423478185370a8603ac340846306f500fe03190c30316003480c806d0b8e42f42e0803f1fd229ac79c825b0526042c029925d0996132485d90cf0a460a04664406d969e003480c82051e72074c0eb8e151ee1018e2d185c700c642f201fce59007a00fc1508f7080c713140069019002a4334110889f112e142c47f96672c4642ec2399758808f003480c8015219a00d6320863f218643242728d1c801b077c0064019a75e073a006c01900c6005401a80bf21923dc40be85a321861344866863d0bd624c443c8af5126a047cbbc9263073e078cbf68f0314b603f4954800d2b26142c02394b7094619dc33d40638032432400a811500da3fa41d181f903be3dc4034817d023e051443d80630139020e29e90bc80c707e40318f3880db07c41d14035806a00648648015219a01b4861863d169d01b61d1803591623fa400c90c9002a43340fc83e51e72077c7b8803d02fa00d4861811500d23dc408f90c902fa051443d81e300c63c0a034d7ed0376148ca3396290835018e43895a8807758a485e40358c7a134407b8d7f03c621c443a8f0310b2246c0e482930ad60b7c1ae8755317e423200cc01902d601b400c816b006a07347f48f03013200642e390bd0b4600ec85d8d0709c6589201dc0190b82171c85e816b1e06077c7b884c51cb200ec026c7df0af100ee01d90ab014605ec026961d1e7100d6a5090c28033061c00a801902da07e411a938104b900664588fe9030e00548668e59026a04a47b881e302ca0f3c00c810727f6265c0fa8b6280333c0c79c95a91e063ce407883e5006621c4437801915ea42acac9935d05be36240234019807a0fcc0bd8069049e216200ac01503fa018c85580831fd200642e291bf2b6e3dc40bd964b217a014caf190c300d200d40368f0280d342ac14c82a3054e0a7c0519073211a433c828812b217500d606b8e6f2175006600a81fd003200d478180fd0746430a00cc0191e0600d60f180148033018c85590c90306020c7f48015030e07f400c90bd0b9e02ecafb91bb02363dc429c90c3006a0b9428790bb00d2028c42d4035807642ac86481832fda01a42a480a32c523ce442a850b2d5500660418fe9013200ec03190ab2192060c00a818703fa567472c8053098e00d46c0869310ae219443e89472b2602f416f850b00320acc7b897ed2b825de4828839f21ba128ca7790cf0cbe41cc34486b08033018c85590c90306131c01d8053006a1a4c43e80831fd20054a088018806b020c7f4809900c642ac00a818703fa0a8c153828501464234867803503e6430a031c3df20e60f7485b80631e7200540fe8e590bb2025c04ec1e31e05025e19587c70a8a5bcc16f88711166341482894d51b1219cc11c90cf05365202041c1cd0029018e13e8014806b42ecbf69498802b40640798063012e005486492a7024a00d4c9183dd1fd242dc2a0818903023ce404e8979211a0a5c0f990bb219e0104098951b10e201740c64035a03200548648181006a3fa40418213015718ac79c4083806a3fa48559019012e005495390c9024a060403180f32e123dc40f7803d0a8214ac1f28b03211a03b454085dd219e0a9c8494035812e005495380631cb20824ae181d70c1215047818a270c7602dc1f3853f0106265c9d88773061d0056031901901e6579400a836504261524adb90bd006a00b405590ab00a640647b88179007a39640f794292da6566c85d8547132e130c31d8b030c26258c84640ab802a084c72c87df0bb10056af28fe9203203cc79c809d015642f406e8f71007a05e406c83dd216e25e4846801521861314aed88710fce0f7c867805d20e50366af28fe901b23ce2055c18b00c651fa04bc063203202ac85e809732460f747f490b70a923ce40ac8179047a3dc20acca7302630cac0c64097815642f42a480ab217a04c486480bb203242ac0bf806301e60f9479c8097030a3cacae190b71fd208a4539889b06420cac46b90732dea05648674131a03242ac0bf80ab217a03ccaf28fe90452225c92085491afe3ce2088c5491e7102ae08890ab015657947f480dd1ee240640bc803d0316014c07994f70452451c44b889b2482504caf190cf218613a415a84c52bb6))) (q (ReplayFast.packedGroup 6 0x2d32072cb59169e06f405980c38c2e2d5a059c7370e1a05049f298a912b6115c4b687cf01862d4a02ecb4901ca185c5ab87b93196269c48f8613169a160431995cb122a115c534805d0bb602bc3f087e501da16642ce8b3b090e04f41e4935304924bbc059405d96ae632c4d4895b09f21d3c319891508ae03b459d979b2ea60f4434f8b3500ba294459540ed873e5d4c76d40e58c2e2d3c5a585dd1682271c5ab87b90e1a632c4d489a7134226ac45e895b123e233c8e08851278603945958add0586184c5a6861d0bfe485c4c2912905e2634436f85631fde034c1268d4281cb2d5c3dc98cb134e247cc6f848709f226ac4288731019e184c2998b4d0ab6187489440dd91c217e420b40d9934e26d498640d7923a247c88289a72619031693593d12aea0cf4392851c817f1bac4e640bb9bba000a05bc1b9047502ce5a8988d16ad02ae391853281470adcb6b409f89aa17a204ec77d0e4a48da04bc2ff1319024664c8c8718da4b9462e40838fa2161498589a1101a1b4c36b92f280ef17743e8861f22761e1c49486df30ed01d64e0814d0482162cb6d407186f601c2039c455212a0012037c06f01ea59ba037cf2f01f63ae2036c0b32409002601b800880d30aac63b406388d2039202ec7a90365014e38a809e80a30c54423404f862a343a020c5811ca100ee1e68d02806b04e413a40139da21122008c0b10511003604287ec800b00d40068015219200147dd80111c4616b485e8111006a03c404e4011806a00540028fbb00223dc40b88ceb2fda07340f18fe91e0603f407890c31e72137c0094035802a43240028fbb00223dc408e803500763ce402092a7009e17740f18f0313ae222443995a8809f00147dd80111ee204740b88145000a3eec0088f7110ee220cad3404792ce07ba020c03b1e72005486480051f7600447b88041008e42f42d681a6808f00ec01a8015219200147dd80111ee214e48668e230c7e406408a806919d5010601a8015219200447b880051f76177c2f18cea807700d400a90c90076433431e90c30082131c0414041802a432401a803b219a18f4861810b0c7e40640028e231f7600447b88171007a013c02397ed0a46503c020962908e6213435290bc808f005486480350076433431e90c3021618fc80c80051c463eec0088f71023a05c401e804f0a7a42f40238d0721760104426888313ad011e0028fbb00223dc408e81711201010626f805080770054864803b09a21504861403b806a00542a490bd0a82430c9538201039a041c7f481e31e06010401d8035002a43240088f71000a3eec028811d02e200f4027809910b6011c239816680a30a4c051819300ad011e01e96cf2c91010608398e2807700540028fbb00223dc40b890bb2fda143c1724035802a432401d90bd098e00447b88035000a3eec08e926c807700d40028fbb00223dc400a90c9008200ecbf696290a46430c268852f1e06142c0b885eb039a24c4b3b8fe88083004400a803b2fda4324b1485232186142c0319018807700147dd801119d63dc201ac0051f7600447b895a5002a43240028fbb0b5a42f42d18011007e5fb200ac015000a3eec0088f71006a024427084db09d242f4ad390cf218600147dd80111ee205c401e8885111221e401d8f65150629748399051215608fc579839f00e900ee08080fd013a406201ac015218600147dd80111ee204740b880351ce6168c0ab8889008200ec9a74041800a3eec0088f7102e200f402780770fce000c867810309a61b0201dc39f000a3eec0088f7102e200f402790ab228e01e4001810305461a4cb3184d32176092c8674035802a430c80c8101006900560028fbb00223dc40b880151fd200ec11281ef0a56081c055403ba032139408a819500ae01ec14980051f7600447b8817121565854ad34015839a00542d180051f7600447b8811d02e2055c44188972032075cca08f02802b00543e1808124b644f4ae74015802a00ec08a8cec807740640798035800a3eec00881051ee100560eb8f03219a073400a90bd2d3e42ec0eb8f03203203e427280111ee200147dd8e5927023bb48558035219e01bc9df82fb0a76000c1cf91470b161b6c5404035a15600447b880051f76013c26782a7025d005680c80051f7600447b8811d0b66553444188973281004e29180508023077c80c80150022074c7f481e91e06004c86492a7000a3eec01a85ad0a7242f201ac0f9000a18dc7dd401381f20014acf8fba802306440028fbb203205cc00881d303d23fa478180f927ce08a42d18899238e380457a90bb15ce430a008d01900a6064400a80051f7605cc72c81d300223fa485e80350be6471c70084c109d242ec86190cf008201cc828801321560a9c0624035a03200147dd81d31fd200540c88011217a05cc2d18127110a22240f48af5120a3c0c04c8a0b27e2142c2fa861922825ee468390ba802b40640028fbb219a0054320863f2186432427281d3032217cc7f485a31472049c0f48f39110a3c0c57a8a0b0a1660d4040836c802b40640028fbb03a63fa40f48f0301f2567a009c3f928b900360299018800b00340028c62801b004c02340058026003480c8015219a00d4009800d20320014864818b227a4e042f9915f0982139427490bd21860404006901926ae462c7b881790452226c86793572316) (q (ReplayFast.packedGroup 6 0x194a5388e3154a22f407b897280cb1c5c327843505860e1c3fb845902d244dc4bb841709e613c42778173023e068c44988d702de01944ae82a302e905be1c38435058644dc20b811f0346224c46b825102de354c153817582f60fea0b9c2510e2e1efc1d9916511a21434184416f807a047c0d18893112a22cc2e4865510961854536416984a21c5c4ab88b9119a252c9c191151dce4a749228043054a143c822864882c3186c02d8a7514e22e5c644825102c230a4c9081691916333431a8c8d316631c20b4c05b172e29d4538876a82c3185430b80ed04c101060b280fd00b60e7c30a81671e0204a40208c811936322c30b82bd0f5d04a66388c6f18ee0af40b0404181fa0e7c0b386150082186c0b08129184e31f46418bb304c104a60948c29057a30ba094c73b0f9e44cc130404181fa186c02d839f070e04a40b280410586059c7808169191a31c464587110ca2185c88487ae82d30e7c02d812902ca3c040b3861b01fa0e1c0b486510f9e05b463b91fb136a36bc62f416d8e7619441c3804105861fdc30b87af09e21c748cc416998ea326c3e898b513721eb4633416790821b0c8fe81568083016c5c987d117221f04020816723f62e6c6668b9c82cf161434141658c6a004a094c1290c2a61c20b0c6170759056635c869b29de46a2094c39f0a1604a40abc05b0102210436187f3253e02149c084e11ef104a600980fd2772185463e8c61176618d463740fd80b62e8464880130c36185464381291866112c0d6978f0c2e152c5e696f718ba328c16080fc825331b430a8c870252004c02d839f070e18d463d8f0119221f0464f8e890ca24b9c1db4147872a024a09cc7330e6a28f464f41378ca21cec50a41358c2a309a098c05b172104be3fb910526722282095c6e9184d04a630a8c87073e0072092c6151729046e02d8b92822f1f0c918401d803a326202cc37b1daa000a019c033005a04dc02c4111998e00e2085c0690005041e1928e0a817f1d1c3c096b51f0202fa07fc44d06f103f639c814681ef44542868ee681eb08fc1548a790d6e09ba079d705067d03c65e680f10c36476c5e38bc30c4229a45df40f1a3b62f1cc6c882517921f4490c8bbe81db322462998c118f90396072845f002503969c981d32691030e205814f197902ee3e393770eea1fba059c95118de187c63d406d85624f42031c11729890176031838f22020b4c16b83991f6101561078c6480272d240098b4700aa2d5c5a7804d00ba2d4c0368b4b015e2d340b48b5925e21884c8d40af96922d3c0368b4b0bba013402a8b570f72004c5a394cb0c3a2d64972826b16a101b602e8b53009a2d3c5a4805516ae1ee40368b4d0b02026c4d88b5881371f3c586406d80ba2d4c0268013168e01545ab871916921ee440085030b0e447c129819b16b206e48e68b4107c612ac595866d05860a2c59d405d809a004c52596290fe62d4435d8b4f169201545ab8b47270a1c045a5404d969e01545ab8013168e2d2402685dd169601740368b511b621e545a6406d80ba2d245a7804d0bba2d2c35c938480bb2d245a7804d0bba2d2c2ed805516ae2d54c6589a912b6004c5a38b5326221a7c97787c50fd2210c319805c809b2d2402a8b57169e2d54c6589ab10a2268488289a912b624340098b470abe1c644e389c30c96158404d8b59108662d4c2c873704aa2d2c34f985b169a161c88f9385054a20040e98b5325de1a9c3e2806d240a1fa402683ba81372d2402a8b57169e2d54c6589ab10a2004c5a3855f0c8a186c02e945501362d446d89327169a1e545a5409b8e921f1435c973707b605d202ecb4900aa2d5c5a78b55319626a44ad890d00262d1c2af871916a64c4439a869f25de616c3a788dd0aae5d4c6ee4055969e01545ac805d0e4e004c5a3805b16561c745a4883b04d645043e58b550c2a112c0578b3b169a2d0474387c1070e1fe42c084f105861ae45a986510e6a52e43e992a5169501560598b5500aa026a059c01700bb2d3c0598b3b08a218545a6805d16b201540408b5480bb20ec02e40b3969e2d4402d8b2b00262d1c5a4825100a6026e30a8b4c80bb2d3c5a8805b1656004c5a38b4900ba257c1be8b3b321e1f2c30a8b550dd62d3460c886280bb004c5a38b4912464b0cae58b4a80ab004c5a38b49057a06f44318b508027184c02e8b490026607c5a68b59169e185c5ab98a90f9e2d4c8f6874b2432146c5aa884306f602ea009cb4900ba004c5aa8b4f169a2d2c30e805516b21f4498480c280ab13e45a78b4d169618742ee8581081a1d3c04d8b2b0e2201545ab87b931964b6c9639819134e26844a6891f238219142ce910b0aca05e408f84f7240d0156401872d266a1bb420e83b480272d245a78b4b169a0174391880309f207743a28477077e004c15f8b2b16ae1ee4a658b5900aa20fc1358b3b1aea2b0c5a8405d80ba2d54059883f0c262d2402e80b301ca185c5ab8b4b16aa1ffc3918b4f169a18749638929129a44a42ad84f904b2129c89d94d10fa62d4a072c05d16aa26c4059c05d16aa2d3c5a48b590c2e2d5c3098b4d037a62a496387cf13662d4c919905312d901765a78b4900ba2d640598b4b1576030a059c05d16b22d045a78b4901ca2cec3e083870c262d342c081bd0d0602cc5a98b5700b62cac21a822323da2cd2072c0e50822) (ReplayFast.packedGroup 6 0x1e00795cb002e001c08d400f802e04c4017801700b618540078b97172a2e2430f86170d222e3c5ce805b057a218c5cc402f814a005e017801700870104636402f802e00bc0078be10d2231a2017c017005e1cdc38887f70c2a185c6308c4d09e20af42af80ef121a256cbc3985b05c2048a017cc63002f185c00b80070c2a003c637809317c9005e30a80170f8600bc2308bd901ed00be00b854b005e031c278800f19222fc465197bf01aa157c4b58bcc805f005c2c080070a9600bc00787c310320e5430a844b2fea02045f18129009100be003861518e2045c22597f526e604d40de824901d9005e06380430122005c2c0984d12821c7402d800f17b6014c1618be9026e00bc5f540178122005c06e40918086005c063805b012230cc91e845108ae1a449b99435185e0af48b940918086005c063871d0b02001c3fe82c3012231ec228923d309a100422b845912821bfc5df81371baa31d2048c091015d010e0038c71022e02445a74017818e001c02d87fd0f8620ec4cb8043002e003c064866d08061f2c006919b0e4e217a064c05b0191005e3488017107a003c5f440439076265c0858017008620f40078c04821720ec4cb805b06f6042a029c581309a24fc48f894112d2243430f88190f7a218c24680532eee0b8c4ce8a37199a28d209ac72702a5031e0078007189e2f7c049c013012318d40b580b114d22a1a040c1b10126066c156402b925224ac8e489b5130a1b7c4fe40078c2a001c63e81170c2e314c27884510102323401598bb192100ae46280078c2e1854007800717ca18745f085dd0b462f7c48992e512822fa4486800f00b62e245ef871d0c2a2f94278815717da157c28884870485001e34880c70c2e168c003883b075a4ae44a189b9005631a4c5a8c6c80574ae48e0894b128626e430e85dd25ca19142af8ca3192a1f4403b983100561ae425387330d2d001e2289141018e1fe430b87c700b6001c6348261172231946268c23257213c41618941302e1cdc39c8c6d177a11ac07b400788a24504063861d0c2e168c30a85dd000e0eb404892e517663252003c4512282031c30e86170b4604d40038c94826b1f1c2d1923118b2001e0039376818f185c22885a30c2a318462885dd0afe1a446418bb3190e001c09a914118fe031c29241358c2a2ecc41d8c8682671c7412b4125936e26e44ad885130b2191434f97a68247605c6324117801e2f9a07ec38d12f903de41d946881bb003c5f840c986f661ac001407f8c4e3a82032d0d321aa18fc80d404980b6114447340438f8e5f7402480c8801f003c020d6f1002500be39381592c523d4a007c013001e0ef4007805b024a0104017800f0086185421a80b114d22f045838c808087003cc3c8041001e60a41c387fb073e1f4431086170c2a0eb46308bb30afe177464188f302ce010a007c0fd0bea01041c3805b001e2e446319863086a088c5de8dd50162319c0b68c5e801f003c07e8041070e1034017805b0f8216040328b97191a0b0c21a871100fe322c5348dd518e21be4372407f8ff619443e78b7d0d06263c06e4065805e010407e800f01ee01fc30f85810f820e1c3418065193503de03f84350c3e16043e0838702c21a0c1118065178e037e0588c7480cb0e1c30f84350446016c1cf8f0100ca29a46ea80f680ff187c2c087c1070e016c5ce81610d062e4c5348b9a801f03f402083871082185c03f800f00b62e5c5c78b910c3e045a03fc617073e059c6448c550c3e010a007c8410e42499404084330c2e04cc00780fd00820e1c206802f0f861c5c128927d00fe455c06f845923821be45de8bbb0c3e459a07ec39f01fa059c00e40fd99460edc1cf805b003a01047808c9f0ca204e4636858119221f045d0871105860e1c3fd84f10abe2854b4194b911c6242c3e994a70a2231ec22b84871749010602097f51865010607e97f5073e010409a812302ce30bc15e83fe82c362d44dc87d10c3e1eb2020c041026b5fd409a40418082187c07ed7f51851010602097f518460944c6083fe8083016c5cb8b8d0c2e152c0b7402f80b6186c00980fd00820584017812302d22e3430a86170a962e540b7c261171e218c5ce41698c36004c020802f02460944bfa8615184e185c61198c11841051631a8c2482475fd461540f7977e27fc5e48a03324260e2032c0f7178900be30b801301fa01040b0861b00b600bc5cc8b8f00ca2e7442086151722045c5ca40658e2a193c02d855f00ca2e6c90691b7005101962af873700b601944db890d12b6616ca5482a502460b2416388c32f0e0492091c05b142a0492032d8b5066e2e4c02e8b86805f0e1c00980fd0082186c1618435005e31541118bc500ca03de6ea8c9280cb1c7490689b7026e185463f4043999a18546498c6518fe19443e78daf127e459a017c43505860e1c07e861b0f7e094403287cf005e03dca6488b9119a010c1d9817b02dd03de3e7933124be47ea032c01301fa01040b0861b00ca18d41d6406584a21efc327843505860e1c3fb80650e6e1cfc0b4881b01ee234445180430766048c0bd816f117623f49c193b5054e21fc0a2416f84a21c5c94e924524b103de1288717154a22f407b938282d3094438b843505860fdca5388e3154a22f407bd115253a491424482a506ce232c35940658e2e193c21a82c30fee)))) (q (q (ReplayFast.packedGroup 6 0x26848e085ff26ca30ec30f97af1895044e0268c8300e232343dc8113101626848e093650c3e5bc46254113809e03cc0894069b24a05ecb4280af00d1044e0388c8d0f72202c4d091c126ca187cb7880b88223064489540db83ae5f4c02740618b16205202fc05f00c2036c8bf410d803a321a084d41530b903a60bb8109156d02163a285750ef62dca01dc1691cc900865b185031715005600a811509ca01ea00ac015004225ba00dc0e90221005620180210fca006c3ef8085028e04dc00a4021804217bc0a1402180760434629803b021a313cb7880210bb6044a0a1c40504fd044e1128c5918ba62d43109324821b07948f487e52de2079400a810d0806055a086c0210fca079400a91e9044a0434089814302a2100c0a441439db234646344113880604e2086c071013b00cc0178bb3012500863f387e50f0a044c105809d0dd60084b89872508060122064c143016d027601d804f00361f9c3f287850226082ca8996cd244e0794002879f008900ee3f287e700761e1439181130416544c2708a308077184c3ef87e50fce006c7398403007602740f080cf23d2012204ec4e1089e079449d9717009100ee73992ed09c244f49c08383019e1cc417e853303ca13fc27d9757045e461c7a4848307e1006e3f2801b03ca0052010c09d286d006e20187e50076006c08980028037065411b8e6d01921f9401d87e708660f6c8f4846d08d2011403d802109b6058400194450eaa41f487e801b21dd00ee1aa87e703ce05c40458115021a1f7c1ea83db046a0724401803b12dd072621981351c923d1cc23869908e21ffc41983cd1c9905c60f38195019239b411b81c903be117c022846d07b605847bf8f431f9e41f40b888da83930324736802100f5071e3aa80af21e9070605798090009063e89e818e836b1f140b987ed0d8602ba061c31107d902a6061880323d2100c9c9937326ee4d5c05484e9010217cc10d81b506c506f61bb914c83670d2cc6541b188ae0f8c208879e834f14ac0f741a38372013a0a9c15317c9063e9c083788107188c04140d78f72035c2ce418d8f164d0a0acc1591cbd059e56c89b3086e1b8490a911a80d302e4091805906f6000c4ca806902ce61aa06ac61f0c4203520c2d1c9109e1bda0c1cecb012505ee2309501002505de55b837f062d05d635093112372241a0b9c7ef005a1fa2072c44501c905be3e286c30fdd05b604a80ae82d3115c3d541678f76532a0b0c0b30261048e091838482b336fc3218e62825b087400940478aea04b2016c403005a004c023845f03ed011e3ec83450059001e00380468173001c05c4157800e5522022c0070089055600382fa82a7001c0aa4151800e11920a1c00724a904e60038d82826f001c5804135800e4252098c0070c5104a60038cb88247001c958411d800e336a08dc007252904660038bd6822f001c64b410b800e2a3a083c007173d040e0038c5a81ef001c54940ef800e2f52076c007179503760038bb881ab001c66140c7800e335a05dc007193902de0038c30816b001c6524071800e3282037c00708a901ae0038c0a80a3001c5f7404f800e1862019c00718d500c60038bfc805b004c0d793d5000e00b422a80130b1e16341b8866f2de2210a016c007005a0104421402d8fb202ec20380330eca1dc4009802d0b1a0d144008507076a00dc01880510c5e12c4c76402d802600cc3b8876510021f64016822f0cba013c30583b4809f1f640198013005a2004117865d0b1e00e41b882d3246e5d1c02781090c0a087a016c7710eca2004016850900e20ed41b882d7015a48dc10f86050af20ff410c405185fe0c3416e404f9002183432e40338026031c3f280d50fb220fc05d87e3100200cc100804f159a1d04302818e809f001c3ec8801080e03541d280bb0fc62de406382350fca20fc01980c9040248b40fe96fd008a3c44202827f09821d542fa804f006e0a4408381e316f601bc6c480511b32431c7b790891f6e0b9c7ac952480a301bc6cc8f11016a05dc0358051210e236c83840b59f663d2c7cc8fa71f3e05f40e0406b80de041c0bb805100d63bac5898fdc80d705dc2d096d911b601ac7ed40519e463cdc79781c11e4d013e3f18b79187a078c40080b50c0a02da019cc3d100200cc17a8011187a078c2038801006605445bc96fd000e2dec0228c3d16f220042fa876f0e8a63b40ff81f9029a10c4a6a8051009e1be406e8fb70c7a3ed206ec0dd1ede422485f82e71dfe3f9c08e810327d5037631e81770b523f948258efc818f03543ec80bb0fc62de420386130c5e0ba410f80c70cde405206ac1af000e02ec3f18b792dfa01140e687e50c120c4c5a740c98406452a05dc0bb0aee01ea063c58f0c1a624a05dc83f000e15d442140b7845e1972028c007062a014405b9094815f001c42140a58aea1dba04ac403012a11349bf4095814a0f1c12f8403071a1f1c40b840103be07a4b7480af01761fbc3bb828117f6046404a83ec815f07a420180a5078e311c200881704be1c948e387e11c022dec3b280af100208b42c540af800e050c30c82fd0cd90296201844d243d024e0038c8e8123001c6424081872e5e0a039c46d002501c63b287710a31016e003882c80a7001c3bf8ca48093001c039402f800e31e200bd1070fdd003e003884300e1001e003883b001d) (q (ReplayFast.packedGroup 6 0x2e6c21c8082845b26cc8d88185002210cc116813484db07240098c7d0122321cb89826d184e02245f2821b19020b3c90680b101650b3e04889b3109e4d12136cc7d0122309c167822b172a09b44d9884f30363182136cc870436100c64081bf04d90b3e63e8c8700220b4463f82750f060b3c9cc42d1990e241c167c9a1220a086c0588c8104db02cc9064167936a36bc0194149812602eca5280908207010405a40d7805e4ae404840a7805e17740194071835e18bc6ea8bae8023010462e80130022117c00881ad014e186cc92826d00e1029e0818011035a44449af82cf2e2603c439f8bdf0e3664943dd9767189d01c6627862318a10046008801308ae040c6268149073e0e3420191a3189e1f442bf8c530bba34643108071014e035a0a4cc4d18420044009845902062f7c6298bbb070e01c40588c4e80e31ee43e8857f0c4201c2008c011189e0b441698167020631340d9838d08064b3c3e2820703ce05bc24389e50bb64e4c09e871b0291059e0818c2105a2059a169c2d10022313c08182d30822314c62a83a118a10b4e0818c2102cf059c5ef42d18c3600446278c530c3e004c0b585d7189a0b4453494c319550b4608187b9279e0d0c98340119842040c3e882d30c36188c3108ca7002606bcc578c4d05ea15f42c787b900221e745e783870f2e5fbc5fa8ba3136e2a9416842d382063134bf987d1104a26cc42789b7154a30840b382d305a22fcc022937c85a331342d18103071a100c04a844d259e2aec2009373195a0924b83869f195e0b44bcd42d3820631343e888251366213c38d948885a312d49c285f2859f2f7c84f8102859b07840b942cb8a462dca164ca2708c218ea160c70305a20b341f742afa6e6100c3e387ef02de6434143c403071a02541c891ff050e395214bc2970fc20aba15fc02f0dde31d215ecc630abe313215dd92500250ad6057800485575e341f642738fae09ca044c437011109be953806f0cae09ba0bec17d05c90996285804e829352244d3891f0b35048e2b9856f00f5046e0d7804e8007048c00193a10091000e00180130066048c4cb80b50e6e02c46ea802f023615fc0a48821136a24ac74a41498c42024a007cc2918462aec612400380e6004c0018469001d000e00980730006052422b846904ca1ee468488ad03660aac2088f06829311a4cba400380e6004c057800308d20522159c7b931964bfc9e142b182421db2026d84f009900663aa801880d31d54034400f8eaa003a084c10900990216042804c81d303a402641c18eaa0702023c047009905be0b7804c855f381c02641bd837a0132091c7550245025604a804c80b31d5402c40bf817e0132055c0ab009903d607a804c812f025c02642ad862e013203ac075009909a6134804c81731d5405c42a7aa0a01320e7c755039d07460e8804c8003000402640a5814a0132151d8ed009905360a6804c83f707ec02642a19d06013214fc34900990a6e308804c85331bc402642979c1e013214acd5d00990a3618d804c85174d9c0264289b0ba0132143cbfb00990a1640f804c850716f402642818ad2013213ec30d009909d68ef804c84e30bfc026426fae1a0132135c6650099098e326804c84c31af4026425f9ff6013212ecccb0099096e143804c84b327040264257b2860132129c28100990946525804c849f542c026424da3fa0132125cfdf0099090ebae804c847b5f64026423ba8b6013211ccb17009908de4bd804c84635f54026422dafa20132115d7d7009908a6255804c844311dc026421f88820132033c0670099086e829804c841f4864026420ba52e0132104d29f0099081e3f9804c840b580c02641fda4ca01320fbcacd009907d6945804c83e749e402641f18bee01320f3c6c3009902be3aa80ae83c31aec02641c9907e01320e1c775009906e63b4804c832b1d8c026418d8e8e01320bbc745009905c6392804c82d31c8c02641618e3e01320a9c6cf009905263aa837a828f0ddc026414386de013209bc577009904be2ba804c824315c4026411386ea0132082c785009903c6b4280ed020a119c5db87bb0226115c07889b3109e4d349408b87067e2eea089c0ed244e2e1c21d8113020a119c5e680ed0106048208ac2131c81041608297ad020a0454090c2db178104560bd8bcd009a03b45db81ad020a44445c3911d13424414c1c8113b24a2efa082c17b009a115c07889b3109e03b43869489177902a622280a8811301140a9400981120022052c39b0149040630e87ac81b3098c049404d809a31a200cc395302206e400c40a78bba4efc09091eb319e24ac080894e80e303643fa812f131e26840c6404d809a041464196f1191a01c43dc80a71946532c63b40a78b023234b788105014e01c43dc8ca330ca026c9638c9b1366017419b8bc8820b530c63b81052de2328a082cc8d0bba15fc03887b90c4234643e880d7261e0364894892b020204142dd40a7814e10cc0268c2f02260d44641411380e2044c6518c2f009a32343dc94cb324a31da053c113014e066c0578005022a30bc9d7804d088e01a208acc2f06e60132053c0a715b6013408980af185e070c3178ff282275bc402640a79906044c5aa8071014e32343dc81151006202c4d091c126ca5c8c30d861f09da47c465991a710a6287428b8e32822b01c464687b91016) (ReplayFast.packedGroup 6 0x4ec63f40298032008c0bd800f0c26111401392d3015e0162013c02302f6003c19f80af0151008e0078613008202bc02080190006008c01389b3109e1b8a013c019190e63648d791db0c361f4402f40238082006464387370046000c38684570dd2004c0138029241a62cc640805d18dd00a64db89b312d2213ca488be5292a50d49ab816b04ee0a3c34f8c6f0d1a3202013c0b1016631f2011c00f32020066011801918520aec0018027004631c4bf98c62804f05ec64880238006004c01181ad275e01a2011c0130032003c00180272de230cc30f94cb028a008a013c0030f72308a00cc0132de210342fa80030e1a02bc00c8049073e00a401e98cb004e26a44d089ab1742014c05c88bd2382214416180b118f602cc15992db0bfe0bc4c68403d8bea5bc4007800300b631b4c318083004618d462f4019803200a663180132de2324420680030e1a5224bf989a118e2441431a80b114d21be48ed8c8a8033004cb7885f5001e000c00c98cb1352256c013803d0c3602cc01f855b0ade15cc29196f1015e012c5348359193e099c0148c98809706ac1b081b7033e043201fc5f52de200f4059861b0006632c4d3891f13522a942c087b9001e1cc406780af09f214cc9aa8487193e1664a4b85db19322dcc766826704fd00f600198cb135621444d3891f0f72003c39880cf2de2008c31a8c7b31be44a424389e0804f000cc6589a1220a004cb78800f2fe6187c19b923308fa008c2078635057e37545df4019ade2003c0018c6d0c3e008c31a8c5f2dc21edc02a8e84801f013c0078019001e00440018041015e324454b8a9b18da632c28189a9134e256c48f8027193e05d49888c990d3e1aa4353803f18f6161c3138529007a0ad49a58052807f632c4d588511352256c486855f0566177432585611be5009e6368c910f2a12d463d92c319321f14013401982f602bc00c400f80061cdc386800f18c60af401f8c5f13fa22b431081251d09003e007803f8822161c40c8503300a189c01ec0450381003e001801125e2268488287371032004c0078abb0fa204fc8d780710df1003e008803d0026186c00192f11352256c63894a90d3e206405780030e1a3b4c038800f177e208c9ab8be2807b000c97889ab10a2268488289a912b6243439b98b318e22984532855f2952616c3228649054a17942f185612409000e01f80b5000600f43098091000600bc01f80b5012662d44dc87d1020200ca013c6b917a63bb43f44003804e00fc0578002804f00fc009802708ae489c05880c8804f024c00994c301220b7c01f80b50e6e042c07b861f170202bcc6c8943136e23040198581247a3f0c2fe8011014218d437380cf01e63ab478580b70a2e4fb4060819d01da29a41988861004e09ec05d403f9032040a01ec09d0021008e01f850b015e184c025809b0282256c011803d013211f47f98c61039a0b2c97a4099815e3dfc87c80050a16066c08f80bd2062078c7858099013e071c0be92a903662184207888f0341027e7bf90f90ab6148c1a792f5013d02f611281a7218900f687c81e903a6077c7858ff32062282c0c096ac804702bc025803f0a16008c0f481d303be3c2c7f99031141603e44328af5110e22640938fcf2316089c0bf90b107864dca011c5db01361cdc0578613007e3dfc01e8c5f18c211f4534811f18ce1f3c45b80230f1a1eec2b298cf0f4d00f60578f7f0bb6026c02580050c2600fc38687b9291206cc45b89ab0f9e214432286470aca158c01e847d00bf31bc5348c80807b05e4112803d0336047c20781ef00be4814c6780cf019a0a4c21d83591725026e057804b000a184c3868c8718da16043dc98cb258e606427c89a7129a066c48f809b0bb6191c2ce8225027a07bc0678531039e174c029409b8c26321c63698cb1342470488584f709ea1b7c963898112ca1c34c0c8a9b007e142c05790f90bc6179404d81e903be3c2c818902b14f61d6c152875e813702bc87c85e50bc631ec54d8a970a163dfc97a811f0a4614bc0e393551e16159464f80bd10ca23c442488592c4609e4354868e809702bc28581ed03ca07ac0ec8f0b20623dfc7f980f919e6282a01fc09b0b461c3428580af007e071c06985230a5643e46a890e51e1617742f085df18da19ac45687d13176012c3db84f501f60bacb60848a81a7176c04d8645129a252c9639105316631b204dc613190e2aec630403f807e02bc285809b0ab643e45b985dd03c6077c0e68f0b1efe05f47f9409b807e176c04d8c6d30721f443cc89b88137158c2b2855b007e02bc76284f90e1a1ee4bf998cb258e0acc54d89a71342260448f91c131be17f424386df01361d4ca3980cf0171026ec968eed2162034c6c6403f815e3b1427c870d18be31ec3dc81b3258e606404d8457129a26040cd8c750e9612d4091855b0a9e00fc2f98e73031604b201fcb73007e077c97a4123815e0d3c12a81c70d3e176c09187f080d317d40c68069002506360bd80af031a0044054833e831b267c0bd85f518da4cac15d80b282870724136801301be055c4d4890d021a050c0c68207029a121c2ad969b0a4600420abd31d1932079c0df934b02ae4d145f841bf80a64f245d040df8c3e037c4d991b1045a061496380110456016a06fc61f0392483410d8c2d037e022404180de837f100c0df816d18ea))) (q (q (ReplayFast.packedGroup 6 0x3c025861f0286025490689b3109e061498e8089185502566498beb185a0f145e3407f8096187c03f833513aa201c4d09105241a324c5f58b1f1735023e001826d012231fc5f28bc10e26208c613800f163e2e5203fc117020e014456a8148806b00d40018015009e0a0403f81e704a658bc066823080ff000c12f84b303ea005413193bd1d760964746809e80b3000c02c801500960554030807f025e04dc02b8253011e10143f8408f80060054025815500b20184027807f026e094c0169797011b62bc009407f800600441519629040e011a030c613013101660018015009605dc2fa804f02aa05a4090825f03ea002c2108059040e08c415880cf019a07a4189825300a6098c030832d013d016600194f310ba135c13193bd04b1009e0018026806b140cc948012802b005401a816300fd00d600a804b04ca00440b28003024205a40bb825f03ea002c0ae8421015a0dac12282472525005600a804f002a004401a8058810f102c0a7844d079100d600187c503ce05ca00ac613006a023400a808f00420254001808704c607cc3f18035002a02340cc808e810f000c01a8015011a023c01084f9024205a4043817706f2033c7bb825f0aa6083404a81ef01fe027a04ac14f013d00860018121010e02340bb8259040e053424c8379021e06ac142829f02960082047c003024205a4025817700e608ec0fa800b0a3a053200ac00302420234047804b02ee064c13f818700e6025411d8015029900d6046808f006a09fc00940358166184c00180b309f204840b481dd006a012c04980b529e63ddc15880cf03d2075c029831300e60664001818900ce310a05ac0031546081a059c0350166013c001802d02dd02ce00880598096011e02181030e3252244d3891f00d24b0c02a40358006023401a80470d3e012c0f881e100b2101c14e80b3009e05540f58229016a52fc03740b5853a040c5b280548167000c0aa82290166014c00240b385aa068c2174059800605a428b81dd024207cc27c805306822cb402c8f7703c64a9a023c4070fe100d600181f102ee096410381e70536093c3f881bb008e00d2057c00302d202bc1c684031caa18040b5885f243e090c53c40af80060e342018e55058211341c881bd22e20d64157407d8e060b5c120807d0d45016627c8059165902ae00180ab040607fc0fa804e8157013c05581e3000608d411981f504be08c40fc94f31b920f8412c40ab83c6000c11a82330402013c31a8177024213e4118855329e63724b259197051a08f415b8016815304ac04c40418082055a051c0410369028602080c8813f0104086409d808206c204dc04102d902660208c8680a70104029401d8082007204bc041016502560208b60812701045d8408380823fda040c041193d01e6020847080e7010431d4069808231ea02fc04117e101760208ba080ab010464c404b8082015463e8c910126012c02e801300be0544058808318e1017e0018013054e012a02ed3a100950156009805517ce012c001971318520e1c0d78613002204c4049821b18c634a464588112f4231c202ac04b002606bc1c080708097004c02e805500962004769839513de18143098c6324fe036202ed68500ab01040498c91178630a402a804b0006000202ac797172d00060d7862f0001001e0f387c50412076c00387ea809701040258055081a1be45e180411922024c0018797172e01744d991db041e322a02ec0930006213c56c8be704ea4c74644405b82e205dc10581fd04a6025a006c16b0f8e100c9ab800d03ce0a1c42f40558096004cc928c288097004c025805b1852003c5cb404b8096010420686f90006024c6388c7d17861f44311873f105226cc46f89f917ce015442788df058e024c00184130f1e025469c8b9680b70b7c614805b2d0a060a02dcc7d18e2024c041804a80b3465cc7c4055812a0542025c041192100fe1078c2c80775e945104039800e000c0bb80130072140c3178613035e64b400085f31ce606440c5821d30d2039c0e581d51da601bc0408dd08073004c01bc01f009d008e01b95bd04a20a4200fc00304d6007c103825903ce3b3424c91c700f217cc01195e9047e00e406780208073000c1038aa92e9500860d58301007206a40f7401f89f2000c135812102d24e0400f825f03ea47940678f76803f000c9c0913d004213e4135812102d2006400380232c961524a798111225602ac3b680db003e033c1e482192e9604d41998d4b1ae6378c8c98e2e8047000c9c0913d004213e4090804b02ee001c128810917622882010c4f90242457c12f8213051100560fa821f018a00ea003c7e50006001c3f38015055a041489e802305320082011c0a32f0900860f884030506012200ac1971c01001e0cb8e01007e000c0cb80150fce041414c82b70096074c0eb81d90156001c89e811b002244ac0108022809701cc102403f832e589a01ec091164a2f92014c169100607d410f81dd2b360a52013c221009d006601380190fc2000cb89800f031e098c02740279006000c01381c90c76074402740278006200c1648237009d008e8728f0b0a1e43d200cc00f00065c4c22f9717072a063c89e927704a6095a007c0e5072a0cfc0d192dc8007008c0bd80af001e184c0148027004600640078003172a2f9402c911d13522a9422e8c812662) (ReplayFast.packedGroup 6 0x1408c804b0c3e209c4db88c1003200c406e923d0022098c19781f48033012c002861f070e00cc2c087c10d0602ea00bc00b016d003e00994c3000d002e00980072986005c0448001001e00641c3801d001600f200ec003000e0014025861f030a088c4d9920d041e2f1a00cc00500962f945db861f030a26cc19b4017802e004c00380192986309a00cc003000e0014025861f030a26cc906803e802f00140258045184e005c61687cf3152308a00bc003041e001a006c0450121002e001826d0151001e0018007000a012c0058011001a025c00c8ec52362005c9149113241a1ed43db8c670472319200cc0030096001c04b800d00160044002800118c231bc1368bc125e21f44a4940178096187c995400d800e002c008802f012201b4009400b800e0014025800b001a03540178033014e024409487d1005644ec01284a70ab613e4049400d80160034003800f80060014000804b04da037c009400b80060004003801500960484131800f00e6002c10f400f800613e40008007002a098c0908169001e033c0a397d30156005c1448f5b004253ca00bc003002e001c00781690242033cbe98001003e13e40bb800d0096026c00c800b004e097c03a94f28033000c0d58001002a098c0898023045e02ac0b48121019e5f4c27c8177000a012c10b854924ee094413882c5093607140ac80a1012a02a200bc00302d2048400780cf2fa60004003801504c6051c08981ab03ee0a848cb8217042600ec1f8807b092e08ba007c0030002001c00f84f9002a098c090800d02d25e6c037800f03ea0a2400b80192f1a0f5cba395e929cd006600182632e9613e409081770032462c39e95c303de0334ba397e707d1006600184f904c605a41f583f10fb21014ba394ef2b7a022cb3594e6802f000c10a8067055605bc3f794f30495003e07098f12e8e0aacbc68758801b000c0b48001000e0054401800f003205dc090822103ba13e416c800d00e60e54b4291e908be01d4c7c94f304a204542a9400d8006098c0b481dd02ee00a412f8d352e8e005c15891e8800f02340008013000616343d1802d02ee140c31780392f2e001c0e1962d0a9d001e00182cc800b000c08180430f72012c003801102d200140098613013201044d3891f001a01a400f98df25b6121c11282b10462081c02c80cf01fa0072006c0030002001c00880130242012c31a81f504be0a0401a800b01ce16fc139400780060014081804b000e026402084f1134e268448f91c1130a01a402187b90b0236c488580550c36081c91f8034800f000c00981af000200b4285804b223e18bc02382f5040e5d6405140058006004c02580050132001c008980503f60584023400780c2001600996850006004cb8980f10bea003c02e810300020054025880300be44744d489a1238205dc00280110442048427c80750039001695c813300d24e14040400180260034281992900e2000c00683730002012404e8003001a0dcc000804900c618bc003804b21aa00dc0f2800500a2014a01bc003001a140cc94862f035e012c03280851a3a04b2006c00302ee07c4003804b001a00dc742801300ae013c0b481f3049a048427c82210572079c0f080ab013e032c3e6826f011204e4a658c2680af004c0068635010e013a01bd377001b004c006992500310036006804900b600da006c003001a00da028c0030866188400980ab304a00041a88b9308723092003c057000e01442ed804b010e01dc0534087800605a4025824d024207f40a9827f16e501de31a8007800607c40038057046e05940394057800e013a028c01300ae001c0258077010e023c02880a480b7000c2f8805a80a329a4c9281030122014405b80bb0c3e0e1c32887cf02ce3b02052c077005d023e03b8635005d021e017807fb24a02c405040778006001c2d1807f002207cc126812109f20ae4043808f094e00cc0038091020601dc025408f800605dc0498553014203843e69716810f000c00385a300fe004427c812102ee040c02586210fa202445c08585125a16dc253825f0aa60424100803901a101fe0038091000e01b6081804b2572250c4dc88c702921cfc6ea80ec80af015c001801308ae00343cf40578006012c0038013001a000c0bb809102062e0449689430c3e07c43e3802f01ae1f442c2825d002202ec0b481f3049a048427c822103fa032c15c869f03ce069402b8e69010e03ac0744063b15e1ec402580630806056a031c0030a0664a4038862f04c262bc3d8800100c6084403681ff01ea021406140638006140cc9480710c5e0984c5787b10f4600040bb8801014a15641458311255e018c12d80f502be015a003c00700a2104401c9376800f01fc16f839f0092000c03f804b0c260e540198011000e045c1be895f12466014961802e80ff000c08380010025005603f80030206079c02a869f1a9a121c3f081c30372010cc778011002a13e429980cd04a501fe001804b03c2079c3f081c3032a1a7c03f808f0c3e02b405d8149136e26cc4b491c90d16266c25382770066160400985fd09da0424a1a40ad871a012c3f180030c3e07840f380ad19263ebc63240ad8d3e6234124815a811f024463f8c81069a4c7203fc00303c2079c34f808f00fe003c04a811d022e014405d8149016e1efc3e789b3070e5c6c01940958006)) (q (ReplayFast.packedGroup 2 0x241ac813701c6003c14b4009800617c42f7827d04d2002415497b900360132007c003026e020c05f400d80061f1c20187ef0bde17c44f2820f015e098c13e800b80f21c22002c0070026002c03f8003002e000400780150016004c0038005041e18d4058801100d600340638b0701dd00460018007041e) (ReplayFast.packedGroup 1 0x10576001a000c005000e000420880150006100c3e389e5188e0e341e592bf0fde083c006800914f239540054009800617bc2f8827d00fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42650 : (runProg 6 (evenMask 217) (s42650,get4 s42650 0) p42650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h91 h96 h103 h106 h110 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s42650 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 (R u117 Z3148 117) 121),Z7423,(R u1 Z4 1)⟩,⟨Z740,(R (R Z4202 u32 32) u96 96),Z740,Z740⟩,⟨(R u91 Z1423 91),Z5382,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2319 u46 46),Z6418,(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨(R u68 Z165 68),Z3420,Z7641,(R u68 Z165 68)⟩,⟨(R Z941 u27 27),(R (R Z4449 u32 32) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1700 65),(R (R Z5627 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z6634,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z352 4),Z3644,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1113,(R Z4658 u112 112),Z1113,Z1113⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5998,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2749 117),Z6845,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3827,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1233 u96 96),(R Z5049 u15 15),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2089 57),Z6222,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2908,(R Z7172 u64 64),Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3232 u64 64),Z7466,(R u65 Z22 65)⟩,⟨Z756,(R Z4274 u106 106),Z756,Z756⟩,⟨Z1478,(R (R Z5509 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2407,Z6474,Z2407,Z2407⟩⟩,⟨⟨(R u1 Z193 1),Z3477,(R Z7677 u64 64),(R u1 Z193 1)⟩,⟨(R u4 Z986 4),Z4480,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1762 u106 106),(R (R Z5648 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2667,Z6684,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z395 1),Z3712,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1129,Z4707,Z1129,Z1129⟩,⟨(R u110 Z1959 110),Z6050,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2781 117),(R Z6945 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3873,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1294,(R (R Z5126 u32 32) u96 96),Z1294,Z1294⟩,⟨(R Z2162 u46 46),Z6276,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2932 121),Z7220,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u124 Z3301 124),(R Z7511 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z843 65),(R (R Z4372 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5564,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2463,(R Z6532 u64 64),Z2463,Z2463⟩⟩,⟨⟨(R Z253 u14 14),Z3540,Z7756,(R Z253 u14 14)⟩,⟨(R u53 Z1027 53),(R Z4566 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,(R Z5785 u106 106),Z1818,Z1818⟩,⟨(R u124 Z2701 124),Z6734,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z456,Z3738,Z456,Z456⟩,⟨Z1165,(R (R (R Z4966 u15 15) u32 32) u96 96),Z1165,Z1165⟩,⟨(R u103 Z2012 103),Z6114,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2833 117),(R Z7030 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z640,(R Z4058 u15 15),Z640,Z640⟩,⟨Z1326,(R (R Z5239 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2219,Z6318,Z2219,Z2219⟩,⟨(R u57 Z2956 57),Z7269,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3372,Z7568,(R u4 Z145 4)⟩,⟨Z897,(R (R Z4433 u32 32) u96 96),Z897,Z897⟩,⟨(R u91 Z1592 91),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2573,Z6582,Z2573,Z2573⟩⟩,⟨⟨(R u103 Z316 103),Z3593,Z7809,(R u103 Z316 103)⟩,⟨Z1079,Z4616,Z1079,Z1079⟩,⟨(R u68 Z1859 68),Z5871,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R Z6792 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z526,Z3783,Z526,Z526⟩,⟨(R Z1203 u32 32),(R Z5021 u15 15),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2046,(R Z6168 u64 64),Z2046,Z2046⟩,⟨(R Z2885 u64 64),Z7089,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4118 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u91 Z1378 91),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2249,Z6362,Z2249,Z2249⟩,⟨(R u124 Z3095 124),(R Z7342 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3180 u64 64),Z7432,(R u1 Z9 1)⟩,⟨Z744,Z4236,Z744,Z744⟩,⟨(R u124 Z1435 124),(R Z5390 u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u110 Z2325 110),Z6430,(R u110 Z2325 110),(R u110 Z2325 110)⟩⟩,⟨⟨(R u68 Z169 68),Z3427,Z7647,(R u68 Z169 68)⟩,⟨(R u91 Z954 91),(R (R Z4454 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1724,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1724,Z1724⟩,⟨Z2623,(R Z6652 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z366 68),Z3651,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1117,(R Z4667 u112 112),Z1117,Z1117⟩,⟨(R u117 Z1917 117),Z6008,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2753,(R Z6877 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z580 68),Z3831,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u57 Z1244 57),(R (R Z5075 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),(R Z6232 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),(R Z7187 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3237,(R Z7473 u64 64),(R u65 Z26 65)⟩,⟨(R (R Z780 u14 14) u15 15),Z4282,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1495,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1495,Z1495⟩,⟨Z2439,(R Z6491 u64 64),Z2439,Z2439⟩⟩,⟨⟨(R u65 Z208 65),Z3491,Z7691,(R u65 Z208 65)⟩,⟨(R u68 Z999 68),(R Z4488 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1787 u39 39),Z5681,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2673,Z6704,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z415 65),Z3718,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1137,Z4732,Z1137,Z1137⟩,⟨(R u110 Z1964 110),Z6070,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u117 Z2785 117),Z6965,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3877,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1304,Z5157,Z1304,Z1304⟩,⟨Z2196,(R Z6290 u64 64),Z2196,Z2196⟩,⟨(R u121 Z2940 121),Z7232,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3321,Z7522,(R u68 (R u65 Z65 65) 68)⟩,⟨Z864,(R Z4382 u106 106),Z864,Z864⟩,⟨Z1535,Z5575,Z1535,Z1535⟩,⟨(R (R Z2478 u46 46) u64 64),Z6548,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z263 78),Z3550,(R Z7762 u64 64),(R u78 Z263 78)⟩,⟨(R u53 Z1043 53),(R Z4582 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1828 4),Z5806,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2706 124),Z6751,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z466 u14 14),Z3756,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1176,(R (R (R (R Z4981 u15 15) u32 32) u96 96) u106 106),Z1176,Z1176⟩,⟨(R u103 Z2021 103),Z6130,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2843 117),Z7042,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4072 u15 15) u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1335,(R (R Z5243 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2226,Z6328,Z2226,Z2226⟩,⟨(R u121 Z2977 121),Z7280,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3378,(R Z7577 u64 64),(R u4 Z150 4)⟩,⟨Z905,(R (R Z4437 u32 32) u96 96),Z905,Z905⟩,⟨(R u91 Z1596 91),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2582,(R Z6600 u64 64),Z2582,Z2582⟩⟩,⟨⟨(R u103 Z323 103),Z3601,(R Z7822 u64 64),(R u103 Z323 103)⟩,⟨Z1088,Z4626,Z1088,Z1088⟩,⟨(R u68 Z1864 68),Z5958,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),(R Z6805 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3789,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1208 u32 32),(R Z5028 u15 15),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2053 u39 39),Z6178,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2896,Z7122,Z2896,Z2896⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4138 u32 32) u96 96),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5346 u32 32) u96 96),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2266 u60 60),Z6374,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R Z7361 u64 64),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3184 u46 46) u64 64),(R Z7443 u64 64),(R u1 Z13 1)⟩,⟨Z748,Z4251,Z748,Z748⟩,⟨Z1459,(R Z5398 u112 112),Z1459,Z1459⟩,⟨(R u110 Z2382 110),Z6442,(R u110 Z2382 110),(R u110 Z2382 110)⟩⟩,⟨⟨(R u68 Z173 68),Z3443,Z7660,(R u68 Z173 68)⟩,⟨Z966,(R (R Z4462 u32 32) u96 96),Z966,Z966⟩,⟨Z1735,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1735,Z1735⟩,⟨Z2639,Z6664,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z373 68),Z3689,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1121,Z4674,Z1121,Z1121⟩,⟨(R Z1945 u46 46),Z6022,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2757 53),Z6907,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3839,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2131 u106 106),Z6242,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2920 57),Z7196,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3257,(R Z7487 u64 64),(R u65 Z30 65)⟩,⟨(R (R Z784 u14 14) u32 32),Z4291,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1499,(R (R Z5519 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2443,Z6502,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z218 65),Z3500,(R Z7731 u64 64),(R u65 Z218 65)⟩,⟨(R u68 Z1008 68),Z4499,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z1792 103),Z5696,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R Z2690 u60 60),(R Z6712 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z424 65),Z3726,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1155,(R Z4913 u15 15),Z1155,Z1155⟩,⟨(R u110 Z1970 110),Z6082,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u117 Z2789 117),Z6976,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3881,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1311,(R Z5165 u112 112),Z1311,Z1311⟩,⟨Z2206,Z6300,Z2206,Z2206⟩,⟨(R u121 Z2944 121),Z7245,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3337,(R Z7530 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z882,(R (R Z4421 u32 32) u96 96),Z882,Z882⟩,⟨(R u78 Z1545 78),(R (R Z5590 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6560,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z277,Z3568,(R Z7786 u64 64),Z277⟩,⟨(R u117 Z1059 117),(R Z4594 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),(R Z5817 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,(R Z6763 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R Z490 u106 106),Z3761,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1180,(R (R (R Z4985 u15 15) u32 32) u96 96),Z1180,Z1180⟩,⟨(R u103 Z2025 103),Z6142,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2847 117),(R Z7052 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4088 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1339,Z5277,Z1339,Z1339⟩,⟨(R Z2236 u123 123),Z6340,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z3011 57),(R Z7292 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3385,Z7591,(R u4 Z155 4)⟩,⟨Z914,(R (R (R Z4441 u32 32) u96 96) u112 112),Z914,Z914⟩,⟨(R Z1603 u96 96),(R (R (R Z5618 u32 32) u96 96) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2599,Z6610,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z335 4),Z3620,(R Z7832 u64 64),(R u4 Z335 4)⟩,⟨Z1100,Z4644,Z1100,Z1100⟩,⟨(R u53 Z1879 53),Z5970,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),Z6823,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3797,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1215,(R Z5034 u15 15),Z1215,Z1215⟩,⟨(R u103 Z2059 103),Z6194,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2900,(R Z7136 u64 64),Z2900,Z2900⟩⟩,⟨⟨Z732,(R Z4150 u106 106),Z732,Z732⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5351 u32 32) u96 96),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u124 Z2278 124),Z6390,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7387 u64 64),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3211,(R Z7452 u64 64),(R u1 Z17 1)⟩,⟨Z752,(R (R Z4263 u32 32) u96 96),Z752,Z752⟩,⟨Z1473,Z5407,Z1473,Z1473⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6454,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3470,(R Z7666 u64 64),(R u1 Z180 1)⟩,⟨(R u4 Z978 4),(R (R Z4466 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1744,(R (R Z5642 u32 32) u96 96),Z1744,Z1744⟩,⟨(R Z2661 u123 123),(R Z6672 u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z384,Z3694,Z384,Z384⟩,⟨Z1125,Z4696,Z1125,Z1125⟩,⟨(R Z1950 u46 46),Z6034,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2761 53),Z6933,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z595,Z3856,Z595,Z595⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5121 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2157 u46 46),Z6266,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2927 57),Z7205,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3263 u123 123),Z7506,(R u65 Z34 65)⟩,⟨Z811,Z4300,Z811,Z811⟩,⟨Z1509,Z5553,Z1509,Z1509⟩,⟨(R u103 Z2447 103),Z6514,(R u103 Z2447 103),(R u103 Z2447 103)⟩⟩,⟨⟨Z244,Z3527,Z7745,Z244⟩,⟨(R u68 Z1015 68),(R Z4556 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z1803 103),(R Z5766 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u124 Z2694 124),Z6721,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z431 65),Z3732,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1161,(R Z4938 u15 15),Z1161,Z1161⟩,⟨(R u103 Z2008 103),(R Z6098 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2810 53),(R Z7000 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3885,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1317,Z5206,Z1317,Z1317⟩,⟨Z2211,Z6310,Z2211,Z2211⟩,⟨(R u57 Z2952 57),Z7254,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3353,(R Z7551 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z889,(R (R (R Z4429 u32 32) u96 96) u106 106),Z889,Z889⟩,⟨Z1568,(R (R Z5594 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6568 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3585,(R Z7802 u64 64),(R (R Z306 u15 15) u39 39)⟩,⟨(R u117 Z1067 117),Z4602,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),(R Z5852 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6781,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3776,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1189,(R (R (R Z4990 u15 15) u32 32) u96 96),Z1189,Z1189⟩,⟨(R u103 Z2029 103),Z6158,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2878,Z7076,Z2878,Z2878⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4100 u15 15),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u91 Z1370 91),Z5308,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2241 u123 123),(R Z6348 u64 64),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u124 Z3091 124),(R Z7306 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3413,(R Z7622 u64 64),(R u68 Z161 68)⟩,⟨Z921,(R (R Z4445 u32 32) u96 96),Z921,Z921⟩,⟨Z1680,(R (R Z5623 u32 32) u96 96),Z1680,Z1680⟩,⟨Z2606,Z6622,Z2606,Z2606⟩⟩,⟨⟨(R u4 Z345 4),Z3635,(R Z7847 u64 64),(R u4 Z345 4)⟩,⟨Z1105,(R Z4651 u112 112),Z1105,Z1105⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5982,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2744 117),Z6833,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3803,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1229 u96 96),(R (R Z5040 u15 15) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2072,Z6210,Z2072,Z2072⟩,⟨Z2904,(R Z7157 u64 64),Z2904,Z2904⟩⟩,⟨⟨Z736,Z4175,Z736,Z736⟩,⟨(R (R Z1418 u27 27) u60 60),(R (R Z5375 u106 106) u112 112),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2310,Z6402,Z2310,Z2310⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7399,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 (R u117 Z3149 117) 121),Z7426,(R u1 Z5 1)⟩,⟨Z741,(R (R Z4203 u32 32) u96 96),Z741,Z741⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z5383 u112 112),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R Z2320 u46 46),Z6422,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R u68 Z166 68),Z3422,(R Z7642 u64 64),(R u68 Z166 68)⟩,⟨(R Z942 u27 27),(R (R Z4450 u32 32) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1703 65),(R (R Z5628 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6642,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z353 4),Z3645,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1114,(R Z4659 u112 112),Z1114,Z1114⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6000,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2750 117),(R Z6847 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3828,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1234 u96 96),(R Z5050 u15 15),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2093 57),Z6224,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2909,Z7176,Z2909,Z2909⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3233 u64 64),(R Z7467 u64 64),(R u65 Z23 65)⟩,⟨Z757,(R Z4275 u106 106),Z757,Z757⟩,⟨Z1479,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1479,Z1479⟩,⟨Z2413,Z6486,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z202 65),Z3486,(R Z7681 u64 64),(R u65 Z202 65)⟩,⟨(R u4 Z987 4),Z4482,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1763 u106 106),(R (R Z5649 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2669,(R Z6686 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z396 1),Z3713,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1131,Z4719,Z1131,Z1131⟩,⟨(R u110 Z1961 110),Z6054,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2782 117),Z6949,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3874,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1299,(R Z5131 u112 112),Z1299,Z1299⟩,⟨Z2189,Z6282,Z2189,Z2189⟩,⟨(R u121 Z2933 121),Z7224,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3314 u96 96) u112 112),Z7512,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z845 65),Z4373,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1531,Z5565,Z1531,Z1531⟩,⟨Z2472,Z6538,Z2472,Z2472⟩⟩,⟨⟨(R Z254 u14 14),Z3546,(R Z7758 u64 64),(R Z254 u14 14)⟩,⟨(R u53 Z1032 53),(R Z4570 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),Z5794,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2703 124),Z6738,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R Z461 u14 14),Z3739,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1167,(R Z4975 u15 15),Z1167,Z1167⟩,⟨(R u103 Z2013 103),Z6118,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2834 117),(R Z7035 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z641,(R (R (R Z4069 u15 15) u32 32) u96 96),Z641,Z641⟩,⟨Z1328,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1328,Z1328⟩,⟨Z2220,Z6320,Z2220,Z2220⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7271 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3373,Z7572,(R u4 Z146 4)⟩,⟨Z899,(R (R Z4434 u32 32) u96 96),Z899,Z899⟩,⟨Z1593,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1593,Z1593⟩,⟨Z2576,Z6584,Z2576,Z2576⟩⟩,⟨⟨(R u103 Z317 103),Z3594,(R Z7811 u64 64),(R u103 Z317 103)⟩,⟨Z1082,Z4618,Z1082,Z1082⟩,⟨(R u68 Z1860 68),Z5947,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),Z6800,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3784,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1204 u32 32),(R (R Z5022 u15 15) u112 112),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2047,Z6170,Z2047,Z2047⟩,⟨Z2890,(R Z7094 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4120 u15 15),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u91 Z1379 91),(R (R Z5343 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2253,Z6364,Z2253,Z2253⟩,⟨(R u124 Z3096 124),Z7347,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3181 u46 46) u64 64),(R Z7433 u64 64),(R u1 Z10 1)⟩,⟨Z745,Z4239,Z745,Z745⟩,⟨(R u124 Z1436 124),Z5395,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u110 Z2326 110),Z6432,(R u110 Z2326 110),(R u110 Z2326 110)⟩⟩,⟨⟨(R u68 Z170 68),Z3428,Z7649,(R u68 Z170 68)⟩,⟨Z956,(R (R Z4455 u32 32) u96 96),Z956,Z956⟩,⟨Z1726,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1726,Z1726⟩,⟨Z2634,Z6654,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z367 68),Z3671,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1118,(R Z4668 u112 112),Z1118,Z1118⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨(R u53 Z2754 53),(R Z6882 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3833,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u57 Z1245 57),Z5076,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2125 121),Z6234,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),Z7190,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3245,Z7477,(R u65 Z27 65)⟩,⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4286 u112 112),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1496,(R (R Z5515 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2440,(R Z6492 u64 64),Z2440,Z2440⟩⟩,⟨⟨(R u65 Z212 65),Z3493,(R Z7696 u64 64),(R u65 Z212 65)⟩,⟨(R u68 Z1002 68),Z4490,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1788 u39 39),Z5682,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2678,(R Z6706 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z418 65),Z3719,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1146,(R (R (R Z4908 u15 15) u32 32) u96 96),Z1146,Z1146⟩,⟨(R u110 Z1965 110),Z6074,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u117 Z2786 117),Z6966,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3878,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1305,(R Z5158 u112 112),Z1305,Z1305⟩,⟨Z2197,(R Z6292 u64 64),Z2197,Z2197⟩,⟨(R u121 Z2941 121),Z7235,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨Z88,Z3323,Z7525,Z88⟩,⟨Z873,Z4407,Z873,Z873⟩,⟨(R u78 Z1536 78),Z5583,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6550,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z268 78),Z3551,Z7766,(R u78 Z268 78)⟩,⟨(R u117 Z1053 117),(R Z4584 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),Z5809,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2707 124),Z6752,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u78 Z467 78),Z3758,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1177,(R (R (R Z4982 u15 15) u32 32) u96 96),Z1177,Z1177⟩,⟨(R u103 Z2022 103),Z6132,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7043,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4076 u15 15),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1336,(R (R Z5245 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2228,Z6330,Z2228,Z2228⟩,⟨(R u121 Z2979 121),(R Z7282 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3380,Z7586,(R u4 Z152 4)⟩,⟨Z908,(R (R Z4438 u32 32) u96 96),Z908,Z908⟩,⟨(R u91 Z1597 91),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2583,Z6602,Z2583,Z2583⟩⟩,⟨⟨(R u103 Z327 103),Z3603,Z7825,(R u103 Z327 103)⟩,⟨Z1090,Z4628,Z1090,Z1090⟩,⟨Z1865,Z5960,Z1865,Z1865⟩,⟨(R u117 Z2737 117),Z6819,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u91 Z538 91),Z3793,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1209,(R (R Z5029 u15 15) u112 112),Z1209,Z1209⟩,⟨(R Z2055 u39 39),Z6182,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2897,(R Z7127 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4140 u32 32) u96 96),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5347 u32 32) u96 96),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2267 u60 60),Z6378,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R Z3100 u123 123) 124),(R Z7376 u64 64),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u110 Z3200 110),Z7447,(R u1 Z14 1)⟩,⟨Z749,Z4258,Z749,Z749⟩,⟨Z1469,(R Z5399 u112 112),Z1469,Z1469⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z6446 u64 64),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩⟩,⟨⟨(R u68 Z174 68),Z3445,Z7661,(R u68 Z174 68)⟩,⟨Z970,(R (R Z4463 u32 32) u96 96),Z970,Z970⟩,⟨Z1736,(R (R Z5638 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2646,Z6666,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z377 68),Z3690,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1122,Z4676,Z1122,Z1122⟩,⟨(R Z1946 u46 46),(R Z6026 u64 64),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2758 53),Z6914,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3840,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u121 Z1271 121),(R (R Z5118 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2140,Z6246,Z2140,Z2140⟩,⟨(R u57 Z2921 57),Z7199,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3258 u123 123),(R Z7488 u64 64),(R u65 Z31 65)⟩,⟨(R u78 Z785 78),Z4292,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1500,(R (R Z5520 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u103 Z2444 103),Z6506,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u65 Z219 65),Z3501,Z7733,(R u65 Z219 65)⟩,⟨(R u68 Z1010 68),Z4506,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z1796 103),Z5704,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2691 u60 60),Z6716,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z427 65),Z3727,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1157,(R (R Z4914 u15 15) u112 112),Z1157,Z1157⟩,⟨Z1973,Z6084,Z1973,Z1973⟩,⟨Z2806,(R Z6981 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z632 78),Z3882,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1313,Z5171,Z1313,Z1313⟩,⟨Z2207,Z6302,Z2207,Z2207⟩,⟨(R (R u121 Z2945 121) u123 123),Z7248,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3341,(R Z7538 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z885,(R (R Z4422 u32 32) u96 96),Z885,Z885⟩,⟨(R u78 Z1546 78),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6562,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z281,Z3570,(R Z7790 u64 64),Z281⟩,⟨(R u117 Z1062 117),(R Z4596 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),(R Z5821 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z6767,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z493,Z3762,Z493,Z493⟩,⟨Z1181,(R (R (R Z4986 u15 15) u32 32) u96 96),Z1181,Z1181⟩,⟨(R u103 Z2026 103),Z6146,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7067 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4092 u15 15),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1340,Z5283,Z1340,Z1340⟩,⟨(R Z2238 u123 123),Z6342,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z3013 57),Z7295,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3386,(R Z7596 u64 64),(R u4 Z157 4)⟩,⟨Z915,(R (R (R Z4442 u32 32) u96 96) u112 112),Z915,Z915⟩,⟨Z1659,(R (R Z5619 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2601,Z6612,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z339 4),Z3621,(R Z7836 u64 64),(R u4 Z339 4)⟩,⟨Z1101,Z4646,Z1101,Z1101⟩,⟨(R u53 Z1881 53),Z5972,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2741 117),Z6824,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3799,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1218,(R Z5035 u15 15),Z1218,Z1218⟩,⟨(R u103 Z2060 103),Z6196,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2901,Z7146,Z2901,Z2901⟩⟩,⟨⟨Z733,(R Z4163 u112 112),Z733,Z733⟩,⟨Z1394,Z5355,Z1394,Z1394⟩,⟨(R (R Z2290 u106 106) u112 112),Z6394,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3105,(R Z7396 u64 64),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3229,(R Z7460 u64 64),(R u1 Z18 1)⟩,⟨Z753,(R (R Z4264 u32 32) u96 96),Z753,Z753⟩,⟨Z1474,Z5411,Z1474,Z1474⟩,⟨Z2401,Z6462,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z181 1),Z3471,Z7671,(R u1 Z181 1)⟩,⟨(R u4 Z980 4),(R (R Z4467 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1750,(R (R Z5643 u32 32) u96 96),Z1750,Z1750⟩,⟨(R Z2663 u123 123),Z6678,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z387,Z3696,Z387,Z387⟩,⟨Z1126,Z4702,Z1126,Z1126⟩,⟨Z1951,Z6042,Z1951,Z1951⟩,⟨(R u53 Z2762 53),Z6934,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z599,Z3861,Z599,Z599⟩,⟨(R u121 Z1279 121),(R (R Z5122 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2158 u46 46),Z6270,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2928 57),Z7212,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u124 Z3291 124),Z7507,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u1 Z814 1),Z4310,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1518,Z5555,Z1518,Z1518⟩,⟨(R Z2450 u112 112),Z6524,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R Z249 u14 14),Z3530,(R Z7747 u64 64),(R Z249 u14 14)⟩,⟨(R u68 Z1016 68),(R Z4558 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1805,(R Z5774 u106 106),Z1805,Z1805⟩,⟨(R u124 Z2697 124),Z6725,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z436,Z3733,Z436,Z436⟩,⟨Z1162,(R (R (R Z4939 u15 15) u32 32) u96 96),Z1162,Z1162⟩,⟨(R u103 Z2009 103),(R Z6100 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2817 53),(R Z7015 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z637,Z3886,Z637,Z637⟩,⟨Z1319,(R (R Z5235 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2212,Z6312,Z2212,Z2212⟩,⟨(R u57 Z2953 57),(R Z7256 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3355,Z7555,(R u68 (R u65 Z118 65) 68)⟩,⟨Z890,(R (R (R Z4430 u32 32) u96 96) u106 106),Z890,Z890⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R Z5596 u32 32) u96 96),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6570,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3586,Z7803,(R (R Z307 u15 15) u39 39)⟩,⟨(R u117 Z1069 117),Z4606,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),Z5855,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z6782,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3778,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1192,(R Z4994 u15 15),Z1192,Z1192⟩,⟨Z2030,Z6160,Z2030,Z2030⟩,⟨(R Z2880 u64 64),Z7080,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4102 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1372 91),(R (R Z5327 u32 32) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2242,Z6350,Z2242,Z2242⟩,⟨(R u124 Z3092 124),Z7322,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3415,(R Z7626 u64 64),(R u68 Z162 68)⟩,⟨Z930,(R (R Z4446 u32 32) u96 96),Z930,Z930⟩,⟨(R u65 Z1689 65),(R (R Z5624 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,(R Z6626 u64 64),Z2607,Z2607⟩⟩,⟨⟨(R u4 Z346 4),Z3637,(R Z7848 u64 64),(R u4 Z346 4)⟩,⟨Z1107,(R Z4652 u112 112),Z1107,Z1107⟩,⟨(R u117 Z1903 117),Z5986,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z6839,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3806,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1230 u96 96),(R (R Z5041 u15 15) u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2082 u112 112),Z6212,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2905,Z7161,Z2905,Z2905⟩⟩,⟨⟨Z737,Z4182,Z737,Z737⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R Z5376 u106 106),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2313,Z6406,Z2313,Z2313⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7403,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3158,Z7427,(R u1 Z7 1)⟩,⟨Z742,(R (R Z4204 u32 32) u96 96),Z742,Z742⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5384,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u110 Z2322 110),Z6426,(R u110 Z2322 110),(R u110 Z2322 110)⟩⟩,⟨⟨(R u68 Z167 68),Z3424,Z7643,(R u68 Z167 68)⟩,⟨(R u91 Z948 91),(R (R Z4452 u32 32) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1706,(R (R Z5630 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2613,Z6646,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z361 68),Z3647,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1115,(R Z4660 u112 112),Z1115,Z1115⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6002,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2751 117),(R Z6868 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3829,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1235,(R Z5056 u15 15),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6226,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2910,Z7185,Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3234 u64 64),Z7468,(R u65 Z24 65)⟩,⟨Z758,(R Z4276 u106 106),Z758,Z758⟩,⟨Z1485,(R (R Z5512 u32 32) u96 96),Z1485,Z1485⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6489 u64 64),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩⟩,⟨⟨(R u65 Z206 65),Z3488,(R Z7686 u64 64),(R u65 Z206 65)⟩,⟨(R u4 Z989 4),(R Z4486 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1764 u106 106),(R (R Z5652 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2670,(R Z6688 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z398 1),Z3715,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1134,Z4730,Z1134,Z1134⟩,⟨Z1962,Z6058,Z1962,Z1962⟩,⟨(R u117 Z2783 117),(R Z6958 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3875,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1300,(R Z5148 u106 106),Z1300,Z1300⟩,⟨Z2194,Z6284,Z2194,Z2194⟩,⟨(R u121 Z2934 121),(R Z7226 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3317,Z7516,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z849 65),Z4374,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u78 Z1532 78),(R Z5568 u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6544,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z256 78),Z3547,Z7760,(R u78 Z256 78)⟩,⟨(R u53 Z1036 53),(R Z4572 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1825 4),(R Z5796 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2704,Z6740,Z2704,Z2704⟩⟩,⟨⟨(R Z462 u14 14),Z3741,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1169,(R Z4978 u15 15),Z1169,Z1169⟩,⟨(R u103 Z2016 103),Z6122,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7036 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z651,(R (R (R Z4070 u15 15) u32 32) u96 96),Z651,Z651⟩,⟨Z1330,(R (R Z5241 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2222,Z6322,Z2222,Z2222⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7275,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3375,Z7573,(R u4 Z147 4)⟩,⟨Z901,(R (R Z4435 u32 32) u96 96),Z901,Z901⟩,⟨Z1594,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1594,Z1594⟩,⟨Z2580,Z6592,Z2580,Z2580⟩⟩,⟨⟨Z321,Z3595,(R Z7816 u64 64),Z321⟩,⟨Z1084,Z4619,Z1084,Z1084⟩,⟨(R u68 Z1862 68),(R Z5950 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),Z6801,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u91 Z531 91),Z3786,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1205,(R Z5023 u15 15),Z1205,Z1205⟩,⟨Z2050,Z6174,Z2050,Z2050⟩,⟨Z2894,Z7112,Z2894,Z2894⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4126,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u91 Z1381 91),(R (R Z5344 u32 32) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2255,Z6370,Z2255,Z2255⟩,⟨(R u124 Z3097 124),Z7356,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3182 u46 46) u64 64),Z7436,(R u1 Z11 1)⟩,⟨Z746,Z4248,Z746,Z746⟩,⟨Z1447,Z5396,Z1447,Z1447⟩,⟨(R u110 Z2328 110),Z6438,(R u110 Z2328 110),(R u110 Z2328 110)⟩⟩,⟨⟨(R u68 Z171 68),Z3430,(R Z7651 u64 64),(R u68 Z171 68)⟩,⟨(R u91 Z958 91),(R (R Z4456 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1729,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1729,Z1729⟩,⟨Z2635,Z6656,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z371 68),Z3675,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1119,(R Z4670 u112 112),Z1119,Z1119⟩,⟨Z1931,Z6018,Z1931,Z1931⟩,⟨(R u53 Z2755 53),(R Z6883 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3835,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5102 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2126 121),Z6236,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),Z7191,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3246,(R Z7478 u64 64),(R u65 Z28 65)⟩,⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4287 u112 112),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1497,(R (R Z5516 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u103 Z2441 103),Z6494,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u65 Z213 65),Z3495,Z7721,(R u65 Z213 65)⟩,⟨(R u68 Z1004 68),Z4491,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1789,(R Z5687 u112 112),Z1789,Z1789⟩,⟨Z2679,(R Z6708 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z421 65),Z3722,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1151,(R Z4909 u15 15),Z1151,Z1151⟩,⟨(R u110 Z1967 110),Z6078,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u117 Z2787 117),(R Z6970 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z628 78),Z3879,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1307,Z5159,Z1307,Z1307⟩,⟨Z2198,Z6294,Z2198,Z2198⟩,⟨(R u121 Z2942 121),(R Z7237 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3327,Z7526,(R u4 (R u1 Z89 1) 4)⟩,⟨Z875,Z4414,Z875,Z875⟩,⟨(R u78 Z1543 78),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2507,Z6552,Z2507,Z2507⟩⟩,⟨⟨(R u78 Z269 78),Z3563,(R Z7767 u64 64),(R u78 Z269 78)⟩,⟨(R u117 Z1056 117),(R Z4586 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),Z5812,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2709 124),Z6761,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u78 Z472 78),Z3759,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1178,(R (R (R Z4983 u15 15) u32 32) u96 96),Z1178,Z1178⟩,⟨(R u103 Z2023 103),Z6138,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2845 117),Z7047,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z4082 u15 15) u106 106),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1337,(R (R Z5246 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2230,Z6332,Z2230,Z2230⟩,⟨(R u121 Z2981 121),Z7290,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3382,(R Z7587 u64 64),(R u4 Z153 4)⟩,⟨Z911,(R (R Z4439 u32 32) u96 96),Z911,Z911⟩,⟨(R u91 Z1598 91),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2585,Z6606,Z2585,Z2585⟩⟩,⟨⟨Z328,Z3611,(R Z7826 u64 64),Z328⟩,⟨Z1093,Z4632,Z1093,Z1093⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨(R u117 Z2738 117),Z6821,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z541,Z3794,Z541,Z541⟩,⟨Z1211,(R Z5030 u15 15),Z1211,Z1211⟩,⟨Z2056,Z6186,Z2056,Z2056⟩,⟨Z2898,Z7131,Z2898,Z2898⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4142,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5348 u32 32) u96 96),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2268 u60 60),Z6380,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7382 u64 64),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u110 Z3204 110),Z7448,(R u1 Z15 1)⟩,⟨Z750,(R (R Z4261 u32 32) u96 96),Z750,Z750⟩,⟨Z1471,(R Z5401 u112 112),Z1471,Z1471⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z6448 u64 64),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩⟩,⟨⟨Z175,Z3446,Z7662,Z175⟩,⟨(R u4 Z973 4),(R (R Z4464 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1738,(R (R Z5639 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2649,Z6668,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z378 68),Z3691,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1123,Z4679,Z1123,Z1123⟩,⟨(R Z1948 u46 46),(R Z6028 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2759 53),(R Z6916 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3841,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5119 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2151,Z6254,Z2151,Z2151⟩,⟨(R u57 Z2922 57),Z7200,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3259 u123 123),Z7499,(R u65 Z32 65)⟩,⟨(R u78 Z786 78),Z4295,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1505,Z5551,Z1505,Z1505⟩,⟨(R u103 Z2445 103),Z6510,(R u103 Z2445 103),(R u103 Z2445 103)⟩⟩,⟨⟨Z225,Z3503,Z7739,Z225⟩,⟨(R u68 Z1012 68),Z4508,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z1797 103),Z5707,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2692 u60 60),Z6717,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z428 65),Z3729,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1158,(R (R (R Z4924 u15 15) u32 32) u96 96),Z1158,Z1158⟩,⟨(R u103 Z2005 103),Z6090,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2807 53),(R Z6991 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3883,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1314,(R Z5177 u112 112),Z1314,Z1314⟩,⟨Z2208,Z6306,Z2208,Z2208⟩,⟨Z2946,Z7251,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3351,Z7540,(R u68 (R u65 Z115 65) 68)⟩,⟨Z887,(R (R Z4423 u32 32) u96 96),Z887,Z887⟩,⟨(R Z1548 u96 96),(R (R Z5592 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6564,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3582,(R Z7795 u64 64),(R (R Z303 u15 15) u39 39)⟩,⟨(R u117 Z1064 117),Z4598,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),Z5823,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),(R Z6778 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3763,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1182,(R (R (R Z4987 u15 15) u32 32) u96 96),Z1182,Z1182⟩,⟨(R u103 Z2027 103),Z6148,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2859,Z7070,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4096 u15 15) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1368 91),Z5290,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2239 u123 123),Z6344,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R Z3024 u27 27) u60 60),Z7301,(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3390,(R Z7611 u64 64),(R u4 Z158 4)⟩,⟨Z916,(R (R (R Z4443 u32 32) u96 96) u112 112),Z916,Z916⟩,⟨(R u1 Z1663 1),(R (R Z5620 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6618,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z340 4),Z3629,(R Z7841 u64 64),(R u4 Z340 4)⟩,⟨Z1103,(R Z4649 u112 112),Z1103,Z1103⟩,⟨(R u53 Z1888 53),Z5974,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2742 117),Z6826,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3800,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1221,(R (R Z5036 u15 15) u112 112),Z1221,Z1221⟩,⟨(R u103 Z2062 103),Z6202,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2902,Z7150,Z2902,Z2902⟩⟩,⟨⟨Z734,Z4167,Z734,Z734⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5356 u112 112),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2295,(R Z6398 u64 64),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7397 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3230,Z7461,(R u65 Z20 65)⟩,⟨Z754,Z4266,Z754,Z754⟩,⟨Z1475,Z5414,Z1475,Z1475⟩,⟨Z2402,Z6466,Z2402,Z2402⟩⟩,⟨⟨(R u1 Z186 1),Z3472,(R Z7672 u64 64),(R u1 Z186 1)⟩,⟨(R u4 Z982 4),(R (R Z4468 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1760 u106 106),(R (R Z5645 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2665 u123 123),Z6680,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u1 Z389 1),Z3707,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1127,Z4704,Z1127,Z1127⟩,⟨(R u110 Z1952 110),Z6044,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2763 53),Z6938,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,⟨(R u121 Z1280 121),(R (R Z5123 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2159 u46 46),Z6272,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2929 57),Z7215,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3292,Z7509,(R u4 (R u1 Z37 1) 4)⟩,⟨Z833,Z4311,Z833,Z833⟩,⟨(R (R Z1521 u14 14) u32 32),Z5558,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2459,Z6526,Z2459,Z2459⟩⟩,⟨⟨(R Z250 u14 14),Z3531,(R Z7753 u64 64),(R Z250 u14 14)⟩,⟨Z1018,(R (R Z4563 u106 106) u112 112),Z1018,Z1018⟩,⟨(R u103 Z1808 103),(R Z5778 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2699,(R Z6730 u64 64),Z2699,Z2699⟩⟩,⟨⟨Z440,Z3735,Z440,Z440⟩,⟨Z1163,(R (R Z4945 u15 15) u112 112),Z1163,Z1163⟩,⟨(R u103 Z2010 103),Z6110,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2819 53),(R Z7021 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z638,(R (R Z3922 u32 32) u96 96),Z638,Z638⟩,⟨Z1322,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1322,Z1322⟩,⟨Z2216,Z6314,Z2216,Z2216⟩,⟨(R u57 Z2954 57),Z7262,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3357,(R Z7556 u64 64),(R u4 Z143 4)⟩,⟨Z892,(R (R (R Z4431 u32 32) u96 96) u106 106),Z892,Z892⟩,⟨(R u91 Z1590 91),(R (R Z5597 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6578,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u103 Z311 103),Z3589,Z7806,(R u103 Z311 103)⟩,⟨Z1070,Z4607,Z1070,Z1070⟩,⟨(R u68 Z1854 68),Z5862,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2727 53),Z6785,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z523,Z3780,Z523,Z523⟩,⟨Z1195,(R (R Z5017 u15 15) u106 106),Z1195,Z1195⟩,⟨Z2042,Z6162,Z2042,Z2042⟩,⟨(R Z2881 u64 64),(R Z7081 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4108 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u91 Z1373 91),Z5328,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2243,Z6354,Z2243,Z2243⟩,⟨(R u124 Z3093 124),Z7333,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3417,(R Z7631 u64 64),(R u68 Z163 68)⟩,⟨(R Z938 u27 27),(R (R Z4447 u32 32) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1692 65),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,(R Z6628 u64 64),Z2608,Z2608⟩⟩,⟨⟨(R u4 Z347 4),Z3641,(R Z7852 u64 64),(R u4 Z347 4)⟩,⟨Z1108,(R Z4655 u112 112),Z1108,Z1108⟩,⟨(R u117 Z1905 117),Z5990,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2747 117),Z6842,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3823,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1231,(R Z5042 u15 15),Z1231,Z1231⟩,⟨Z2083,Z6214,Z2083,Z2083⟩,⟨Z2906,(R Z7162 u64 64),Z2906,Z2906⟩⟩,⟨⟨Z738,Z4187,Z738,Z738⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5380 u106 106),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2316 u46 46),Z6410,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7409,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3179 u46 46) u64 64),Z7428,(R u1 Z8 1)⟩,⟨Z743,Z4220,Z743,Z743⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5389,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R u110 Z2323 110),Z6428,(R u110 Z2323 110),(R u110 Z2323 110)⟩⟩,⟨⟨(R u68 Z168 68),Z3425,Z7646,(R u68 Z168 68)⟩,⟨(R u91 Z952 91),(R (R Z4453 u32 32) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1712,(R (R Z5631 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2621,(R Z6650 u64 64),Z2621,Z2621⟩⟩,⟨⟨(R u68 Z365 68),Z3649,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1116,(R Z4666 u112 112),Z1116,Z1116⟩,⟨(R u117 Z1914 117),Z6006,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2752 117),(R Z6873 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3830,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u57 Z1242 57),(R (R Z5060 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),(R Z6230 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2911,Z7186,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3235 u64 64),Z7472,(R u65 Z25 65)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4278,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1487,(R (R Z5513 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u103 Z2438 103),(R Z6490 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u65 Z207 65),Z3489,(R Z7687 u64 64),(R u65 Z207 65)⟩,⟨(R u4 Z990 4),(R Z4487 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1765,(R Z5680 u112 112),Z1765,Z1765⟩,⟨Z2672,Z6702,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z404 1),Z3716,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1135,Z4731,Z1135,Z1135⟩,⟨Z1963,Z6062,Z1963,Z1963⟩,⟨(R u117 Z2784 117),Z6961,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3876,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1302,(R Z5153 u106 106),Z1302,Z1302⟩,⟨Z2195,Z6286,Z2195,Z2195⟩,⟨(R u121 Z2939 121),Z7228,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3319,Z7520,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z854 65),Z4375,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u78 Z1534 78),Z5572,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6546,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z262 78),Z3548,Z7761,(R u78 Z262 78)⟩,⟨(R u53 Z1038 53),(R Z4576 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),Z5802,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2705,(R Z6747 u64 64),Z2705,Z2705⟩⟩,⟨⟨Z464,Z3750,Z464,Z464⟩,⟨Z1172,(R (R (R Z4979 u15 15) u32 32) u96 96),Z1172,Z1172⟩,⟨(R u103 Z2018 103),Z6126,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2836 117),Z7038,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4071 u15 15) u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1331,(R (R Z5242 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2224,Z6326,Z2224,Z2224⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7277 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3376,Z7576,(R u4 Z148 4)⟩,⟨Z903,(R (R Z4436 u32 32) u96 96),Z903,Z903⟩,⟨Z1595,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1595,Z1595⟩,⟨Z2581,Z6594,Z2581,Z2581⟩⟩,⟨⟨(R u103 Z322 103),Z3596,(R Z7817 u64 64),(R u103 Z322 103)⟩,⟨Z1087,(R Z4622 u112 112),Z1087,Z1087⟩,⟨(R u68 Z1863 68),Z5954,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),Z6803,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z532,Z3787,Z532,Z532⟩,⟨(R Z1207 u32 32),(R Z5025 u15 15),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2052 u39 39),Z6176,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2895,(R Z7117 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z695 78),Z4127,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u91 Z1384 91),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2264,Z6372,Z2264,Z2264⟩,⟨(R u124 Z3098 124),Z7357,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3183 u46 46),Z7442,(R u1 Z12 1)⟩,⟨Z747,Z4250,Z747,Z747⟩,⟨Z1450,(R Z5397 u112 112),Z1450,Z1450⟩,⟨Z2347,Z6440,Z2347,Z2347⟩⟩,⟨⟨(R u68 Z172 68),Z3441,(R Z7659 u64 64),(R u68 Z172 68)⟩,⟨(R u91 Z961 91),(R (R Z4461 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1734,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1734,Z1734⟩,⟨Z2636,Z6662,Z2636,Z2636⟩⟩,⟨⟨(R u68 Z372 68),Z3677,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1120,(R Z4671 u112 112),Z1120,Z1120⟩,⟨Z1937,Z6020,Z1937,Z1937⟩,⟨(R u53 Z2756 53),(R Z6900 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3837,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u121 Z1268 121),(R (R Z5115 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z6238,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),Z7194,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3247,(R Z7482 u64 64),(R u65 Z29 65)⟩,⟨(R (R Z783 u15 15) u32 32),(R Z4288 u112 112),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1498,(R (R Z5517 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u103 Z2442 103),Z6496,(R u103 Z2442 103),(R u103 Z2442 103)⟩⟩,⟨⟨(R u65 Z214 65),Z3498,(R Z7722 u64 64),(R u65 Z214 65)⟩,⟨(R u68 Z1006 68),Z4494,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1790 u39 39),(R Z5688 u112 112),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2689,(R Z6710 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z422 65),Z3725,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1153,(R (R Z4911 u15 15) u106 106),Z1153,Z1153⟩,⟨(R u110 Z1968 110),Z6080,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2788 117),Z6972,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z629 78),Z3880,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1310,Z5164,Z1310,Z1310⟩,⟨Z2200,Z6298,Z2200,Z2200⟩,⟨(R u121 Z2943 121),Z7242,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3331,Z7528,(R u4 (R u1 Z90 1) 4)⟩,⟨Z879,Z4418,Z879,Z879⟩,⟨Z1544,(R (R Z5589 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6558,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z274 78),Z3566,(R Z7768 u64 64),(R u78 Z274 78)⟩,⟨(R u117 Z1058 117),Z4590,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),Z5816,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2710 124),Z6762,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u78 Z478 78),Z3760,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1179,(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),Z1179,Z1179⟩,⟨(R u103 Z2024 103),Z6140,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7050,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4084 u15 15) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1338,(R Z5251 u112 112),Z1338,Z1338⟩,⟨Z2233,Z6338,Z2233,Z2233⟩,⟨(R u57 Z3010 57),(R Z7291 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3384,Z7588,(R u4 Z154 4)⟩,⟨Z913,(R (R Z4440 u32 32) u96 96),Z913,Z913⟩,⟨Z1599,(R (R Z5617 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2598,Z6608,Z2598,Z2598⟩⟩,⟨⟨Z334,Z3613,(R Z7831 u64 64),Z334⟩,⟨Z1098,Z4642,Z1098,Z1098⟩,⟨(R u53 Z1877 53),Z5966,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2739 117),Z6822,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z546,Z3795,Z546,Z546⟩,⟨Z1212,(R Z5032 u15 15),Z1212,Z1212⟩,⟨(R u103 Z2057 103),Z6190,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2899,Z7132,Z2899,Z2899⟩⟩,⟨⟨(R u78 Z699 78),Z4143,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5350 u32 32) u96 96),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u124 Z2276 124),Z6382,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7386,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3206,Z7450,(R u1 Z16 1)⟩,⟨Z751,(R (R Z4262 u32 32) u96 96),Z751,Z751⟩,⟨Z1472,(R Z5402 u112 112),Z1472,Z1472⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6450,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩⟩,⟨⟨(R u1 Z176 1),Z3469,Z7665,(R u1 Z176 1)⟩,⟨(R u4 Z976 4),(R (R Z4465 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1739,(R (R Z5641 u32 32) u96 96),Z1739,Z1739⟩,⟨(R Z2660 u123 123),(R Z6670 u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u68 Z379 68),Z3692,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1124,Z4695,Z1124,Z1124⟩,⟨(R Z1949 u46 46),Z6030,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2760 53),(R Z6931 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3854,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2152,Z6262,Z2152,Z2152⟩,⟨(R u57 Z2926 57),(R Z7201 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3260 u123 123),Z7501,(R u65 Z33 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z4299,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1507,(R Z5552 u112 112),Z1507,Z1507⟩,⟨Z2446,Z6512,Z2446,Z2446⟩⟩,⟨⟨Z228,Z3505,(R Z7740 u64 64),Z228⟩,⟨(R u68 Z1013 68),Z4510,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z1802 103),(R Z5755 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2693,Z6719,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z430 65),Z3730,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1160,(R Z4931 u15 15),Z1160,Z1160⟩,⟨(R u103 Z2007 103),Z6094,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2808 53),Z6992,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3884,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1316,(R (R Z5195 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2210,Z6308,Z2210,Z2210⟩,⟨(R u57 Z2951 57),Z7252,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3352,(R Z7545 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z888,(R (R Z4424 u32 32) u96 96),Z888,Z888⟩,⟨Z1553,(R (R Z5593 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6566 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z304 u39 39),Z3583,Z7801,(R Z304 u39 39)⟩,⟨(R u117 Z1065 117),Z4600,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),Z5830,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6779,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3775,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1186,(R (R (R Z4989 u15 15) u32 32) u96 96),Z1186,Z1186⟩,⟨(R u103 Z2028 103),Z6150,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2865,Z7071,Z2865,Z2865⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4098 u15 15),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u91 Z1369 91),Z5305,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2240 u123 123),(R Z6346 u64 64),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u124 Z3090 124),Z7305,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3412,(R Z7617 u64 64),(R u68 Z160 68)⟩,⟨Z917,(R (R (R Z4444 u32 32) u96 96) u112 112),Z917,Z917⟩,⟨(R u1 Z1677 1),(R (R Z5621 u32 32) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2605,Z6620,Z2605,Z2605⟩⟩,⟨⟨(R u4 Z341 4),Z3633,(R Z7842 u64 64),(R u4 Z341 4)⟩,⟨Z1104,(R Z4650 u112 112),Z1104,Z1104⟩,⟨(R u53 Z1891 53),Z5978,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2743 117),(R Z6828 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3801,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1224,(R (R Z5038 u15 15) u112 112),Z1224,Z1224⟩,⟨(R u103 Z2066 103),Z6206,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2903,(R Z7151 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z735,Z4171,Z735,Z735⟩,⟨(R (R (R Z1416 u27 27) u32 32) u60 60),Z5362,(R (R (R Z1416 u27 27) u32 32) u60 60),(R (R (R Z1416 u27 27) u32 32) u60 60)⟩,⟨Z2306,(R Z6400 u64 64),Z2306,Z2306⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7398,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3231,Z7462,(R u65 Z21 65)⟩,⟨Z755,Z4268,Z755,Z755⟩,⟨Z1476,Z5417,Z1476,Z1476⟩,⟨Z2404,Z6470,Z2404,Z2404⟩⟩,⟨⟨(R u1 Z192 1),Z3475,Z7676,(R u1 Z192 1)⟩,⟨(R u4 Z984 4),(R Z4474 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1761,(R (R Z5646 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2666,Z6682,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z392 1),Z3710,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1128,Z4706,Z1128,Z1128⟩,⟨(R u110 Z1955 110),Z6046,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u117 Z2780 117),Z6940,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z619,Z3868,Z619,Z619⟩,⟨Z1288,(R (R Z5125 u32 32) u96 96),Z1288,Z1288⟩,⟨(R Z2161 u46 46),Z6274,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2931 121),Z7217,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u124 Z3295 124),Z7510,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z840 65),(R (R Z4370 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1525 u14 14),(R Z5559 u112 112),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2461,(R Z6530 u64 64),Z2461,Z2461⟩⟩,⟨⟨Z251,Z3534,Z7754,Z251⟩,⟨Z1023,(R (R Z4564 u106 106) u112 112),Z1023,Z1023⟩,⟨Z1815,(R Z5782 u106 106),Z1815,Z1815⟩,⟨(R u124 Z2700 124),Z6733,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z450,Z3737,Z450,Z450⟩,⟨Z1164,(R Z4947 u15 15),Z1164,Z1164⟩,⟨(R u103 Z2011 103),Z6112,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2821 53),(R Z7026 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z639,Z3959,Z639,Z639⟩,⟨Z1325,(R (R Z5238 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2217,Z6316,Z2217,Z2217⟩,⟨(R u57 Z2955 57),Z7267,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3359,Z7567,(R u4 Z144 4)⟩,⟨Z895,(R (R (R Z4432 u32 32) u96 96) u106 106),Z895,Z895⟩,⟨(R u91 Z1591 91),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,Z6580,Z2560,Z2560⟩⟩,⟨⟨Z315,Z3591,(R Z7807 u64 64),Z315⟩,⟨Z1076,Z4608,Z1076,Z1076⟩,⟨(R u68 Z1857 68),Z5868,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),Z6787,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u91 Z525 91),Z3782,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1198,(R (R Z5020 u15 15) u106 106),Z1198,Z1198⟩,⟨Z2044,(R Z6166 u64 64),Z2044,Z2044⟩,⟨(R Z2883 u64 64),Z7087,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4116 u15 15),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u91 Z1375 91),(R (R Z5340 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2247,Z6358,Z2247,Z2247⟩,⟨(R u124 Z3094 124),Z7337,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3418,Z7637,(R u68 Z164 68)⟩,⟨Z940,(R (R Z4448 u32 32) u96 96),Z940,Z940⟩,⟨(R u65 Z1694 65),(R (R Z5626 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2609,Z6630,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z351 4),Z3642,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1110,(R Z4656 u112 112),Z1110,Z1110⟩,⟨(R u117 Z1907 117),Z5994,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),Z6843,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3826,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1232 u96 96),(R Z5047 u15 15),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2086 57),Z6216,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2907,(R Z7171 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z739,(R (R Z4201 u32 32) u96 96),Z739,Z739⟩,⟨(R u91 Z1422 91),(R Z5381 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2318 u46 46),Z6412,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7410 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42650 ok42650)
