import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s34533 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3506547) (lf 120959030493246) (lf 155655)) (node (lf 34637904994343) (lf 9371783753541599313964) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107586579) (lf 1035940071327137868) (lf 6107586579) (lf 6107586579)) (node (lf 132507057660081) (lf 7674728317161321299980) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11476770955) (lf 131948911902725) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730988573316399126) (lf 981896874993221678) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961242) (lf 9298276023513268551766) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 8117306064141126238228) (lf 2039929) (lf 2039929))) (node (node (lf 6107127827) (lf 1035930177937129530) (lf 6107127827) (lf 6107127827)) (node (lf 8338874188302428700867) (lf 12080382004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644037) (lf 1022438071625023508) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227913) (lf 8191345243114743496726) (lf 3227913) (lf 3227913))) (node (node (lf 88858040197222780681601030) (lf 1080983766262743130) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 139646433230902) (lf 1679437) (lf 1679437)) (node (lf 811051) (lf 16845930564) (lf 811051) (lf 811051)) (node (lf 3359043) (lf 107763280150566) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1204363) (lf 3359103) (lf 120960238452816) (lf 1204363)) (node (lf 132503030833321) (lf 139649520484396) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151174) (lf 119861129461846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395718072385586) (lf 7674521152677973508110) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918828891447050372) (lf 12080021511) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136351858458792) (lf 117654187327534) (lf 136351858458792) (lf 136351858458792)) (node (lf 68725987057755) (lf 1035953265466703968) (lf 68725987057755) (lf 68725987057755)) (node (lf 9187586568371679461560) (lf 1044916484390223892) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14832328853) (lf 112159246516300) (lf 14832328853) (lf 14832328853)) (node (lf 12027736542807803314182) (lf 1035926877187604532) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777063) (lf 15234940950) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162391) (lf 8191345245313766752282) (lf 3162391) (lf 3162391))) (node (node (lf 7046897705) (lf 1135032459349426276) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323589) (lf 8855355991966666555450) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023323630321834) (lf 1044959922884509788) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3342673) (lf 990888681219260464) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1105927) (lf 918828887084204039) (lf 1105927) (lf 1105927)) (node (lf 1482805) (lf 9298185928430976794668) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 15435874400) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 738668408241160206) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 102263507337270) (lf 1812127763) (lf 1812127763)) (node (lf 33539064504365) (lf 1144039658134208558) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087639) (lf 9298276032309361573990) (lf 6376087639) (lf 6376087639)) (node (lf 14020088513050675347516) (lf 8117261029244364079126) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6375858191) (lf 786439) (lf 6375858191) (lf 6375858191)) (node (lf 5436416069) (lf 1116994970222805046) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642313) (lf 15235055652) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522861) (lf 8560118002699601379364) (lf 3522861) (lf 3522861))) (node (node (lf 3959775267) (lf 1144052852743716988) (lf 3959775267) (lf 3959775267)) (node (lf 14027382927) (lf 981886979791339578) (lf 14027382927) (lf 14027382927)) (node (lf 16980484325) (lf 6493920523659648335884) (lf 16980484325) (lf 16980484325)) (node (lf 3318163) (lf 990893079265771576) (lf 3318163) (lf 3318163)))) (node (node (node (lf 598041) (lf 98959536537607) (lf 598041) (lf 598041)) (node (lf 828761849185206420) (lf 102258474139694) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12691792317210438467608) (lf 139654083887216) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523817079) (lf 8191210130727875624974) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147925139) (lf 136348502523958) (lf 12147925139) (lf 12147925139)) (node (lf 8523341871) (lf 1144013269854765108) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323098192) (lf 1022425976594284558) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140203773386943) (lf 101165136543766) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88255274414891845003001860) (lf 17046683653) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 16107044918) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 1022421581366280248) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522871) (lf 8560081975002093977638) (lf 3522871) (lf 3522871))) (node (node (lf 90673421184014633310388236) (lf 8043591158634331406380) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53331750395921) (lf 13690994764) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718439) (lf 7010510422517748121612) (lf 17114718439) (lf 17114718439)) (node (lf 3309929) (lf 12751192124) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548875) (lf 3424633) (lf 108864805060676) (lf 548875)) (node (lf 61027123585063) (lf 8412634126500250615852) (lf 61027123585063) (lf 61027123585063)) (node (lf 14430134419) (lf 8855464088253328293964) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 114358605185036) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13624270987) (lf 136348368306222) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136309) (lf 1117004865827602478) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610379350227) (lf 1144034160576036954) (lf 122610379350227) (lf 122610379350227)) (node (lf 13872496543863466164280) (lf 7010510426915794632724) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 50031738707979) (lf 1135009369605242938) (lf 50031738707979) (lf 50031738707979)) (node (lf 11953832472922519257092) (lf 136351522422836) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074085041039229092) (lf 1022401787874983958) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195149) (lf 90170288537626) (lf 3195149) (lf 3195149))) (node (node (lf 1035920284480454790) (lf 1135026961791287386) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132458688525) (lf 1135033558256894006) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941731) (lf 1044959921408114758) (lf 1941731) (lf 1941731)) (node (lf 3342661) (lf 8191345251910836518950) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3473791) (lf 122060286967896) (lf 1597587)) (node (lf 1466419) (lf 8855401020266358947884) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 131955757547606) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007251) (lf 8559964868217642598414) (lf 2007251) (lf 2007251))) (node (node (lf 9961448974183116652550) (lf 981883683873701940) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 94905178124558541550665754) (lf 119853210615854) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766861) (lf 1144040757645852768) (lf 139103053766861) (lf 139103053766861)) (node (lf 1024123) (lf 8560172037099036901396) (lf 1024123) (lf 1024123))) (node (node (lf 1810573) (lf 1135019265209892940) (lf 1810573) (lf 1810573)) (node (lf 15503794375) (lf 8855464075059188760628) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266394278) (lf 1022418280818081818) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359011) (lf 6789149506826970382372) (lf 3359011) (lf 3359011))) (node (node (lf 15637749927) (lf 1080990363332509798) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 12483035194) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 15235530846) (lf 7584194637) (lf 7584194637)) (node (lf 3490135) (lf 104465416306736) (lf 3490135) (lf 3490135)))) (node (node (node (lf 581639) (lf 1026915281966759980) (lf 581639) (lf 581639)) (node (lf 33538661720085) (lf 9372026947921477763116) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 17046683744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131061) (lf 91268994875406) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013707411) (lf 1105974) (lf 12013707411) (lf 12013707411)) (node (lf 1423171021246464044) (lf 1144040757645852718) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 140202699612375) (lf 9372081032898448162936) (lf 140202699612375) (lf 140202699612375)) (node (lf 1139548161054703836) (lf 6125057705276382412822) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 87650737709102135901454371) (lf 15301927012) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047094345) (lf 963882476215304246) (lf 7047094345) (lf 7047094345)) (node (lf 136904835916005) (lf 1022435873809694758) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457327) (lf 990882084149493796) (lf 3457327) (lf 3457327))) (node (node (lf 11611234443) (lf 837764092583591980) (lf 11611234443) (lf 11611234443)) (node (lf 14966907023) (lf 9371927876426256826426) (lf 14966907023) (lf 14966907023)) (node (lf 16980484269) (lf 6051207673089068548108) (lf 16980484269) (lf 16980484269)) (node (lf 3490145) (lf 8560145035292481929272) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1384583) (lf 102263507337262) (lf 1384583) (lf 1384583)) (node (lf 1098977826827436180) (lf 119852807667758) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564376776) (lf 981902372954128470) (lf 14564376776) (lf 14564376776)) (node (lf 8523800679) (lf 108861181181966) (lf 8523800679) (lf 8523800679))) (node (node (lf 5838921751) (lf 139646903238710) (lf 5838921751) (lf 5838921751)) (node (lf 1564857) (lf 837768493180338228) (lf 1564857) (lf 1564857)) (node (lf 811043) (lf 1022439170734014478) (lf 811043) (lf 811043)) (node (lf 1148555359906676926) (lf 7674701301061115166742) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 99517413531813) (lf 981902375571374166) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107521091) (lf 981902372551442486) (lf 6107521091) (lf 6107521091)) (node (lf 8855486620552901755048) (lf 124807723647036) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359035) (lf 8117396146029278461990) (lf 3359035) (lf 3359035))) (node (node (lf 95119232770189) (lf 918828887084285996) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632368042000) (lf 136353133035596) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856913457) (lf 7231916387398939181068) (lf 62129856913457) (lf 62129856913457)) (node (lf 3457387) (lf 13959299132) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 127556503011396) (lf 1138821)) (node (lf 1450033) (lf 117659287601196) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 8855473095452583051340) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 122055186694156) (lf 974965) (lf 974965))) (node (node (lf 9887652990688889487364) (lf 139646903238702) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11511025036863824265240) (lf 14630469678) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610245001371) (lf 9371972930014716657754) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775325369) (lf 8117360107336654782484) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698111115) (lf 1144016568994218042) (lf 14698111115) (lf 14698111115)) (node (lf 918844288368394372) (lf 8486466143189543338036) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 1022418280549646358) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 10335256602) (lf 3326221) (lf 3326221))) (node (node (lf 2751782949) (lf 131950321729632) (lf 2751782949) (lf 2751782949)) (node (lf 51132458639373) (lf 1135043453861691446) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056431) (lf 1044959922079203408) (lf 2056431) (lf 2056431)) (node (lf 3293511) (lf 127554489745446) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106501) (lf 1089543) (lf 127558247841886) (lf 106501)) (node (lf 3959840803) (lf 981879283209945132) (lf 3959840803) (lf 3959840803)) (node (lf 135804653084887) (lf 14630518874) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 7674539167076483022862) (lf 2023635) (lf 2023635))) (node (node (lf 5435957263) (lf 1035926879268028468) (lf 5435957263) (lf 5435957263)) (node (lf 105015911276715) (lf 1135026961187029038) (lf 105015911276715) (lf 105015911276715)) (node (lf 138553297944780) (lf 9298240002412830916708) (lf 138553297944780) (lf 138553297944780)) (node (lf 2072827) (lf 8191345242015231868948) (lf 2072827) (lf 2072827))) (node (node (lf 4228079639) (lf 14362386518) (lf 4228079639) (lf 4228079639)) (node (lf 127008023044291) (lf 9371981916323250487348) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 1022438072027676698) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 6789194542823244169252) (lf 3227941) (lf 3227941))) (node (node (lf 12416589993) (lf 1135033558995271782) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 136351925076026) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693613) (lf 6051171644292049518604) (lf 7315693613) (lf 7315693613)) (node (lf 3342681) (lf 114361021104176) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1630343) (lf 1080958477495304236) (lf 1630343) (lf 1630343)) (node (lf 93091568025196665124454420) (lf 837768490630152238) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 138553766936676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 96766553096206) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161207443) (lf 8926265398) (lf 14161207443) (lf 14161207443)) (node (lf 4228341815) (lf 1144050653250650158) (lf 4228341815) (lf 4228341815)) (node (lf 53332690051161) (lf 1022398488803180558) (lf 53332690051161) (lf 53332690051161)) (node (lf 1139548161054703836) (lf 8191102048734865047574) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11476983971) (lf 16107233392) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 1035940071326974006) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404841) (lf 124806381404208) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244337) (lf 108862657576996) (lf 3244337) (lf 3244337))) (node (node (lf 1417261) (lf 1035922479140683820) (lf 1417261) (lf 1417261)) (node (lf 1071971074081079438) (lf 1144016568389992506) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523751535) (lf 8191029985643268849676) (lf 8523751535) (lf 8523751535)) (node (lf 3424613) (lf 118759604551736) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646761) (lf 117656670355502) (lf 1646761) (lf 1646761)) (node (lf 34638441930791) (lf 139646432886830) (lf 34638441930791) (lf 34638441930791)) (node (lf 16644776136) (lf 1035945568885276758) (lf 16644776136) (lf 16644776136)) (node (lf 7986798647) (lf 8560280120191559106574) (lf 7986798647) (lf 7986798647))) (node (node (lf 117657878806662) (lf 12483338298) (lf 117657878806662) (lf 117657878806662)) (node (lf 4765294659) (lf 8043699249423435006004) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 1022399588717477908) (lf 1859747) (lf 1859747)) (node (lf 3227907) (lf 104463671476246) (lf 3227907) (lf 3227907))) (node (node (lf 8412490009117514285188) (lf 1080981567373705302) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980291) (lf 1135024762163740726) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 124809334456380) (lf 909421) (lf 909421)) (node (lf 3506491) (lf 882796790993616934) (lf 3506491) (lf 3506491))) (node (node (lf 792728653582860428) (lf 1135001672419295276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948557) (lf 8855401037858544992332) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510992432) (lf 96766418878476) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3408241) (lf 14764703804) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 120959567364166) (lf 1138823)) (node (lf 11215841098488869093392) (lf 126455380754476) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 9372026965513663807564) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 5682272792713718054926) (lf 974899) (lf 974899))) (node (node (lf 11610988683) (lf 837768495663366196) (lf 11610988683) (lf 11610988683)) (node (lf 12416622761) (lf 16107044910) (lf 12416622761) (lf 12416622761)) (node (lf 9224362949183415074970) (lf 9372026973210245202010) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136904835801273) (lf 8117396136133673811988) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269909) (lf 13691314252) (lf 1269909) (lf 1269909)) (node (lf 1026932878649892996) (lf 8486484157588052852788) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273252903) (lf 1022435872735952918) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227925) (lf 8560145018799807512602) (lf 3227925) (lf 3227925))) (node (node (lf 3288670245) (lf 1035953267547095140) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114897932) (lf 7896125300132025040954) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859755) (lf 1044959922616074328) (lf 1859755) (lf 1859755)) (node (lf 3490125) (lf 8191183127821809025072) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155205) (lf 94566925910060) (lf 1155205) (lf 1155205)) (node (lf 12148170899) (lf 9298140892434703007788) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 136354072559706) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056371) (lf 8559982882616152113166) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 1135006071070359604) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 1035953265466703918) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338139) (lf 9372081021903331885156) (lf 6510338139) (lf 6510338139)) (node (lf 2072701) (lf 6493947550754970746902) (lf 2072701) (lf 2072701))) (node (node (lf 6375858203) (lf 14630469639) (lf 6375858203) (lf 6375858203)) (node (lf 4899528773) (lf 918836583665713206) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243881) (lf 124805576097828) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260711) (lf 828752495416639524) (lf 3260711) (lf 3260711))) (node (node (lf 1400875) (lf 1135039056553410672) (lf 1400875) (lf 1400875)) (node (lf 14027415751) (lf 963872581281824826) (lf 14027415751) (lf 14027415751)) (node (lf 16175177957) (lf 7010402336126691033100) (lf 16175177957) (lf 16175177957)) (node (lf 3473755) (lf 120958090969136) (lf 3473755) (lf 3473755)))) (node (node (node (lf 335877) (lf 1144008872278605868) (lf 335877) (lf 335877)) (node (lf 101716973625493) (lf 1035926877187244078) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348761) (lf 138553901154406) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549813) (lf 990869989521588238) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182836929063844724740) (lf 126452897726518) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8523341883) (lf 963869282075590708) (lf 8523341883) (lf 8523341883)) (node (lf 12986944728738600517712) (lf 1022408384407977998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 8191147084731138834454) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 55528357404707) (lf 16912449541) (lf 55528357404707) (lf 55528357404707)) (node (lf 15638012101) (lf 14362001462) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388489) (lf 1022438073504071728) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473717) (lf 122056797306916) (lf 3473717) (lf 3473717))) (node (node (lf 26941055082509) (lf 810742494550982700) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 9372062984415078187066) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 6789140486433576091660) (lf 8523735087) (lf 8523735087)) (node (lf 3408231) (lf 127555697705016) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2885787659) (lf 8926265390) (lf 2885787659) (lf 2885787659)) (node (lf 34638307581975) (lf 1080966172666970158) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398212635) (lf 8855473100950141190230) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130775) (lf 7010438369321756573716) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825410069) (lf 102263507648570) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 9298077846437966217268) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 1022418280415428628) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 108861718052886) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 1026940570734198874) (lf 1368103) (lf 1368103)) (node (lf 1794251) (lf 1117012562409111606) (lf 1794251) (lf 1794251)) (node (lf 909411) (lf 15235268670) (lf 909411) (lf 909411)) (node (lf 3309885) (lf 8117423167627042734118) (lf 3309885) (lf 3309885))) (node (node (lf 1062944631225090188) (lf 8043618180232095678508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 8855419052257054507084) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 855760899175579660) (lf 132507192074449) (lf 132507192074449)) (node (lf 3359091) (lf 108864402407486) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 548871) (lf 3252619) (lf 122058542137406) (lf 548871)) (node (lf 26941189316623) (lf 112161729380396) (lf 26941189316623) (lf 26941189316623)) (node (lf 12470404365078690807826) (lf 1080976068271931468) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 132506789224625) (lf 8560172032700990390284) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13624254603) (lf 131950321729582) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 112156629106734) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 9372081014206750490710) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528305946681) (lf 8560027921910960783380) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107127819) (lf 1080966174076698682) (lf 6107127819) (lf 6107127819)) (node (lf 1613893) (lf 125356405981236) (lf 1613893) (lf 1613893)) (node (lf 134705812644005) (lf 1044959918052671508) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260681) (lf 120956346138646) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120685952419553286) (lf 1080983766396960858) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 1035953265466703926) (lf 44535388921925) (lf 44535388921925)) (node (lf 614443) (lf 1022435875957178438) (lf 614443) (lf 614443)) (node (lf 3195205) (lf 108862791794726) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 3383707) (lf 122059750096976) (lf 1335435)) (node (lf 16174686381) (lf 8043744281021662281772) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215151126) (lf 14362083414) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 7969669057857863204878) (lf 2023669) (lf 2023669))) (node (node (lf 1171471) (lf 12080701492) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 1080981565829988398) (lf 1531963) (lf 1531963)) (node (lf 68725718605901) (lf 1080989262411497568) (lf 68725718605901) (lf 68725718605901)) (node (lf 1121531562716496056) (lf 9932603412) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14832328845) (lf 1035940073407561804) (lf 14832328845) (lf 14832328845)) (node (lf 98531217821732469624815622) (lf 1135006070466150452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 16845553686) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211543) (lf 120956614574106) (lf 3211543) (lf 3211543))) (node (node (lf 11342766245) (lf 1135032459483644004) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 9371864826031473524794) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 14764761180) (lf 1941613) (lf 1941613)) (node (lf 3342675) (lf 999895880608219184) (lf 3342675) (lf 3342675)))) (node (node (node (lf 122887) (lf 11543814188) (lf 122887) (lf 122887)) (node (lf 33538930286629) (lf 9371972904725949218860) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653068439) (lf 16107044960) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 90169483231246) (lf 2007157) (lf 2007157))) (node (node (lf 5570256915) (lf 112159112134710) (lf 5570256915) (lf 5570256915)) (node (lf 68723570860085) (lf 1080990361923141678) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523604059) (lf 9372063008604333998182) (lf 8523604059) (lf 8523604059)) (node (lf 14020088513050675216444) (lf 8191048005539336503318) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1288081174635429910) (lf 1106016) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 5973286981) (lf 1135009369000722486) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642281) (lf 16845668388) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 101166076067876) (lf 3359023) (lf 3359023))) (node (node (lf 3959775243) (lf 1144052852877934716) (lf 3959775243) (lf 3959775243)) (node (lf 16040845521) (lf 8412697184591615311930) (lf 16040845521) (lf 16040845521)) (node (lf 15906676941) (lf 666609714691473420) (lf 15906676941) (lf 15906676941)) (node (lf 3375457) (lf 1044936275599523896) (lf 3375457) (lf 3375457)))) (node (node (node (lf 598057) (lf 98965106622510) (lf 598057) (lf 598057)) (node (lf 1098979476296319140) (lf 112155286749230) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691900403601495359512) (lf 138555109113976) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147495) (lf 8560145012202737745934) (lf 8121147495) (lf 8121147495))) (node (node (lf 98966046916740) (lf 138547391594550) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325179) (lf 7527109350565335220276) (lf 17114325179) (lf 17114325179)) (node (lf 827491) (lf 1022431474152505358) (lf 827491) (lf 827491)) (node (lf 1148555360443678942) (lf 855766396733718550) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99517413499043) (lf 17046741118) (lf 99517413499043) (lf 99517413499043)) (node (lf 5167996995) (lf 16643981366) (lf 5167996995) (lf 5167996995)) (node (lf 136905372803241) (lf 1022438074040942648) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211577) (lf 96768163708966) (lf 3211577) (lf 3211577))) (node (node (lf 90673421238059478307651596) (lf 810742497369554988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418129) (lf 125358016593996) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958119) (lf 7231871351402665394188) (lf 1958119) (lf 1958119)) (node (lf 3359083) (lf 1044942872669356092) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 114362363281476) (lf 286739)) (node (lf 91277957943850287122169894) (lf 8486421102795223040044) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 9150611993433217990732) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919390896) (lf 118756651761676) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7453250302387237781643) (lf 136348502523950) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136297) (lf 1135019264605519918) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610379350219) (lf 8486529214475047567450) (lf 122610379350219) (lf 122610379350219)) (node (lf 13872496543863466033208) (lf 7231871355800711905300) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550627475) (lf 1144016568389681157) (lf 12550627475) (lf 12550627475)) (node (lf 11953940559313576148996) (lf 138550545711156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8707908163813707907236) (lf 1022407285433204758) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244301) (lf 7010555466210603302938) (lf 3244301) (lf 3244301))) (node (node (lf 126455112851590) (lf 1135026961925505114) (lf 126455112851590) (lf 126455112851590)) (node (lf 51132727140421) (lf 1144040757645852726) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941707) (lf 15235334214) (lf 1941707) (lf 1941707)) (node (lf 3162439) (lf 8560280133385698639910) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3506559) (lf 127557845188696) (lf 1597603)) (node (lf 3691421747) (lf 9150548925446248644652) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 136353804124246) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007219) (lf 82472901722126) (lf 2007219) (lf 2007219))) (node (node (lf 9597698182) (lf 98964972765236) (lf 9597698182) (lf 9597698182)) (node (lf 94905178124558541550600218) (lf 1026940568519524398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853197) (lf 1144052852273938528) (lf 14832853197) (lf 14832853197)) (node (lf 1040507) (lf 107762072190996) (lf 1040507) (lf 1040507))) (node (node (lf 14832279693) (lf 1135019265344110668) (lf 14832279693) (lf 14832279693)) (node (lf 127008023060679) (lf 9371972909123995729972) (lf 127008023060679) (lf 127008023060679)) (node (lf 8781695141208057757862) (lf 124804905009178) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457315) (lf 747687702123823140) (lf 3457315) (lf 3457315))) (node (node (lf 11879653541) (lf 1080990363466727526) (lf 11879653541) (lf 11879653541)) (node (lf 130306960629901) (lf 125356808634426) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194605) (lf 14899175518) (lf 7584194605) (lf 7584194605)) (node (lf 3211609) (lf 107763951239216) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1171591) (lf 1026915282100977708) (lf 1171591) (lf 1171591)) (node (lf 93091568025198314593337380) (lf 9372062976718496792620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 126459138850916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566565) (lf 792711603769704462) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161191059) (lf 117656670355510) (lf 14161191059) (lf 14161191059)) (node (lf 1423205656064065580) (lf 1135039055815114798) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 17114587355) (lf 124803965485068) (lf 17114587355) (lf 17114587355)) (node (lf 139105000128748) (lf 747680005542428694) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 11208532131) (lf 15436128358) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 981896874993221686) (lf 7047159881) (lf 7047159881)) (node (lf 128108608659657) (lf 1022438072832983078) (lf 128108608659657) (lf 128108608659657)) (node (lf 3522863) (lf 999889283538452516) (lf 3522863) (lf 3522863))) (node (node (lf 12550758563) (lf 918828887084220460) (lf 12550758563) (lf 12550758563)) (node (lf 16040845455) (lf 1026922976333529146) (lf 16040845455) (lf 16040845455)) (node (lf 15906480301) (lf 6124994649384040972300) (lf 15906480301) (lf 15906480301)) (node (lf 3514795) (lf 104465953177656) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 112159246352430) (lf 1646727) (lf 1646727)) (node (lf 1098979476296204436) (lf 6442893358) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16644776150) (lf 8855419057754612645974) (lf 16644776150) (lf 16644776150)) (node (lf 8523800663) (lf 114358739402766) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546404981246148614) (lf 139647037456438) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564849) (lf 8855274923874838855732) (lf 1564849) (lf 1564849)) (node (lf 1876195) (lf 1044959917650018318) (lf 1876195) (lf 1876195)) (node (lf 9408965512754617893054) (lf 7969849206241004863510) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905692598437) (lf 117656804655190) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107521035) (lf 117654187327542) (lf 6107521035) (lf 6107521035)) (node (lf 9150634525732254580904) (lf 124807857881148) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391803) (lf 8560118003799113007142) (lf 3391803) (lf 3391803))) (node (node (lf 97318390243469) (lf 11543167020) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226405969936) (lf 138552156323916) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129722499121) (lf 8117360102938608271372) (lf 62129722499121) (lf 62129722499121)) (node (lf 3539307) (lf 14496235580) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 8560262136579375169606) (lf 1204357)) (node (lf 26941189365801) (lf 119858310889516) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106587207) (lf 9150621000632472748108) (lf 48934106587207) (lf 48934106587207)) (node (lf 958547) (lf 127552744914956) (lf 958547) (lf 958547))) (node (node (lf 9887797105876965343236) (lf 139647037456430) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11511308765289750364184) (lf 786478) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9224371956933029675210) (lf 9150621008329054142554) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238745) (lf 8191147083631627206676) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698373275) (lf 13690830853) (lf 14698373275) (lf 14698373275)) (node (lf 8412634141899923931268) (lf 9298122882434240004148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65428391796839) (lf 124804636573718) (lf 65428391796839) (lf 65428391796839)) (node (lf 3162383) (lf 7674701303260138422298) (lf 3162383) (lf 3162383))) (node (node (lf 3288670247) (lf 131950455947360) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114947140) (lf 1144050653250650166) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958091) (lf 15235416144) (lf 1958091) (lf 1958091)) (node (lf 3342663) (lf 828759092486406192) (lf 3342663) (lf 3342663)))) (node (node (node (lf 172037) (lf 94566925844524) (lf 172037) (lf 172037)) (node (lf 3959840787) (lf 8486484153190006341676) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881943) (lf 125358956118106) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 7969687072256372719630) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 1035926879402246196) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 1144034160575987758) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 9372026978707803340900) (lf 1826911) (lf 1826911)) (node (lf 2089211) (lf 120956211920916) (lf 2089211) (lf 2089211))) (node (node (lf 6375563287) (lf 14362402902) (lf 6375563287) (lf 6375563287)) (node (lf 15503909063) (lf 9298239976024551850036) (lf 15503909063) (lf 15503909063)) (node (lf 62129454243941) (lf 15234973722) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260709) (lf 8191147092427720228900) (lf 3260709) (lf 3260709))) (node (node (lf 15637815465) (lf 1144040758115811430) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132620) (lf 138550948364346) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 6124958620587021942796) (lf 8389501005) (lf 8389501005)) (node (lf 3359067) (lf 118759067680816) (lf 3359067) (lf 3359067)))) (node (node (node (lf 139271) (lf 1116987274514333740) (lf 139271) (lf 139271)) (node (lf 101716973740197) (lf 12080021550) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 139653278580836) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 7010591488410552565774) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013756563) (lf 9060483126) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705591) (lf 1144052852273938478) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690051153) (lf 1022399588314824718) (lf 53332690051153) (lf 53332690051153)) (node (lf 2089087) (lf 91269531746326) (lf 2089087) (lf 2089087))) (node (node (lf 12013854883) (lf 16644087928) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 1080976068271767606) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 1022425978875985968) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309873) (lf 8191327236412815376420) (lf 3309873) (lf 3309873))) (node (node (lf 26941055131661) (lf 1080958476085477420) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978771065159822) (lf 9150611983537613340730) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584210991) (lf 82472767504396) (lf 7584210991) (lf 7584210991)) (node (lf 3457381) (lf 8191345261806441168952) (lf 3457381) (lf 3457381)))) (node (node (node (lf 109962438164612) (lf 117656804573230) (lf 109962438164612) (lf 109962438164612)) (node (lf 34638441930775) (lf 918836583665713198) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 1080981565830070358) (lf 1794139) (lf 1794139)) (node (lf 7986667575) (lf 120955809267726) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 12483354682) (lf 1677910037) (lf 1677910037)) (node (lf 5033730115) (lf 918833286473154612) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1022407285298987028) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 8117450180428713984022) (lf 3260675) (lf 3260675))) (node (node (lf 8412526037914533249156) (lf 1135024762768031830) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698520779) (lf 1144031961552699446) (lf 14698520779) (lf 14698520779)) (node (lf 893027) (lf 127558583386172) (lf 893027) (lf 893027)) (node (lf 3522875) (lf 990883183661121574) (lf 3522875) (lf 3522875))) (node (node (lf 1062946280693907620) (lf 1144008871808253996) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948553) (lf 9298122895628379537484) (lf 16174948553) (lf 16174948553)) (node (lf 111225344864161882050265136) (lf 7231952416195958210572) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3441009) (lf 14898937916) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 122059079008326) (lf 1204359)) (node (lf 11216124826914795094032) (lf 131952938975276) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 47834326425623) (lf 9298276018015710412876) (lf 47834326425623) (lf 47834326425623)) (node (lf 811091) (lf 6124994650483552600078) (lf 811091) (lf 811091))) (node (node (lf 13758472331) (lf 918833288956182580) (lf 13758472331) (lf 13758472331)) (node (lf 16711622837) (lf 16643981358) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956382669815962) (lf 9298276025712291807322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933528) (lf 101165002326036) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1269901) (lf 981896877879017548) (lf 1269901) (lf 1269901)) (node (lf 1630279) (lf 8855419039062914973748) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 1022438071759241238) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277077) (lf 104463939911706) (lf 3277077) (lf 3277077))) (node (node (lf 3825541157) (lf 1080989263820882020) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301387) (lf 8043699252721969889338) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056395) (lf 14496325720) (lf 2056395) (lf 2056395)) (node (lf 3211601) (lf 8560118009296671146032) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1220741) (lf 837764097616855084) (lf 1220741) (lf 1220741)) (node (lf 12550824099) (lf 9371927868729675431980) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 138553095848026) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 84671925010446) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 1135006071204577332) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998013082) (lf 1080989262411497518) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825498701911) (lf 9150666050922397696102) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727329235005) (lf 7010456384819777716246) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4228046863) (lf 14630838362) (lf 4228046863) (lf 4228046863)) (node (lf 5436416071) (lf 12482723894) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 1022421580024102948) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375405) (lf 7010591500505180471332) (lf 3375405) (lf 3375405))) (node (node (lf 3154485291) (lf 1144046255808168048) (lf 3154485291) (lf 3154485291)) (node (lf 14966989003) (lf 8412679170193105797178) (lf 14966989003) (lf 14966989003)) (node (lf 16980517101) (lf 8117206980551277395980) (lf 16980517101) (lf 16980517101)) (node (lf 3490139) (lf 122057602613296) (lf 3490139) (lf 3490139)))) (node (node (node (lf 204817) (lf 1144008871808172039) (lf 204817) (lf 204817)) (node (lf 134702591025317) (lf 1080962874132037678) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882073) (lf 139653412798566) (lf 66526426882073) (lf 66526426882073)) (node (lf 16443547829) (lf 9529950222) (lf 16443547829) (lf 16443547829))) (node (node (lf 1243006692703223812) (lf 131950321729590) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4228309039) (lf 981883680853508148) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 1022413881966198798) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544365527102) (lf 96767089967126) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 55528894275619) (lf 16912523388) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564335817) (lf 14630469686) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388457) (lf 15235153968) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408183) (lf 127554355527716) (lf 3408183) (lf 3408183))) (node (node (lf 33538393350157) (lf 7527082324569524437036) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750395977) (lf 9372080998813587701818) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 8191093036038052151308) (lf 16175194343) (lf 16175194343)) (node (lf 3424615) (lf 882809985133166652) (lf 3424615) (lf 3424615)))) (node (node (node (lf 5033271307) (lf 9060483118) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407855654) (lf 1135009369000722478) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909905947) (lf 9150621006130030886998) (lf 52232909905947) (lf 52232909905947)) (node (lf 17114783975) (lf 82473304375316) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893717) (lf 1026922978548154426) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 9371864822732938641460) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 124804502355988) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3383707) (lf 114359276273686) (lf 3383707) (lf 3383707))) (node (node (lf 56628540153895) (lf 1026940570868416602) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663115) (lf 1135026961187029046) (lf 1663115) (lf 1663115)) (node (lf 909387) (lf 16845881406) (lf 909387) (lf 909387)) (node (lf 3326269) (lf 8191210143922015158310) (lf 3326269) (lf 3326269))) (node (node (lf 1062946280693858444) (lf 837764095133827116) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 9150566957436944203852) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074417) (lf 999876089398919180) (lf 132507192074417) (lf 132507192074417)) (node (lf 3391859) (lf 114361960628286) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 155659) (lf 3375481) (lf 127556100358206) (lf 155659)) (node (lf 34637904994319) (lf 8043699245025388494892) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 1144026463994642508) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919587536) (lf 107761535320076) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403045515) (lf 131948911902727) (lf 10403045515) (lf 10403045515)) (node (lf 31339772813353) (lf 1026932871938015278) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584816600607743361050) (lf 1026940568519573594) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 66527500640313) (lf 90169885884436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107389979) (lf 1080966174210916410) (lf 6107389979) (lf 6107389979)) (node (lf 55530505150531) (lf 126455917625396) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108474179749) (lf 15234924564) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293449) (lf 122055857782806) (lf 3293449) (lf 3293449))) (node (node (lf 92370185240710) (lf 1117012563281772634) (lf 92370185240710) (lf 92370185240710)) (node (lf 51132458688581) (lf 1144039658134208566) (lf 51132458688581) (lf 51132458688581)) (node (lf 109412288176133264657432618) (lf 1022438074980466758) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227973) (lf 114360350015526) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 3408255) (lf 8191345279398627213400) (lf 1597579)) (node (lf 16174686377) (lf 963864884700430380) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215052822) (lf 125358687682646) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056437) (lf 8117243010447808053262) (lf 2056437) (lf 2056437))) (node (node (lf 3154255887) (lf 963869285229969460) (lf 3154255887) (lf 3154255887)) (node (lf 34638710399003) (lf 1117010363385823278) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725987057741) (lf 1144039658134208608) (lf 68725987057741) (lf 68725987057741)) (node (lf 1121530463204868280) (lf 104463537258516) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1220749) (lf 1035940073541779532) (lf 1220749) (lf 1220749)) (node (lf 12027736550504451858438) (lf 1144013269855109172) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 135805189808295) (lf 1022408385213284378) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293463) (lf 122056126218266) (lf 3293463) (lf 3293463))) (node (node (lf 11879653543) (lf 1144039658604183652) (lf 11879653543) (lf 11879653543)) (node (lf 130306960662733) (lf 117660227125306) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194661) (lf 15235514460) (lf 7584194661) (lf 7584194661)) (node (lf 3408215) (lf 1044931877553012784) (lf 3408215) (lf 3408215)))) (node (node (node (lf 188423) (lf 11543085063) (lf 188423) (lf 188423)) (node (lf 33538930286613) (lf 9298194935630231552044) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 16643981408) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389599349) (lf 7010510423617259749390) (lf 8389599349) (lf 8389599349))) (node (node (lf 10134659219) (lf 112159246352438) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860077) (lf 1117019159478976558) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523604055) (lf 9372081023002843512934) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050138345532) (lf 8559982887014198624278) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1335331) (lf 15301910628) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 1144016568389681206) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487591464) (lf 1022418281623388198) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408175) (lf 855774093315112996) (lf 3408175) (lf 3408175))) (node (node (lf 11611234467) (lf 810742494416715820) (lf 11611234467) (lf 11611234467)) (node (lf 14966988943) (lf 9150566947541339553850) (lf 14966988943) (lf 14966988943)) (node (lf 15906676909) (lf 7231790286609372577804) (lf 15906676909) (lf 15906676909)) (node (lf 3408225) (lf 12348522552) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79791760605869320014184452) (lf 8925921326) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1098979476296319124) (lf 442414) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12691900407449987383320) (lf 139654620758136) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8121147479) (lf 104463134605326) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 138546787041287) (lf 3691192343) (lf 3691192343)) (node (lf 17047216314) (lf 102266661453876) (lf 17047216314) (lf 17047216314)) (node (lf 843875) (lf 1022435872199081998) (lf 843875) (lf 843875)) (node (lf 1148555360443678910) (lf 990874387568099350) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 125905692565667) (lf 17046683655) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107537483) (lf 16912449590) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579048063176) (lf 15235219512) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277113) (lf 828753594928267302) (lf 3277113) (lf 3277113))) (node (node (lf 90673421238057828838834188) (lf 9371756731943835041836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192777) (lf 126457528238156) (lf 62128917192777) (lf 62128917192777)) (node (lf 2089199) (lf 91268860657676) (lf 2089199) (lf 2089199)) (node (lf 3391851) (lf 13153894460) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3473785) (lf 120959433146436) (lf 548899)) (node (lf 91277957943850287122169870) (lf 8855355984270085161004) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569875) (lf 9298185946023162839116) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367650955440) (lf 8560280119092047478796) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1155085) (lf 138547391594542) (lf 1155085) (lf 1155085)) (node (lf 66524279136281) (lf 1144026463994478638) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610379350171) (lf 8855464095949909688410) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905775456473) (lf 8117315071340380995604) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698111123) (lf 1144016568860000314) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311491) (lf 139650057355316) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 1022408384944848918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260685) (lf 96767358402586) (lf 3260685) (lf 3260685))) (node (node (lf 126455045701766) (lf 1144034161180262490) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388872717) (lf 1135039055815114806) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 16845946950) (lf 1941675) (lf 1941675)) (node (lf 3211591) (lf 120957419880486) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 122060555403356) (lf 7158066364012550996100)) (node (lf 3959857203) (lf 9298122878036193493036) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 138552827412566) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056439) (lf 6493947546356924235790) (lf 2056439) (lf 2056439))) (node (node (lf 1140973581) (lf 1026919680013271092) (lf 1140973581) (lf 1140973581)) (node (lf 94905178115550791936065562) (lf 1080983764853276718) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980353243) (lf 9298194966416557129828) (lf 16980353243) (lf 16980353243)) (node (lf 1007707) (lf 114359142055956) (lf 1007707) (lf 1007707))) (node (node (lf 120956615032972) (lf 1144026464464650316) (lf 120956615032972) (lf 120956615032972)) (node (lf 14430036163) (lf 8855473082258443518004) (lf 14430036163) (lf 14430036163)) (node (lf 9076843046387410583718) (lf 1022421579353014298) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178789) (lf 7010510435711887654948) (lf 3178789) (lf 3178789))) (node (node (lf 12416524453) (lf 1117019160485757030) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132676) (lf 126456320278586) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501029) (lf 15571116136) (lf 8389501029) (lf 8389501029)) (node (lf 3277145) (lf 8117459201921619902512) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1237127) (lf 1035922481221517356) (lf 1237127) (lf 1237127)) (node (lf 93091568025198314593337364) (lf 9372080991117006307372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 131956697071716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566517) (lf 7010555459613533536270) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111059) (lf 117656804573238) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 1144046255204073518) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 1022421578413490188) (lf 17114587351) (lf 17114587351)) (node (lf 139105000128732) (lf 7305658333195195957270) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 11476967587) (lf 15436144742) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 112156629106742) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803303) (lf 15235072038) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178801) (lf 11006345252) (lf 3178801) (lf 3178801))) (node (node (lf 12550758539) (lf 11543101484) (lf 12550758539) (lf 12550758539)) (node (lf 1071978771065159878) (lf 1080966172667281466) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1957999) (lf 6789077436038792790028) (lf 1957999) (lf 1957999)) (node (lf 3375461) (lf 107764488110136) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1384581) (lf 1089582) (lf 1384581) (lf 1384581)) (node (lf 31339772796967) (lf 125351036895278) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354006221000) (lf 9298140915524447191126) (lf 136354006221000) (lf 136354006221000)) (node (lf 8523800631) (lf 118756785979406) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134634630) (lf 918836587491065914) (lf 10134634630) (lf 10134634630)) (node (lf 1515697) (lf 9371783757939645825076) (lf 1515697) (lf 1515697)) (node (lf 1892579) (lf 15234875406) (lf 1892579) (lf 1892579)) (node (lf 3162371) (lf 8191210135125922136086) (lf 3162371) (lf 3162371))) (node (node (lf 125906229502117) (lf 1035945571099918422) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175256454401242972170) (lf 1080981565829988406) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 9150666052579047833768) (lf 124808529051708) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440955) (lf 101166210285606) (lf 3440955) (lf 3440955))) (node (node (lf 130304007577765) (lf 981879282806997036) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473473078722576) (lf 139651667968076) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129454063665) (lf 8191147079233580695564) (lf 62129454063665) (lf 62129454063665)) (node (lf 3285391) (lf 999920069864292412) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 118760544075846) (lf 1335429)) (node (lf 26941189365777) (lf 11543511084) (lf 26941189365777) (lf 26941189365777)) (node (lf 52232775721031) (lf 9371981929517390020684) (lf 52232775721031) (lf 52232775721031)) (node (lf 958515) (lf 8117234003248553295886) (lf 958515) (lf 958515))) (node (node (lf 9887797121270128132100) (lf 98964972421172) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11511308765289750265880) (lf 15301640238) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029675162) (lf 9298194960918998990938) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 96766955749396) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 120409073868939) (lf 13691297868) (lf 120409073868939) (lf 120409073868939)) (node (lf 1026930679425286276) (lf 9371909858729212428340) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029942616103) (lf 1022425977131155478) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178773) (lf 7969849208440028119066) (lf 3178773) (lf 3178773))) (node (node (lf 3825541159) (lf 138547525812320) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114947084) (lf 1144052852273938486) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958059) (lf 1022438076188426328) (lf 1958059) (lf 1958059)) (node (lf 3162443) (lf 7231952435987167510576) (lf 3162443) (lf 3162443)))) (node (node (node (lf 303109) (lf 810742499852582956) (lf 303109) (lf 303109)) (node (lf 12550840499) (lf 8855419034664868462636) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 126458467762266) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056419) (lf 8117261024846317568014) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 1080962875541815348) (lf 5435957261) (lf 5435957261)) (node (lf 105015911211163) (lf 138546787385390) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 9298276031209849946212) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056411) (lf 122055723565076) (lf 2056411) (lf 2056411))) (node (node (lf 4228079631) (lf 14630469637) (lf 4228079631) (lf 4228079631)) (node (lf 8486466154191170060422) (lf 9372026952319524274228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 1022408385884373028) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309861) (lf 8560081973902582349860) (lf 3309861) (lf 3309861))) (node (node (lf 15637881001) (lf 1144040758250029158) (lf 15637881001) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 139650460008506) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389500973) (lf 6493893502061884063756) (lf 8389500973) (lf 8389500973)) (node (lf 3391835) (lf 8191345257408394657840) (lf 3391835) (lf 3391835)))) (node (node (node (lf 204807) (lf 1135001673023848492) (lf 204807) (lf 204807)) (node (lf 101716973740181) (lf 963869282075574318) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348809) (lf 131956831289446) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114357) (lf 8117396132835138928654) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161240211) (lf 125353251864630) (lf 14161240211) (lf 14161240211)) (node (lf 4228341807) (lf 837768490630168628) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018385) (lf 1022401787338113038) (lf 53332690018385) (lf 53332690018385)) (node (lf 14093884496544902529118) (lf 7010555464011580047382) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8338730055520019054755) (lf 16643981319) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 1117004865827602486) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915945) (lf 1022431476434206768) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375413) (lf 118758262374436) (lf 3375413) (lf 3375413))) (node (node (lf 33538124898317) (lf 1135001672419229740) (lf 33538124898317) (lf 33538124898317)) (node (lf 1071978771065127054) (lf 9371972912422530613306) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8523735143) (lf 84671790792716) (lf 8523735143) (lf 8523735143)) (node (lf 3539301) (lf 120958627840056) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1006739467) (lf 119855693643822) (lf 1006739467) (lf 1006739467)) (node (lf 31339772698647) (lf 12482723886) (lf 31339772698647) (lf 31339772698647)) (node (lf 52233044189267) (lf 1135024762163822678) (lf 52233044189267) (lf 52233044189267)) (node (lf 17114800375) (lf 122055320911886) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825410071) (lf 963872583764852794) (lf 3825410071) (lf 3825410071)) (node (lf 5570601027) (lf 8412634130898297126964) (lf 5570601027) (lf 5570601027)) (node (lf 59930430971941) (lf 1022408384810631188) (lf 59930430971941) (lf 59930430971941)) (node (lf 3416479) (lf 8117459187627968741398) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113556504708) (lf 1135024762902249558) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 1026940568519524406) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 1859644) (lf 893003) (lf 893003)) (node (lf 3178813) (lf 11140562982) (lf 3178813) (lf 3178813))) (node (node (lf 8707655931444491223180) (lf 7527109346167288709164) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178579145) (lf 981896875395989580) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 8117396131735627300876) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3457393) (lf 15570108476) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 127556637229126) (lf 1335431)) (node (lf 11216124826914660876304) (lf 136350985551916) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 65427317907527) (lf 9372062994310682837068) (lf 65427317907527) (lf 65427317907527)) (node (lf 811059) (lf 6493929531958414721038) (lf 811059) (lf 811059))) (node (node (lf 112711552835723) (lf 918833289090400308) (lf 112711552835723) (lf 112711552835723)) (node (lf 136901614280873) (lf 16912449582) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810525) (lf 9372063002007264231514) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 855765297222090772) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1810587) (lf 981896878013235276) (lf 1810587) (lf 1810587)) (node (lf 56630687899719) (lf 9298140896832749518900) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 1022439171270885398) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293461) (lf 114359544709146) (lf 3293461) (lf 3293461))) (node (node (lf 3825606697) (lf 1117018060839911524) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 918836585008037946) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056363) (lf 15235481688) (lf 2056363) (lf 2056363)) (node (lf 3244369) (lf 101166881374256) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1351813) (lf 918828887084204037) (lf 1351813) (lf 1351813)) (node (lf 12550824083) (lf 1135001672419639340) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 139652607492186) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859763) (lf 6125057700878335901710) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 1144013270325116980) (lf 1812111379) (lf 1812111379)) (node (lf 1126002723126591642) (lf 1117018059967332398) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338135) (lf 9298240003512342544486) (lf 6510338135) (lf 6510338135)) (node (lf 68726792364093) (lf 7674539171474529533974) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6375530511) (lf 786437) (lf 6375530511) (lf 6375530511)) (node (lf 5973286983) (lf 981886979388424246) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738633) (lf 1022425978070679588) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440941) (lf 7231952429390097743908) (lf 3440941) (lf 3440941))) (node (node (lf 3959791659) (lf 1135043454465704056) (lf 3959791659) (lf 3959791659)) (node (lf 14966988999) (lf 9298122885732774887482) (lf 14966988999) (lf 14966988999)) (node (lf 16175177933) (lf 78074720927756) (lf 16175177933) (lf 16175177933)) (node (lf 3539291) (lf 127555160834096) (lf 3539291) (lf 3539291)))) (node (node (node (lf 335889) (lf 1144008872412823596) (lf 335889) (lf 335889)) (node (lf 134702591025301) (lf 1135006070465789998) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769417) (lf 136355548954736) (lf 66526963769417) (lf 66526963769417)) (node (lf 1135043461982748852) (lf 7674701296663068655630) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10182836929063844724740) (lf 131950455947318) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823216672815) (lf 98962489393204) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457348688) (lf 1022418280012775438) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 115457101795695841518534718) (lf 828744798835245078) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528894341157) (lf 16912449543) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 786486) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899593) (lf 16845766704) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424567) (lf 6789194543922755797030) (lf 3424567) (lf 3424567))) (node (node (lf 33538124849165) (lf 98967589650476) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418185) (lf 117661435084876) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114734831) (lf 90169349013516) (lf 17114734831) (lf 17114734831)) (node (lf 3457383) (lf 936853181466918972) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1812062219) (lf 125353251864622) (lf 1812062219) (lf 1812062219)) (node (lf 93696104730989123407855638) (lf 1144016568389681198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 9298194958719975735382) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114783959) (lf 84672327663636) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155865) (lf 1026922978682372154) (lf 5973155865) (lf 5973155865)) (node (lf 14161584323) (lf 117659824472116) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 1022425976996937748) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178761) (lf 8191327228716233981974) (lf 3178761) (lf 3178761))) (node (node (lf 30239724199971) (lf 1035947769988956250) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698504387) (lf 1144034160575987766) (lf 14698504387) (lf 14698504387)) (node (lf 909355) (lf 1022425980218163268) (lf 909355) (lf 909355)) (node (lf 3350935) (lf 8560145025396877279270) (lf 3350935) (lf 3350935))) (node (node (lf 26941189349415) (lf 8855274919476792344620) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839151171) (lf 9371927886321861476428) (lf 5839151171) (lf 5839151171)) (node (lf 132507191877809) (lf 9395732492) (lf 132507191877809) (lf 132507191877809)) (node (lf 3424627) (lf 8117540274411494113342) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 286731) (lf 3408249) (lf 8117459212916736180292) (lf 286731)) (node (lf 34637770711055) (lf 918828888426643500) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 8486529206778466173004) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587504) (lf 108861046964236) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11476787339) (lf 131950455947310) (lf 11476787339) (lf 11476787339)) (node (lf 31339772813337) (lf 1080976068271767598) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825607806998102042) (lf 1135026961187078234) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466164312) (lf 6789149498030877360148) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738707987) (lf 1116994971095728186) (lf 50031738707987) (lf 50031738707987)) (node (lf 55530505183301) (lf 131953475846196) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229124) (lf 16845537300) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326217) (lf 127553416003606) (lf 3326217) (lf 3326217))) (node (node (lf 1035920284480454790) (lf 1117012563415990362) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 1117019159478976566) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 1022439174492110918) (lf 1958125) (lf 1958125)) (node (lf 3260741) (lf 118758396592166) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335443) (lf 3441023) (lf 120960775323736) (lf 1335443)) (node (lf 131953275011240) (lf 8486466138791496826924) (lf 131953275011240) (lf 131953275011240)) (node (lf 103367511432038389123694614) (lf 126458199326806) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 8191029986742780477454) (lf 2007267) (lf 2007267))) (node (node (lf 3154239499) (lf 981883683739484212) (lf 3154239499) (lf 3154239499)) (node (lf 94905178124558541550665770) (lf 1135024762163740718) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1567305453124927564) (lf 1080990361923141728) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 2056315) (lf 7305793440084505690132) (lf 2056315) (lf 2056315))) (node (node (lf 1810581) (lf 1117004866834595916) (lf 1810581) (lf 1810581)) (node (lf 14430052551) (lf 8486529193584326639668) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266394310) (lf 1022413882771505178) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490079) (lf 127553684439066) (lf 3490079) (lf 3490079))) (node (node (lf 12416524455) (lf 1144039658738401380) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301325) (lf 119859250413626) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389533805) (lf 14898978910) (lf 8389533805) (lf 8389533805)) (node (lf 3424599) (lf 11811651632) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 11543830572) (lf 319495) (lf 319495)) (node (lf 31339638464533) (lf 9371981911925203976236) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 16912449632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131109) (lf 7305658328797149446158) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403094675) (lf 1089590) (lf 10403094675) (lf 10403094675)) (node (lf 68723570810925) (lf 1135033558256893998) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967070935) (lf 9298276037806919712880) (lf 14967070935) (lf 14967070935)) (node (lf 114852565098911132447113276) (lf 84672461881366) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2617548835) (lf 15301640199) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 13690830902) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404901) (lf 124805710315558) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440943) (lf 882795691481989156) (lf 3440943) (lf 3440943))) (node (node (lf 12550774955) (lf 94561624244268) (lf 12550774955) (lf 12550774955)) (node (lf 14966939791) (lf 9298140900131284402234) (lf 14966939791) (lf 14966939791)) (node (lf 16980484301) (lf 81373255860236) (lf 16980484301) (lf 16980484301)) (node (lf 3473761) (lf 8191210153817619808312) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1106053) (lf 9060139054) (lf 1106053) (lf 1106053)) (node (lf 9002839869819446395028) (lf 117653515976750) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043081) (lf 139654889193596) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147447) (lf 107761669537806) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 138547525812278) (lf 5838675991) (lf 5838675991)) (node (lf 12819308721) (lf 8043618184630142189620) (lf 12819308721) (lf 12819308721)) (node (lf 811075) (lf 1022438071222370318) (lf 811075) (lf 811075)) (node (lf 1148555360443547838) (lf 10066821142) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125906229436579) (lf 17046757502) (lf 125906229436579) (lf 125906229436579)) (node (lf 5167996939) (lf 17046683702) (lf 5167996939) (lf 5167996939)) (node (lf 9150666052579048063144) (lf 16845832248) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309881) (lf 7010591501604692099110) (lf 3309881) (lf 3309881))) (node (node (lf 97318390292645) (lf 837764092583657516) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 131955086458956) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 6789194529629104635916) (lf 1974385) (lf 1974385)) (node (lf 3441003) (lf 13288128572) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 122058944790596) (lf 77978150488493595035746308)) (node (lf 91277957943849737030778894) (lf 9298077842039919706156) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 981902380672499858) (lf 9371972922318135263308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1085497268139327664) (lf 120955675049996) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 42334217707533) (lf 138547525812270) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524279119897) (lf 14362001454) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610245066907) (lf 9298185953719744233562) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775456441) (lf 91269397528596) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627467) (lf 1144016568389681159) (lf 12550627467) (lf 12550627467)) (node (lf 125907840344261) (lf 963869282746941492) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 1022413882503069718) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293453) (lf 101165404979226) (lf 3293453) (lf 3293453))) (node (node (lf 1384489) (lf 126452897726560) (lf 1384489) (lf 1384489)) (node (lf 51132727140365) (lf 1144046255204073526) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958115) (lf 1022435876628267088) (lf 1958115) (lf 1958115)) (node (lf 3227975) (lf 122056931524646) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 8925921287) (lf 127558113624156) (lf 1089541)) (node (lf 3959873587) (lf 9371909854331165917228) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 139652339056726) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 7010456380421731205134) (lf 2023651) (lf 2023651))) (node (node (lf 3288473615) (lf 1026919680147488820) (lf 3288473615) (lf 3288473615)) (node (lf 94905178124557991190806554) (lf 1117012562409111598) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353229) (lf 9371981942711529554020) (lf 16980353229) (lf 16980353229)) (node (lf 1007675) (lf 118757188632596) (lf 1007675) (lf 1007675))) (node (node (lf 1812127759) (lf 1144026464598868044) (lf 1812127759) (lf 1812127759)) (node (lf 15503777987) (lf 9298194940028278063156) (lf 15503777987) (lf 15503777987)) (node (lf 9076870067985174806694) (lf 1022431474957811738) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195173) (lf 91270471270436) (lf 3195173) (lf 3195173))) (node (node (lf 15637749925) (lf 1135033558861054054) (lf 15637749925) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 131953878499386) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693645) (lf 16846225512) (lf 7315693645) (lf 7315693645)) (node (lf 3293529) (lf 108863462883376) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1368199) (lf 1035922481355735084) (lf 1368199) (lf 1368199)) (node (lf 93091568007182266614972436) (lf 98959670804526) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798002144061472918) (lf 136354743648356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564533) (lf 8117360104038119899150) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013723795) (lf 119855693643830) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148527) (lf 1135043453861691438) (lf 34638576148527) (lf 34638576148527)) (node (lf 139652943790294) (lf 15234859020) (lf 139652943790294) (lf 139652943790294)) (node (lf 139105000063196) (lf 8117315072439892623382) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12013838499) (lf 16107217008) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 1026932871938015286) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404873) (lf 16845684774) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211569) (lf 104464611000356) (lf 3211569) (lf 3211569))) (node (node (lf 837764100167843978) (lf 963864884029014060) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 999913480043151502) (lf 1135009369001033786) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7584211047) (lf 8117243009348296425484) (lf 7584211047) (lf 7584211047)) (node (lf 3391845) (lf 114361557975096) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1646725) (lf 1105966) (lf 1646725) (lf 1646725)) (node (lf 31339772796951) (lf 138546787041326) (lf 31339772796951) (lf 31339772796951)) (node (lf 136354006221000) (lf 9371927891819419615318) (lf 136354006221000) (lf 136354006221000)) (node (lf 7986798679) (lf 8191345238716696985614) (lf 7986798679) (lf 7986798679))) (node (node (lf 14362534022) (lf 918836587625283642) (lf 14362534022) (lf 14362534022)) (node (lf 12752191664) (lf 112162266251316) (lf 12752191664) (lf 12752191664)) (node (lf 1859779) (lf 16845488142) (lf 1859779) (lf 1859779)) (node (lf 3195139) (lf 8560145016600784257046) (lf 3195139) (lf 3195139))) (node (node (lf 6641602578041397330052) (lf 1080981567239487574) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679563) (lf 1117010363385823286) (lf 1679563) (lf 1679563)) (node (lf 9150666052578913616040) (lf 124809065988156) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3473723) (lf 855775192826740774) (lf 3473723) (lf 3473723))) (node (node (lf 130303739076749) (lf 94564442882092) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432137) (lf 8412679180088710447180) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488510992464) (lf 8560081960708442816524) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3375473) (lf 1044956066809086012) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 8191345269503022563398) (lf 1597573)) (node (lf 62125695688749) (lf 125355869110316) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775720983) (lf 9298239989218691383372) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 81373390077966) (lf 974931) (lf 974931))) (node (node (lf 9887797121270329483268) (lf 98965106638900) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11511308765289616048152) (lf 15435874350) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029609626) (lf 9371981937213971415130) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641107641) (lf 7010591491709087449108) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 981886983751221386) (lf 13690830855) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026932878448541828) (lf 981883681256456244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 65427989127239) (lf 1022431474689376278) (lf 65427989127239) (lf 65427989127239)) (node (lf 3195157) (lf 8191210137324945391642) (lf 3195157) (lf 3195157))) (node (node (lf 7046766631) (lf 139647037456480) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939107644646129676) (lf 112162668904506) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859787) (lf 1022439175700070488) (lf 1859787) (lf 1859787)) (node (lf 3457357) (lf 8117396151526836600880) (lf 3457357) (lf 3457357)))) (node (node (node (lf 565253) (lf 810742499986800684) (lf 565253) (lf 565253)) (node (lf 12148170915) (lf 9150566939844758159404) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 131956025983066) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 8191048001141289992206) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 1116991672560844852) (lf 5436219409) (lf 5436219409)) (node (lf 1126004372998078634) (lf 139646433230894) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825498701915) (lf 9372063007504822370404) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056379) (lf 127553281785876) (lf 2056379) (lf 2056379))) (node (node (lf 6375563279) (lf 14630821978) (lf 6375563279) (lf 6375563279)) (node (lf 1646665) (lf 9372080995515052818484) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 1022418281489170468) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 96768029491236) (lf 3162407) (lf 3162407))) (node (node (lf 8560118009301034123428) (lf 1135039056419192944) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854109071898083468) (lf 8043744288718243676218) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 639588116927201292) (lf 7315497005) (lf 7315497005)) (node (lf 3440987) (lf 8560280138883256778800) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598023) (lf 1135001673158066220) (lf 598023) (lf 598023)) (node (lf 99517816152213) (lf 98962489376814) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 136354877866086) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549861) (lf 101164599672846) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 126452763508790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705583) (lf 12080037940) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555800657) (lf 1022407284896333838) (lf 53332555800657) (lf 53332555800657)) (node (lf 14093884496544902529086) (lf 8117360108436166410262) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1351717) (lf 16644104312) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 1144026463994478646) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803301) (lf 1022435874480783408) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424565) (lf 120957285662756) (lf 3424565) (lf 3424565))) (node (node (lf 33538393350181) (lf 1144008871808188460) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978770662473870) (lf 9372026955618059157562) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449927727) (lf 6125057699778824273932) (lf 7449927727) (lf 7449927727)) (node (lf 3359079) (lf 122058139484216) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1812045835) (lf 119855827861550) (lf 1812045835) (lf 1812045835)) (node (lf 30239992635415) (lf 102261024309294) (lf 30239992635415) (lf 30239992635415)) (node (lf 52233044189211) (lf 1144031961552781398) (lf 52233044189211) (lf 52233044189211)) (node (lf 16712130791) (lf 127552879132686) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972893719) (lf 981886982274367546) (lf 5972893719) (lf 5972893719)) (node (lf 97322144410151951708749891) (lf 8855355988668131672116) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731139018789) (lf 1022413882368851988) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 8191246163922941165590) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113757855876) (lf 119855827910746) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663171) (lf 1035947767908483126) (lf 1663171) (lf 1663171)) (node (lf 892971) (lf 2056252) (lf 892971) (lf 892971)) (node (lf 3277117) (lf 7231979452087373643814) (lf 3277117) (lf 3277117))) (node (node (lf 1062946280693907596) (lf 102266124582956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131955422757064) (lf 8412697194487219961932) (lf 131955422757064) (lf 131955422757064)) (node (lf 13577312604388730732592) (lf 101164465455116) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3482023) (lf 107764890763326) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 118761215164496) (lf 1597575)) (node (lf 11879686313) (lf 138550008840236) (lf 11879686313) (lf 11879686313)) (node (lf 52232641372183) (lf 9372081008709192351820) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 7010438366023221690382) (lf 679987) (lf 679987))) (node (node (lf 13758734477) (lf 12080685108) (lf 13758734477) (lf 13758734477)) (node (lf 16711622825) (lf 17046683694) (lf 16711622825) (lf 16711622825)) (node (lf 53332555817037) (lf 9372081016405773746266) (lf 53332555817037) (lf 53332555817037)) (node (lf 1121531563521802424) (lf 990873288056471572) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403094669) (lf 112159112298572) (lf 10403094669) (lf 10403094669)) (node (lf 12027664485213765386246) (lf 9371927873127721943092) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214782563297027211302) (lf 1044959918186889238) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326229) (lf 118757591285786) (lf 3326229) (lf 3326229))) (node (node (lf 7046832169) (lf 1117018059967332359) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301381) (lf 8412634134196832010298) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 16846094424) (lf 1663147) (lf 1663147)) (node (lf 3260753) (lf 855780690384879664) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1613957) (lf 918828890909671468) (lf 1613957) (lf 1613957)) (node (lf 837768498751226002) (lf 1144008871808598060) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653068487) (lf 15301640288) (lf 135804653068487) (lf 135804653068487)) (node (lf 1728691) (lf 6493992582353198022670) (lf 1728691) (lf 1728691))) (node (node (lf 5570207763) (lf 1144013270459334708) (lf 5570207763) (lf 5570207763)) (node (lf 9224227823600260169882) (lf 1135032458745249838) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523620447) (lf 9372026979807314968678) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347548) (lf 7969687076654419230742) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6375858199) (lf 1089632) (lf 6375858199) (lf 6375858199)) (node (lf 7047028807) (lf 102261024309302) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738601) (lf 1022435873675477028) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457325) (lf 8117396144929766834212) (lf 3457325) (lf 3457325))) (node (node (lf 3959808043) (lf 1144050653854679160) (lf 3959808043) (lf 3959808043)) (node (lf 16040730823) (lf 9371909862027747311674) (lf 16040730823) (lf 16040730823)) (node (lf 16175177901) (lf 6051198665889813790732) (lf 16175177901) (lf 16175177901)) (node (lf 3277149) (lf 855785088431390776) (lf 3277149) (lf 3277149)))) (node (node (node (lf 598033) (lf 98964972404782) (lf 598033) (lf 598033)) (node (lf 134702322458773) (lf 1144013269854748718) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769369) (lf 138554572243056) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023543) (lf 7969849201842958352398) (lf 2023543) (lf 2023543))) (node (node (lf 1243022086067363844) (lf 136348368306230) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 8523341879) (lf 1135006070465806388) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 124804099702798) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204310257855) (lf 8117396137233185439766) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88253503491431971867082756) (lf 16912539772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638143177) (lf 15301640246) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899561) (lf 124806918275128) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473719) (lf 8191147093527231856678) (lf 3473719) (lf 3473719))) (node (node (lf 90673421238059478307651620) (lf 7896017206044386557996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192781) (lf 119860458373196) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974511) (lf 747674507984289804) (lf 1974511) (lf 1974511)) (node (lf 3539303) (lf 1044939574134423612) (lf 3539303) (lf 3539303)))) (node (node (node (lf 9597722763) (lf 126452897726510) (lf 9597722763) (lf 9597722763)) (node (lf 93696104703966975552176150) (lf 13690830894) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825608357357961290) (lf 9298239994716249522262) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 7010501419716539875348) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 1035930177802911802) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 119858847760436) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 1022435872601735188) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211529) (lf 118757322850326) (lf 3211529) (lf 3211529))) (node (node (lf 56628540203047) (lf 1035947770123173978) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504331) (lf 138546787385398) (lf 14698504331) (lf 14698504331)) (node (lf 811083) (lf 15235317828) (lf 811083) (lf 811083)) (node (lf 3547567) (lf 104464745218086) (lf 3547567) (lf 3547567))) (node (node (lf 26941189349391) (lf 9150422824656682041388) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107586627) (lf 1026932871938179148) (lf 6107586627) (lf 6107586627)) (node (lf 132507057856721) (lf 104463000387596) (lf 132507057856721) (lf 132507057856721)) (node (lf 3473779) (lf 118760007204926) (lf 3473779) (lf 3473779)))))))
set_option maxRecDepth 524288 in
private def p34533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ba425c97b0b22212c47e81b10ac6181a4bdc62d0b2218942b0860506b61a6a47ec84b0d6e25ec6bb829b11fa424447d82c3115923f647e82c3115d25ee4d09190909718b4312869d0ac615846b38d7712f6212c16082c3048a29048c78d0692f71adc47e88fb00e5212e31c862512f6099401d884b2323268c039484b858a00ec8c7884b00e5463e2ce8223024a07da4bdc8af115a01ca4bcc97b12f201ca8c6c72f0dfd462e3b5875a8e071c0c06d87ed0e3542fe03290bf0f59462638088030f391cc64018730a30f26944d38072a30b089403951838d6a17941bc86eb0c62124a8c0d15509321684206840b039245fe0e2802ca2fb08f411d8370a2f71ab4117810520d612048bcc7730efe1ef28bbc6b30cf6178437251758d5e0b4c89551538ce6454a15bc2b70dc91e9e40587a6a1e716142f790f30fc545ce0d88072a2e31dfc3b9516f8ebe45b63fb87dca1ab161486a876ea1a31abc16990d0a2d71abc11782d1054d45a619985268daf20843b486ab0dae186415351678cd6131436a5165a112204a81cc2cd2071458e1b2915ea2c30fec25a847ea2bf1abc08284b9090545763e184dca2b7205c3e25159822641228abc6690baa1b528aac5970c7612628a9c0e9050142063e490808d9716ec365515187be13728a7c3f107a145361b783aca2970d64039514982fe083a83ec6b720660af481a823b047a441a366c6b70d9a1b3c315907ca28f42fc03250338d6e167c0e581cd20651ebe3d787678f821d9a8a2c3fb0845450e291856aa28316f430247b38ba21eca15bc633056d44fe2e886d48fd31fa42c2513d8bba1b8a89dc67d0dc5441635b863f047608f4882849aa2731adc24a863f057d1bd637a8814a1df1ab41b285b321dd1bee37d88130d811ece35687c90f664202892d1250f4d44d62e59134a26f071c89ac09f03ed1ece3d986d50df6184440986bea1ff208c3d950818d5a120c240857b21fd045635b811506fe420489946db8d561b6a899c6b7039a045415e51318b76177c302512f8bba1ba2896c5df216544ae33686d88f931aa441088250df61bd440987b522551bde37b87c8a257120c24085750c261afa894c0cd01e144662e8908e889f16d488c86d48893113c3188448a24f1764355866d05ba1b5a892c80b104d448e1bd83770059448635586bf0e96447e35586690baa1b5a88ec4e50a3d446e27685e3066619fc29750f186de43c288cc74b0d89445e0d481a30a11061e27684f1030d445681f86d4a2271bec3f18584a223161410587e5102e1d12887c6c7221b161440988230fc5442e81f908e8f771bdc3dd46d18d6e1b42884c8170f69441e1bf910586fa00b21b8c37506e200b2841d0830f69440e2e481f2a203437c41350ff8c2e1b5287ec4ef09e200b287dc81b0f2f1fdc3cb50f98be243de40a88170fe143d681b87ee8e8716ac86d85f10e8643ce41187eea1e3172c85950ef904a1bd43da88210df6204c25186bf0c2611fa876c5d121d71aac36b50e989d6195c2e08508a1cf054c0c650e581460f42871c4eb0b8a42ca870c2170be91d2e86588208df31be43a547478e8e437e40587daa1bb06fc10550db8376085c10550d98b2a164415b503da07a161286bc6dd218b431410550d58fee1fa2869c09f03f1434611782a6a19f06fc11782ae8dab1aac36a50cd8f66432e4118812a1931fdc3a450c78d5606fc16b820f0dba43163a487f71051430e06280e2a1830a540328765217f1fb43814521809e14840c3426b807a068c0a5817284c30984315826aa17b013c0d281848193101424a405d81960324320405980ba016403b8090a17708d415b50b9885210c432050b7807601ca854c52306a642a285ac14b02e142ce35b81c70b4142c62f1836f0b4142a602790a8a15f013c0d38072a15b067414850ab90221d3a854c18900560cd2853c43f08761902852c05106a601ca851c4ed0d6619ec32050a1824a09a284fc2e905da3ea2397c8110e5d426e0d1909aa13b0ba47bf509b809e052c0c45099809e06940c5478b901e1e2a84bc6a90ed21dc437d86f710261eec24084830c2615d43635095838e07e409182bca1271ac42e086570d95424614f8072a11f1aac33682df0db942361ae8072a1171ff4405876ca113208c3b450878d5608bc33682af20aa1b5a842d06909b1420e37a8824a10318fc24d45678ace126a7eecfdb1bf20e347ee50498d6e412283fc5c903ed413e271864f0b62413a83ec58d056d41ee11a8268a0f313ac28350778d6a0dcc24c50758d6a410a839c6b10b8e0dcc3688629093141c614d8264a0df194435884ad0d9941b61ab869aa0d704141575069a06e1f0a833c0e90285419632890638d621b32830c30d0059417e0b48072a0bb1ad420284c706f2124a82dc6b5080a131c1bc849aa0b319342da82c70d81415e35586d90db618442b886c0a0ab20943b5c8170ed5414e11682a6a0a31ac4365504f82ba13f2826c6b7056d412e35587b30f6a1bec37a8813104a1afc2b886d4a093071c15d5047820a06fc240861f055d411635586d9104a1bd43da83650b6e410430d847ea0870de4202849aa0831aac2ec81bb0dae40fe2c28825207b205c3f2503b85f20d343298314a0731ab408282aaa06f208c4105035893218fc15e50338932159e205840d005915962b280710acd) (ReplayFast.packedGroup 6 0x432c01e8d4f11fd372e7458832905f05fc28e4821807200f4745883a8eab00e401e8e8b11662264163883a805f147c410802f11291cee2ec86d78d521b5a017c5b5059a1aa401f8591005e1a0432688c111aa20bc43281bf045a414c271815d0ed2208c3e6873b0eaa13ec27e81df049609440cf8345042a232e07c90c0904300e401e87e31d1620d23f1c2cd0ebb147c01c803d1d161934354803f0b2220cc41d884920a616b437d451fa1ca019c0368015030a432c01e8039234600fc2c8851f23421d743f18821058e217c45e88b105ba05fc79681dd1bc1208601d803d1066216441a884d05ba05fc79682491d111f8e033806d002a061401c803d007e2084465866d0fc6217c45688b10bb206ec16e84e302fe3ddc7968de109ee076428e89b38e8e082a3f1c06700da00540c289b310fa1f8c4cc49b382ba1b0416e886c919700f444888bd134a46944d948219066216442687e385ba05fc7b7475d807a00e48d188d5112a219441c85ad02ba06ec163875d03be2194033806d002a061401e86c104023cba3aec6a90e821dfc40f90588d8300f47a7451f80ce01b400a8185219600f401c91a30d5200fc2c8801300220b3417180ab01da469c3f1866d0a3e1b04163885f116217640dd817f0eba3b2471e8dd7027a076c86b475d837617640eb81dd21ae372c09e8db28d8300ec01e8833106a21340bf8f2f048609241748e868a3f00fc2c8806d002a019c01e80392346061486582e3234e0b34354851f10fa22b44248999037608ac0bf90590bb219b440d881910261fdc40588230e921d74410820f11960a0228fc03f0b2201b400a8067007a00e48d1818521960b8c8d3866d059a1aa42d6864b0a3e46ac42f88b10bb205fc7958de30fee206c3604de38376138c01c803f0e921f74105851d03b213dc6f151ab807a0574795894b02fe21b23edc4e30f9a1d5427d824b0a620a0c34e451f8c9616b433682cd21961aa401e8833106a21342ec817f1e561b0411584e3103620643fb880b0fba1d7428f851d04f60c6c29884f7048e1f6a8d4c64b0b5a410e35486c08fc700f401c91a305c6469c009806701da004405586a911aa2254432883911ae16b432585d9058e06ec0ae86690bbe0b3401e91990fc6208c6858cd71042232e09e86dc8fc7138c166919910461f8c41085850dba0d8425984c50986168446588cf056a410a8d3c06700da00540c2803d112222f44d288e910b226cc16391a582ba05fc79550cb89da432a8d1c223038e07d28d0c6750fc9467e074880b0eba09f28ccc4e30f9a1cec27d81df231b14c410886068eb31d6439fc7f70e7d46267a68ea3048e3f12887c03b007a33ec69c82471abd439601d803d0caa41ea361c6a90d85414e0df9052a197153433b862ca11740240bc8211041540262a68fdf8bb6181a36bc6c121961b5a7edcfdf09ee3f6a37dc6fb0ed13e0621586409d533e0428c90088d4f00ec01e86a69d4f1abc0df82cf054d3a2e11181fa9b3f00ec01e892c9b1b00ec01e907a9acf092c3e9c7d30fee1d626a7c17f1e5d1cf63e8880b0e7924b614d82609253147452082a692471654305491fa1921dba3fec80b07f21ff248dc347107d23b684586209097057469c483fa33201923f3c0652332025a3f2c5dd0dc91f6e01d803f1d163a9c28c8ea88c6b177c303462d8bb614a22c8c4eb0ca6155c283444f8c5a00e401e8635109616742c8860303ea0fc422746a78536099a227c54d0d6a1acc35386b7089e256c2d784e30d6a1acc35386b70c961f922cdc7f70fa5113e496892311da24a441f891b0cd21754162891f0942113a2c8c62d007200fc31a854d0a62212c27186b50d661a9c2cd85910d6e182c1d887db0b5a192c11187e4889f12dc22747e591e2210c48a8963129624dc16281bd0baa0d94251910e8fb708442718989138224244d789290cd2175411185af06ca215444681bd05ae16143f387e51016205c3ed874512f6083418d90e492f7175428d470190061c04032484fa3120192316c97b0c6a158c316884f00e5348e032918d02bd1fee3e8880b10311c8640787208c6f205c3fd86208c5b18d44bd862d0c4a359c34f86030c6e4242381c70300c918de6cf8d5d0c6e18b4026804b009e01446918cef1a9e36342268203083221ca855c7ab0e2f204438b4c0589463012384c709215608724fdc2c313f546764f282c31401466e03280912333240437f5195894246526b3c6990c06158c6b35197894612844904d679ace01ca8cac4a317c1359e025804f009a359c6ae8d2319de353c13a820310cd464e61d8c47093e2faa47ecb4311fa2e528c8c22d045e2b7a8c7c80b0eb936be3278d8190161ff63fe86208e27203c3894d078cd217542268d070895350e33485d507a60f44683c4b306361b74880851a948345b43b7484f8b361644427490190221c2247ec2d714dd213e025805107a118d6425897b0c6a18b42c886250c0e1a740d8884f11fa01cc85780510a5229044d8484f909e23f601e803f1b5e350c27b8d8091670b141618834909f1894316869d03621acc31a85910d6e01cc857801d00a214a414d822305ce23f45208901136a22cc46c884f02ba0b0c1698f44948336bc6a785191b19212e4bd86350c5a1644312884b0aae181c283869d0a1206c401f8073003a23f60d8829b0446)) (q (ReplayFast.packedGroup 6 0x1afa8bdc5c709521b228b4c5b3094644dc8b0d0cd0d7d456e2f290e4a2ab12bc2e386cea27b1bdc26c513b8b8e12bc364513787f6128c895c36508fd436e33e84cd104543060ce90c0a1af06ac0bb50d38ca21a72867c1b30ad1431e10f8072a12b00a40765087819a03b2835c3650905414e37f87530439411e2d984a5224140d62d686c6a02b115c3434e8b837e0aba6a1c67510450f3e2c983ce9a0f3e1c28c901492f70be419a48238bca1b8a3edc6ed0de51b0632787da889f1b0422748178d56341a408c6ab1a851f9e01887e6901f1ad48c0480b8d56435a404c6b72129200e16a90468113012c044480185a245ea3a1c2170e85159e35a85668a0f13ac28342b78d660ada3ffc5d9218d1fe635b90348fef1abc83547f585a6421a3f6c6af20a51fae272897a8fd316fc74547e18d5a45823ebc5d321b51f462e590d28f9f0b3c86747cb8d5644aa27cc4e309f1146e272851a82c300d40b0415f806a057a184c03706110c2e01b830a812b00c404a409180620242049c0310125025e018809681d7011407540dd80660372054c04301510606023818081bf00cc06f4183808e060a06dc03301b50c86024832086470124191431f80920c7a192c04906491b6635586d88a3b139428e47c1902e1f3a383c8230e0d0bde41182f68e0b208c382479f90461f5a007c7ed001d1e1e3f687868e731fb439c47338fda1cca386c7ed0e191e3e3f6879e8de3200c378478590061e1238cc8030e311dfe401878e8ec31dfc3b047418efe1d023d4c7cb0f511e663e587988e4f1f2c39347b18fee1fa20a4c7f702911e8e3fb87f48f43202c404475790161d5a3bec80b0fa1100e3be84028f131df43c447958efa1ec23c9c77d0f411e0e3be87928f031f043f047798f821de23a9c7c10ea51cd63e087348ddf2044377473790221e0a1b6c80f06d91bb640786ec8e57203c39b462190021882394c7ff0c411c1e3fc86208b0b1fac2c244038f46100a1b6c79506d90bde3c082f682931cac0a447058e520522032c70700c91bfe38280648dfb1bfc03246f38dfa0192007c6f3001d1bc6378800e8ddf1bbc00747b582ae13f23b9c7730efe20b436e42ab89860b6408282a90c3e1aac15585830c3215f436e8825102e1ed424342a78d5e0a9a157c6af055d0aa635782a8855b1abc15646bf8d521afa363c6a90d8d1b1635486c48dbb1aac36e44838d5a120a243c6ad090d11fe356847e89031ab424044858d5a121227dc4e309f513f627184fc902b13bc40a512f8d6646823f2c6b30fc91a9e32a86a68c5b13b431647e387e21f8a3b4c5bd0ed144a62e59136a22f1acc89746cb8d621b2a881c6b32279439e2659182a1cb1acc89d50c3809e439a290c1a50a4142ee2759116a16b00ec86150a9838e440a839c04d2251032635a80c8a0db1adc85d5059834642d281dc1a92151061602781848313013c0c4418d809e063219ac05106691b9e35986e68dcb1acc37246e98d661ba2371c6b30dc51bae35986ea8317013c0c54171807a05c224bc6b5092d125635a8494857f1adc15f449b8d6a126a249c6b50925126635a8498a02312a4839415589e20552180c4ef060114be276852e81e3013407840ef809a03ba055c04b0155028601c80a081c700ec07140ed809a03b2284c4eb0a111436275850c8a5b13b4296452b89da14aa294c4ed0a51149e276852682df00f40b74177807a05da0b9c03d02e505d601e8174862700fc1894311807e0c4218bc03f062d0c5601f8314863300fc18c42b98d6e0ae215dc6b705750af635b82bc9f0b1aa482c450b89d6142a287c4eb0a1d1b3e35886ce8d931ac43644d4f8d52353a494c6a912511f7601e87dc8b2316e42c84f778d6a45520c3c04f030d3b2601f903a9d53076c0eb8ddc8ddb1bb400740898156021c04485a081b3019406c87170dfd3a267c885ed1f093a1e0bf85371f2138f622b8efe9bc73ef47d986851f39375e2cc81cd03961904204c407081200b26e5c6270c5e1a6a6a7c6ad0d5e2f1a643c5b102ba077a4d2c4bf0986321a494c6ad0d56327a486c6790bbe13b42a69168905f39941018f7e90433aa480845078ca641b428346a58bb2175456346a38d46188c352481586a20d5c18047e38bbe0dbc1e947dd80d200740b947698bbe0fc430546fb8d521bea3aad0370f9900be01d803d125a00ba360c83910660b3c41d451f89ca175c338882e889f213441c8833107613942eb867102fe06fc494402f889e256c28f803f0b221d5401791a10d82217c4568899117a16b43a4c64b037e1cea360c44f005e46844ad851f0eaa00fc2c8864d0e9216d4360887d11f626940dd873b85ae1cea360c44f12b6147c3aa802f0e9205748d0876910d2224416c86c08ed3113c8d0876905aa0b844864769807a05747a74749807200f43a48dca8ebb456c40a47498a3e1d7416a8820805f256c227851f0eaa1aa401f859100ce005403682cd005e0614865876910be22b444c88b109c606fc1178749054d1da6033806d002a113c4ad851f0eaa00bc0c290cb059a1aa401f85910fc61da443e88fb133206ec82984e50e9305fc33885d70ede1fdc3a487dd0bbe082c8c6851c91ff14c4303476990da113c4ad851f0eaa00bc3f1815d002a16d4326806700da061416686a9037623fc82987691046177c8cc48ff82ba) (q (ReplayFast.packedGroup 6 0x4b8e35b82350caa0af42cc86408fb705f43ed52e1838e458c96fc62b05794b763a586c48e47037438b872295ef2bdc61b52db8bc61682126c75704994b6632c823520a2163415e4153a542132c0a952d78c8a1b0a96ac2e325a70ae415d86330b2a1b92968c70d0e354b368a392cca59f198436c52cd8f5a118a965cc2908ae3172964c66b0db14b1e2d986c4a58b185c2bd847ea58708ac13e52c19056207495ac6db0db215c4955c6110d7d4896074827c997719849154af7a44a2bdc65d52758f7a1eec8b8882b2555458e2e4905095ef2bdc24e92b5095e2ebc5f391631885202e2ec880a95ef4ad45b090930d5a1274630866d095e4af48478827104a49d494e90510c56190c57b861b17ce31341b285af090640f407f92bf83720af257bc6ad08fe15fc1b28d8104562bda93ac6ad0b46172493a861b17ce286c1b2903d03762a6295ec5d915314aee0ab84faa573178c33f83330a4d4ad695a8b60a56f057432784faa56b1eec4158c6125670b7c3e552b18456360265dc47319754abe412876b0fed4ab617086d8a5570b6436d86d90afa186415752a985c24a92953c2c30fd94a962ec86daa44b2d84239849d24494a8e2e48a1aa5430b8c90cd2172432414294fc6631b014a7632c9050a5370b540df87f6a5330b540df87bd22e21fda94bc10505594a560ae824aa52705b413452918b662bdc11a85a30b6616b42da8a0d181205b4404528f846a375c836528d82fe3db265dccbb18bd4a2e8418482a5131794374528782fe454a935d1230b4132ee65d8c36a36f196c8db522b8d7e1d2c36c4cbba4d62d8465d82df0cda12749155285807a00ec130522ba4564962941cdd7057949ae5b08cbb02a64a1494182df0cda127411a923f24b21b6407f8825057a1bd40e3926b0d7d4a1665d815316c249fc941c2df0962400c7f98b07058e286c940c2eb225149fe11a86550536049c132525f8cfe19028f9c5e323e548b632d9078a3cb194c8f2515b8afe11fa86cc64d0b6a497a65dcc6102a62d8486c8d4323de32ec8ad922ca1b3054c17186e70dd218cc86c527d80fe00b293dc5b50d7d48b6354849d245932ee3388667197548b691f9223245a2eba93cc6770a5d49de3268b06a4eb11fc1b28be6a4e719e493752718cea49ba575c22f15d549be32a829b0d3d49b62ca906c98f319c43398c78a097412c840525d846a0af20a9cc5f02a630da913c16d0a11054e0a99227093a2d8492e8c6105be19b43e59259104a03fc08286f5247e2ebc35f904924d716d450d525d82a6489c2678b61093a318416f866d24b2253c4a880ff020a2ebc92e90491fc22c1c1638a1a82a7489c2678153096149a6880851ea4cf178c932c67f0a51498e338817f0a3e45be8b7827a82a70dbc166849d16c2054c91f8c610cda1f2c92c8825129e254407f81050dea2ebc35f85a30b5a16d46268a1b21c6027c0e387d107960f0c15e816501160ec411e906082a70b3424e8b6118c219b43e59259104a03fc082894f12a21bd45d7925d15322c1c2ec864d1f0a1afc50d85770b5a071c8948c4d057a08443298153101649860bf8c54a4bf0b1c363525d8d6e19e432a829b046a375c13281210579496e11a82b8a4b31f2436c52578b06120a92ac0e908ae108a929c1cd057549462988528a49f0b44117924d820a0abc2c1915ea49706ec889524981d23baa923c1bd058a45aa922c7a10d1548b6082822f2459490e07484571dd549060789073019e0ae291fc64518b9489e9138c36a47b08bc8a9523b80e211c291cc17f1efd489e24e8b61244b48949138baf0bca1b94319811d057148de33a92358bca1b92913d227186d48ce3108422a46345e4241522f8c8a460a575c22b15d548b640084810b02471a913c2e3244d48ae0828baea0e3195483852298b3e07da913c49d16c22ebc912c4cd244620040df8a98a4470fec614522181d219cc8a242a9a12e0aa290fc2db05a229e290ec1bf1001486e0d3818aa433161c2c682b6a42f188c31590d90dc948568668482a42708d4132521186f2124a907c7170df948360b685c50a1d045608a91050571482e17191f6a4130dcc8f6520782264802902c5c90d91480e0e3904ca4030dcc2558498a3ff08d4320484f909e0faa8fec7bb10561b628fdc8250dea1afa8fcc5ad0c961afa8fbc1c720d947d60b181f2a3cb19dc8f251f386660f328f8c2fd062147be33d85e10dc547b62e5809f076547ae14d869ca3d314c434d51e78636149a8f2c549227b149c2968587217742ec89e51e38e96410a0a9c6770a921a6c21785270a5a161c85d8152a3c3044c83e51df8226126289ec185029614223d4d13d103918863d48620a3bb178433d835106be149a8edc1a90309476640e86be82a7054c0c251d786121e2403251d58b82474e32b86c8a3a302241e851cf8f3e20128e6c29b0d45141e2ae8506a397170c1879078a3930a0c13151c78f7618828d6c5c12359471604280aaa3871bd440351c18c8e14d434451bf838e0af28dec7530dfd46ce0cb87008ee746cc24142ab85b21dcc15551bb82ba1b028dcc6ff0ea6086a8dbc16d04c546d639b8308a367433436351b189560eb28d7c0eb0e421bca8d6c65720f146ae33a86e2a34f127c1b287e0a347127c89551a18cae17048c65199820a3c7a8c6c4ad0d91460e25291818b66) (ReplayFast.packedGroup 6 0x4fa612280f901b94f9e1ad8470982714cc60953e58a6a3152005c00b02bd4f8e12492eca7c31c6c06d407f80fe02aa9efc03d007207e29eec07701214f6e27584f125f9338e05b80af19c54f661248b02a7af4f5c67d824319e54f5e12282471a71348e0a38d22a7a74f4c37e53d58e021bf438580058e2e00129e9c71701bd4e3e9c785f09a3b0d4468e53d186a211c29e7ccfd083233c23efc5a50fbd315e627853318ad4cee59485351659489e0569146a37b13ac2788946994f328c650853b194d328e29a85371945450e317863b089a0ef422550bf9b5a36743428d64a15f160c242507589d613c4764c1af02e5365e25a83fb0901361e27584ef06291e063c086fe9a3b13b4277842f0669088611081b50c0d267e1aa83a307ed25ee27584ed00d601a42b4495da37a08624a3c1ad02e520c66c38d97083234723d7c111021a00b2280c5d10cc243aa222c65b244d015602280551c55097e85f846080af0a543d7846280ab11140248e6901de10dc736897b00aa399c7648cef0cb614044a38e7680ab097c70b897b009239a407784371cda110422280471c9220c402a88a1009a01cc85781a31cae091c72140558822000c000805500ae090432c80dd12ba1c6c38f87870f2a0c242308381094a39cc258811d20e9097e4bd80491cd203bc21b8e6d088a011c72490b504be097432a865b1c86395c6778e67133e39dc0d49142933f1a1427b899e99df0be418a497b809239a407784371cda110473a8411008e39241958353069e0d3484d8e771cd6399c72184d509ee000c02a805708c20c2c3d6c7870f59251e0238e492676395c34289548a4b0de41e94445809239a46778ced0a4a11149a580ec8a4b011c72480491cd2251c2928ced19de4d2c0784947808e39240248e6912f6399c84d903b1c86143473b84f7128d4f360d38188a797052c0b7442187f610829e4c23b039641329e3c52f23b6149a9e2c50f035e41e29e1c5c3061a143a9e0c5cb03f14db6323936c9e9719d49d44dfb9bf63d2c0ec8fa2a77f044c255907ca77b1e0438e51058c7e44122b3c59f039607342b35245a48a209a9ddc2230c0d4ee633690eaa3e70dbc1f891f2a76f0dcc24953b5835a05da9d9c67f251d4ec62ed854d0c094ebe2dd929c8c1f478c36a460d8c1e161c30653ad8ca21b2a9d5c63f0912123c81982bea19b433424253a985c61b929d3c6650942115c8e1c6bf23861a1a9d2c3332572114429780ed03524e8e0138184a7431e7c409539f90361e8c2f7539d88a6112a882c49b06fe4412223c3330cfe111a9cdc48f20f94e662e281f6a72f14ec34350b189da42c29cad171105a43aa9c9d36b09f51d3e0598219012224043a753918d124e3e3d087f2a71b151c2ed8604a71706bc0bb538984561c1a9c3c30307254e168668480a70704140748ec6a703185430886130c86463c3d3827d08460a0c229869ea6ff17449bec5a907be17ba9bdc1bd054d4de629882110be14dde0a581848fbf1744330853b0fbe43aa9bac3030769419e16f9066a39320a4413859b0f4213ec344815723914d869b08828a6e705b42e281f2a6e31f043f852f9a5f2209a9b7c53b09f64dac344536d8a7613e29b5c7c1100d4da62f784d70d0d4aee2cd92baa6cf40dc875536584720384132536383f607dc0b181c900594d863d185f0a6bf18c4350535d8c9a0b0c821535ba1ea1b523dac3030f694d6628c902ea6af101490052278b8a489a947c6b7251d1f7e87a85ee8ec3147c0bf87df0ec20a029a8d35101d94d5650a8a130942287a9a9c563005e01ca9a8c0cf01a24d3e349868d0c814d36123815ea69703440678640a6931c2c3bf831ea68f02ec06e43b78ad249e42b743af876e162c1d753458476072c15e534381ba0a449a0c7670e394cfe19c82f101b64ca4184533d8b8a142299dc1a705414ce627f83a106254cde2c6859f076517e62ff85f90b414cd612c80e287ab196c28743cf879e0f52999c5e10dd51e2618487890e21341e683902aa6630e9c1fb439d873a0fda997c4ab24114cb62c3859307654cae50e845714214ca63c4871ea64f17b481850f98b4e43e2992c33f0e014c8e07480ef1dfd4c862c5859f03e50ea632c86c8873b0e741d485a0a63f0314076531d833600d402280f5228d4c6e0da835f0d3215ba98cc0fb01761064075531786de0eca98ac42f08d14c4e8b68728a623141418a40d381a6190239ac0bb01b5140e281817280c3018402f806302be1cd438e870f000b03740028090a61f1cd4387530da5a2036a985c39f06214c2605e80daa60f034407853058e2e036a981c7350e3902a603a80a8a60343ac97fd055054d4bf60d58172a1f343e435f52dba2464b6a92cc4a1096e49628a5c03f22954bee62084a118694be63d08688a5ef193c3238b08a5eb0fec61d44218cca115c25a8420a5e715c487546198c320a9a6c8c3471b2135266c18d490a323662880c3fb18791fae334911f22021faa978c0d7005925ee1a6897aa5df1e8441352ed828e057a975c1eb02e14ba63259120a52319b491552778db62bde83484dc82a72bdc5b084ab095a12740a982df0cda4a4462f9277245616cc5f3529195ee2d840a9866d05be12ac256849d048249fc36c88250dea317c948923f0d7d4b9e29886a2a5c719e4971415382a63182972c31b084d)))) (q (q (ReplayFast.packedGroup 6 0x13ea883c63f0472441c24d4495a9ca1ebc24a8497081a539e1bf802ca9cb102c1be8492a9c70dcca70c09f0b960ed290ac365094648548fc54df80560bfca5254dd82c60552a6dc235237d53662d2853b0b361e8c9b6838b0bdd5356a6a863f0925535e130932103e2047c24c54d5892e124c314840b04c6058c3d7516ba08645948b554d38b7e53460e381f2a99f14ec97cd2f90a0126ce0bf89b3295d53369a291bf02e1532e2dd87e50c464142a64c1b50add4d862e885a50a0214ec9b052a38b764a8a8b7c17f22de531e29a851ea937204c2be949aa117422c86554c5a0861d2c95954c39f0a1d2c95454c18c9e14eca50512d8b7e0de489652fd8b964f0497e81f68ee70d942518772a97f174c2ec8c60a97b1b3c83185870c461b92a5dc5af0b62280aa5cc5af0b4a2f9a9c8d3910be14dae2d8864f0a7652849b592b6a96f14ec97747c18b4a14cc3e094aea5df0b74a5092ef0a0152d616381bb042e3e1464394b38e82207a8f1d1e321d552c69ae9165254d52be299851ea6f708b4160937aa95b088c54c53ed8a764fb2a50c2890cce1a2202bc0fd00ad4d4e2b09352a5b713b496d52838d6e4a0a40bc4e5102d20462728810a07f1aac81f51fb8b4e47eaa40c5a729411eb61a187ac88c703ec231540b8672502a04ac19101294d0e07c93429baf1adc6eb48038d5e200a9cac66d272951de07e9480a7370d2ca3b460f8cc2183a833c4c520cd1d863388760891312249cd42ab89860aaa3a1c5d30e85529e11794a6a94b1784a5253b98ba24ee2a55c5bb0d9d0c261a58308a8bf013403954038362517a9f1c0f928050c861a28320a69b06449f142218b7e08828e0c19b2699054e259815289d312fc95944e78cc6470217bc4e705ed052627481488e0b13a438251d38b86474aa3dc1af28f54ce61ae93388a0706bc281425d835a0972291c1a90a454bb60c892eca6db16949b64d378b1234da9c6c5b9271902a605680a8a5d706ac97547cf8d5e1f3a9bbc1a326ed0156021805499df0d3467754a986ae361a999c67b2665483632d920ca0b300f482c539585a64e5486854a7837a0b4c15354a58cf64f1a81fc4e5207e447a8fdd1fb277151b611c946ca9470dc48be810b057952868f193b8a3a712bc8e9517f813e13ac1b9880f076a16840868111061a45faa4fc0ff101d1b0e8b8881f0d85527633a9102a937422415353c38cb605b43e893c303920714016823901c209a2a4cc3730956125aa4ad42d0a4d5246a4a8c3f292228542da85ab188e310c32b86caa923524462385a71886088c2d9876917c1525e3368b5ca9235254a488c3ea92b168c2d785ad17c2311c25786cea92745e415650838906420c36e54918b46195c36486cb188616a42578be0a91f15c42bb9300a91b0d7c238548b8a3e3102a44c313004a0282a43c1ab02dd52161ae8603036615baa41c6370eb609eaa34c4d728d150e61889439062952063428294a8ff011407b8700a45b05bc9168170a8fb194c284547b8a0a05caa3cc0bd01f6036aa3bc1a128eb03f438047858b7e1822184c0fd0d0a1192001c0370f0a1c040018308a8e716542cf83d6a8e3161c2ca81f2a8df19e4228508d83664232a36c237005951ae2ef836f0b7a16828c5c22f0502462c153546986820e2c3d6c7ad0611519e33e87e4a3ff1adc8ff5465895e0ea2859d1bf2166518e087810b21f9518631486310d3d517e0d681f0a8bb418c32886591611516e41686daa8b308d483854578a9a1a8aa2ad44f01e21034249545382ca0552a28d13f20d2137aa27c43d20e61262a26c4050992124aa25c5a726b9183e322860ea89306fc3fa54478c6218a434d473581e61cd2a22c44101e11c4605a8710a8872404a12544189ee3092a1fc0830669034e06a80d2a87b0e3c049c075012550ee33c8470812702b404954398b8614220f4c1e90b4150861789420a86f0d440394ca399463152a1ac6910d2e0172388c07701261c443c9c79307d150ce1a89314a60b091c14b47ab8e3a1d9c14b41fb86be501a0f8c1f10b1a07ea231c463260a1eaa3d6c7ad08c1148e2918188a8630bc418f542f86b20c52a16c2f9069a0c42a15c35708d150a605a838d0125509e1c78092a84b01dc04954238cfa1334373542186760c7aa0fc1b500e5507601f835700e5506e2ab85b90c0d50661c58308a82f03140785415835e4292a09c35b08dd4c960249324a823004c00d8072a683004400c807284b7096c1298640800b240400240dfa682037aa07c3910125503617d8312a817012417891d684bb094c0b9425581c6095412e86408107178c29440818102020c2d0531186b24c429e5c1a327951c0e0198702a81300cc07d83470e050c8617885190641501e01c80728e6f0ce4178831f06121cdc3c651958c8a410a8c9d195232630c42528bdea32b46548c95405a12612c2987c0bd267d025604a930f25d9500e05e824701b9500637f876705214ffe18a802901c54ff60158172a7f702f4855c0fb01b642ac230443d887a4c1a9fcc37909314fde0c493f5804602aa0b0c191028e05829f9c1b5035a1422985c5bd076933f601b8343228d33d61aa930a8fb333d428c8cfc8f8313ec3e087d89a6f16649f94cf9a7ae34dc6af824919f14fce0fc93db03ed4fc62e493ef8c4e41429f6c53718954fae1c680b5012d) (ReplayFast.packedGroup 6 0x4e62b15c30d075955be40d90f90b360844ab794e8ac530a2496155138b72196ca895627a91e478ab12c8130afa422486847438a6e05fc3a15623a68a0632b10c1bf2ac9497e276925eac3f08bc15755ad895a56b2aa0c01b01c51fb62ee87eca15f08bc35681052a6e550485755e7844644d42ca87ecaa4b132c1bc95252b0557562df8606aacb55941535247858a491cab2d1650d8d417e2ed95d48fdb16fc111860729fa0d7404f905f0fd115e60b695648ae7579c2b985790fda1afab0ec4ad2c3717243675619895a418cb0bc6232b05535eab294d6ac2b14ec9b856138ba25202a98c5e10cf654c2a79c53b29e551ee0e2947aac231d5c125560f895a4782b06c5a70d7d582e1119128ac130cb4180560785b63f82126c24d10315816238844cac070b749b354d38446534a89ed079285a44f2aebd5d70a01497e202925e89530dcc254917b0c52124aaf7c2d3045e124c24c84b301fe57bc36c5601895a52aaaffc1bd272908862dd929d04460bbc15081ad28e20882afec17f0eda463c13d55fb837a0b049ca55f98c461b2a8adc8191026360487f915a94831f3c520851eabef0b1c8f155d58b725752afac5d123f557b620284c72bda416a857d0af055d57ce0de87f6abe308f415c55efa0aa0abaaf6c67f0666421c22855eb8afa0abaaf4c1a9031523b60bf851c8aff160c2bf88ed0fed579e35486371b02209440c92f2aa6f0b4411781052a6d5796330913eabc713b42b28dac8e7b1cf464347d382ba4adc3e98250abc30b8487555df99de0eb2aeec2d926f54c0616b85d9037e4c02aedc21726c1576684487ccaa7f0414357929b2a6e1db4a9f8486abaf20943b5937aabab151c30355d3a0ba047482d55d189564172ae7c59503ed4ede25593b6ab9b16e483c52f3a5e61afaa73d4e529ce124aae5c5bf03ed57268bf82230b2a44d2925c3652495571e29a92b68e770b140de85b50e7557163da87e8a7a3112c9e88450994314ec65055c38956538a361c2c30d8557062d287b0ab7f02f49a15505aa0a54b403955bd85aa52c2addc113237d56e67f58ff50d0a3f12adbc3550c1156d632b8508ab6719f43205513aa5a544aad6d0630c5218acad655b1896648aaad7c4050992126aad6c113095a0af4ad5c59f093156a6089905aab4f00f401d8268ab4b132c37355a381fe416aad0c3330cfe567e2f193c6ab3b17648f1559b8c661baaaccc81d230108ce2ed8232a92b19fc941511189ca175c0bf91108e5b151c95c42338a8e525483c4231846608c4376872d02bd565e08284c324ea1202acac4c518d1564e0bf911cab23177c1f88608a6cf176487547eda6ce204a361c6c30fd9563e51f84c3146156361ab8470ab170d4c22455898b7a00fc01c957aab0f0dcc255944cab0b19f426486e6ab07132c411558189924392abfcff31cb604f4773557d8b7a0fc498b557b87e255e61b783b0aaef0fc41b791eca16708d40e390b30fa2058ca51557586aa0c62a87d50f278d55ce0fc83b4aae30844ab7c15703e14e263339388aadb1e8c3e3556b842217daab4d0b908d554b601f803d0a1d544ea89952caacf14c495c556583e204ac130529f89ca4a7a883d1070b2e1902ab1c6790caa08d46eb925ca20f08dc88355618bc6149aaafd46d0c8155761bc8496a6bf18a49af555b86921c02912c67324490fa61a483e89487290c2998a46aab319dc29355578c5618cc35055558b8651f2737c12f1cdd554e02780510a5d331e2e78cc6aaa316cc1b28394aa9f044ca6d554d82fe1f5a28ec5cf0a6e198c28e554b8b8a142aaa4c57b0729551e05e80dcaa8b14dc3318688aa870dfc1be946d005a058c1315337813e4cdc89a53f3880a19028dbc65b241a111494991b727e60d6485b537586c24dd2a32c5c728c94dc69b693710bdd55063b684852a7f15fc6c054ff8a5253fc297474784161d1c28e538f8b4a14ec9c794c0aa7b43243d1820b0be205e492854dd846e5372a9dc5e10cf614a2a9cc1b90f61031e06380e2aa6f1abc3db87bd1b0245c42c082aea9bb0714a6e41f98b16167c0fc5535807a00e40f85533813602aaa98c1790a5154b61ea952d0a1154be90684452a5b0d641884c0d8b521694606552b8052045a949c65b25254ac633392b0aa5319fc3165527823e07e28e7c16303f144160b482609f6b393c7da813d1dad41860bf91ce998f14dc2f845678ace441415e4cbd8cb64182658ccc7196214d465e4cc18a763302a92c6310935548e3ad827ca9071394338817f290554863d185f4a6df16949b7551fa6e217c2a8ec5870b260eb2a8dc357062954662e985f0aa2f1524a8ac6770a5141862e1907920c21422a89c16700591e4e3c98064aa231424286834d05f2170c188550f80a20cc4016446d80e211b2a86c5331989542e1ec83ae8f3f1e7c3f755098b2a16642cf91d0995f14dc6575139a272167c24b550781da1142a82d3c500e20d640b78508a39f198c2e785370a3a473c34455038b56078a830c16720c14f1628793c502dd5406330866b18554aee29d86470b4a4d84280821110524aec0f954ff86a615baa7ec2230b7e182aa7dc1bf045e53e60bf94f784f6082c864875ea9eb3d3c0ee8dfea3eb07148fa54f38b361e8c27d81d70be153c629885f0a9df021c15e54ed8afa43aaa75c6610cda2d8aa74c5ad0c96)) (q (ReplayFast.packedGroup 6 0x30da556ccfd2aee2ab2407c64508fa0b4c333880f293f16cc92a480fa8d2203c5f184ab18651e161f88784901f51a4333880ea8d311f41698667020a4962935c5df24d54de61bc849aa4ab12948bfc4bf24552c6eabb8b1a99fb12dc250922a8f7f58f4161864508fa0b4c33385d10a02169cafa8829104e127425084a50f461e8425393690a6217443df8445101f2a545f18c33037e0dcc90494e32bde0d5420583148f7f227c57f8aef1606228c35a92090b960f648bf85f50b2a084489a44a78a02209c3d087df09ae4e5a23ec00305a611f428088250dea129ca258c46894f000c62384a7049e2852253c003188e0b4c23e8645045e199c2808827231e0a0467e84a72bea12742d388290f46174492a80ff1862250c49f8b01187e17143df85950b3e203a92ac2d308fa08bc3338501104e463c1408cfd094e169c412876b10521e8c2e882af03722c043df8c3e99fb041411782d30c8a11f4afa85a70a0220943b588290f461744a2482af0372295c3df8cfca107000c50f4281808e01141404cfd85a61404412876b104e1e84414859b0cce08bc3579449055e16046c083ff07f62a54a6787df26da4e5c14694688f7f11149bc9372894f1914afa8501104e1e84414859b0ba2199c9b094cf0fbe4db49cb94d9016e0a341458cfd0f7e129a0afc15f09f91c3e27185af0ef111f623e80030cce311c621963d049e0b0c50a8b012106111441485310a8e2a4c8b6948a88fb000c1698667045e1abc3879255188e310ca488a15187e1914a4f822309c62f8489a81b915261764b0194491052209c23e87b0a93f128c91591810ae611ec4099037211253b292ac70f24aa310c6188943127e28545f082230b7e0dcc255913515261654a4f9448aa733164a638a9ca4ab000c333822f0d5e30fc27186470b5e311c61890831052209c4128d810dea0fe48c0849d0f5a2a4a841d60315251eb60df877906c257ba23ec47d1b011c3e1278003188d093e162963c80070b4c3878501104a1dac884824f0f5a000c92a91d48007093c3d684b705a61c3c28088250ed6209c3d08667045e57eca9c95d70fbe4e5c1f284d72106191c16987df26c202dc28088290b364db42d284e3104e199c11786af299e3604146828b00061d4423e87790431575e117929b152954e616995d72a722c0ca328be2abf71404412910925470d9424f915e8f5b424c169870f0a02209c3d088290b36093c333822f0d5e4a8c61f84e30c8e533c9b693971b020a3417a83fb0f5954e632382d30a0220943b588290ba216acb2c52a38e1e0e04a9c50d1abae2c0a387d0930e1d24d6222920d0a620d643448283218e15e2387c24f05a6199c117870f096e45d4413918f0f4224d4868864725462f9c2e3913b095e51943118b0705120e64a50827b09ce286c298817918aa027c296852919de56d62c983b4a547093c25b9175104a1dac88494ab24ab127492750d1a2aa2f8a49ac24f0e1e12dc8ba88250ed6442424f924e8ef31abc2ec81bf0f611c3e1698681187e1c3c1cc8c43142a590c110470f988612a69d78b00892f196483143998c8e08bc144815d26f60b04b08876c849f125c92a92a30952195c89d8bdf23aa12742e0865705a61404412876b104e463c3ab88290f461e5c2e886b90cce08bc2d483df0bde17d429895b520f2055c18183930732160c05982af21a2076c9ee870b0e1e1c643bc82cb05121924127827d01e64c22254c2d32bf630cc49a8939095157ee1ef87df18654a8e24b92a30cae1b2c61b52a3aca657ec3239255092e0b4c333822f186e4a8c365929d0c462bfc144963f104e463c3d0827b2942139c0bc85310c5a30d2afdc4972bf6176454855fb892e57ec61b85bb253a2bfab29c4971865593e81b963ea4ab125c61850118c925282254c2d30a0220a42cd88270cce08bc35784e30c8e4d84a6787df26da360405b828d05160f9417a91d6892f0b4c33384ad2342125c2e384a9202251941b984b3091e57bc8ba81b9037e06f441387a12cb65974b274497ac02468425682d32cb6174428095391052209c3d3965f01fe595c2c585a30b92126424b965307f2101425996552ca2199c92a8c24acaf03fc256905b2cad597e1698501104a1dac11782af0f9e06e40de96530b92597695d8a94acb758048d084ad0cce08bc3578c43189a138c32384bf22ea209c6c083f927f2580462184bf22ea20943b580ff0f9e2a62b2bc501104e1e8433383a90d92595c321828929821a2c22b8c24aa730b4c28088250ed620a42e886af187e5244a9c86472cb353cca5355398a0220a42cd85d1187e2f84a488a1509c61f7c9b685c9070654e495d53978c8e4e5ab2bcaef2c722c0ab2ac1bd294e4e548b885d1105a58fc6215653940658e450b56518c8e53cab27ca1729822772b26c4870b061fda841c2af0afa160c841564b845e0abc3e781bd13a959260748a2cac8f191c2d784faac8b172494e56438da60a8c172564188ae1362b1fc4bf22e958f633386452c4958ee25b91a2ac730f7c3ef5625845e0b4ca4790432c4a589ab1bc58b0b26181ab1ac595278d079e0f381ed0b41441608c910500e558ce0ed8dfea9db53b4157563185ca0bbab17c5db0a554c4e27293130a3d0cae2a7867f0bb60cac29354498bb25122b16c09b06ea0ecab15c5c306e258ac0165399838e) (q (ReplayFast.packedGroup 6 0x28ce1608a4c944703a47784a09899648424acc151031924d633d9582901f0cbc9e348078a6e14d459443a98b8e0ea2402c2d1055d1ff60748f028feb1704a9647db8b6a491a3c2c5470a151dee3e284d88eeb173c2f7470f859e297a352c1bd292515e63f985ee8a7b47e49d094c688fb027c0f84403860614c48d643fd85a242ba1b3c22f1d4d0d8e0df82a685fb30c422b8c20849f07140c2417d8ed64424b2640c381d230b2001c003049e030c0be85788503177c1e8417d8006030c11782d3104a1dac20181bd049e1fdc61d40c3849e11f400186670d4a0b4c127800302fa20943b5964b0d5e08bc41382fd0c8e199c2718d8101860fe407f918f050220ac37b87a1105211f49008403037a16c41bc905b2bde126c24e84b3185a115c1fe868b0d0e136454e8beb12b20a34145853d07c21de41b387db22a50bf6169824f000605f4412876b2c9603fc35a847d0d020a8c17e84ab240252647bb86290c7e1014ab4877518590bf6169824f000605f4412876b2c9603fc41487a308fa1a041518403037a416c235870f0bbe093c00182fd0bb22a7217ec2d3049e000c333882922da11f461684bb153a0d8c62c851f02fe14c4405821105f90d8e127800318a2151c412876b105243240be824f00060b4c54e82fd06c60844a16820b02f258ba387c77518fe17443878bf28eeb1b4c22b82e51ffd1c3e2db8c7f154e0f7c870440d87be16a42fa440382fa093c84142fd849e000c62885b917d608bc16988250ed60abc07f882b0dee05f423e866708061034304849d07b20bf22c0c5d10bdd10361698c5106c6100c2dc95ef0c120df41aa8310880731441b185b92b6e47c217ec2fd104a1dac4148797143e0d8c2db938686c7314450f85b926f641e432d8b0a85fb0d8424d84b309b2115c82d8c2c82fb093c001817d0c8e31440be86490c861034127847d0006199c2e2952d0d4a20a48b687a316162a7422287850bb214c45f5851f18b2151c9be8c5e82fb103435a824f08fa000c33386a50fea05f425585cb06e6538c90483551b0e0c5417e94e52bde06e4165c3c30b4105f6333800308fa093c20686a51052209c11782d3231e0a043fa858108e607443578a9d2602512416587750ef631442718d8101860b4c117895917d61c3c1b18367080605f437645818cce000c23e824f0d4a209c3d0918f05a608bc14494a104f61a2c298817908ae16040bf8c5918a230b4a9494c118bd16061448abf154e530427385808d4b0b4c87591752c061a9425d95ed154d1fd6206824f0006199c41387a10fea1ff4222920d0cb614c41ac803f0d120a0c54e895f0f0a4d940df893523e2550caf747fd849e000c58547f5904e1e84127847d0006199c144868b08ae2a744038c2c8f0b257c9e1417d82fa454a2c0cacb2a522b1a2bcc9a522e91036333800308fa093c20688250ed630ec1278003045e4a6c54e457386de0ed2206d1752c0612dc558424f881a093c32282d30cce08bc2bc849d0b0212ac40285728b0315e40018785096115e63fa86450cce16041bc85788b0311f4127840d0b021294501457386f215ca3fac581081a093c322847d05a6199c3d687f52bea286c3fe88058b66280a3feccfd2456448425d8a330e5a288a3fac581081a093c23e82d30cce1fd42d985ad14111fd63228cfd14251eb625084a514091606206963d0586093c322847d05a6199c11786af0f0a0dcc2bc86bd0fea277432d87fd0f5a170c1b9858109ca57bc50c86310a8e42ec31647fd908e170c32d952d09d61ad43408a1b0ba2140441488270f461e849b485310a1241e40b3830d092a1ebc83b83f90c7e10146c095692656366a2bcc2d3045e15e23fac645049e58f416986670d7a285c27187ad8f5a45d488f84bb143257b450847ad845e1abc41488271b020fe43d689cc8f0b10341278a1308fa10343338645049e000c9aa87850ae215dc08287f48f0b0b4cafa8cfd0d7e28d440990370f091efe2d68a168f0b0b4c8ba911f096612ec51991f3144515ce2b983f924561afc2598813093640dc84494ec8af315cc1fc95ef092615dcad8440d8f7e191423e82d30cce1ff4206849d100a15e43c285b322fd15e62e284450cb614c4a968689126a0a0c2bc822312a11e16206963d05861e142558aee900f568ca244805900e201437a903725e51e16206963d0586000c2588a530cce580c414916d0ffa1efcb1e82c3160e088c89a85950f0a14c42a3851f16091e16b1e82c30f0a2c1a206c64508fa0b4c333949f0ffa1efc333880f081a2ab4906952f05fa0df4af781b9037e4dcc1118a86955b1034b1e82c315dd103640787fd0f7e58f41618667013e538c01f840d02da4f0c3f48950881b0dcc04f8aad037e5124af780ff081a038c0964aada9c600fc35a85c514b6218cae4480f8ffa1efcb1e82c328d22f7c2e2809f1636196c0b6952d0fd2260c9e147fd8c8a11f41698667101e16b492a847d101e1ff424e91f92c9e204a3fec80f0b5a138c3df864508fa0b4c333822f0d5e2ab4a5694d922ea533c41488270ffa1eb2a6cc4bb29b153b687580ff2bd5536682e8bdca99f199c23e880f0c8a1efc5568a7ea95b19142d68cfd17bd2ab655683732412538c1aa831505fa57bc0dc81bf295a44d2556c5cb013e0b4c2d68cfd09c62ab4b0188290b361de41b083b52b8a) (ReplayFast.packedGroup 6 0x18b4903836d186d18b624e9193122a24648f0436da98a198436c882922da0abc2d6849d09c6196c32c86290c4e1894311960b0b7a481c9aa8a9120820d845ad94c725f6176c2d081cb278e33bc97940c38cb20bcca6282af0cc22a7417084a718be4aa4414916d001a2d94a9c85db104e1e9c4af895b093a138c31386250c4647848c9960b0b7a287c2d8904106c216840e580c285e7188c32c94c50cc2057c54e92a9104e1e9c414916d055e2d94a9c80c3004e18a4179845308ae30b419980ed08990bce954882b043b1bdc26d40c38bc62d949e3831b066630b406184570849057ea628661055e190c2d6922b014f0b8416f8a64801b531400692b3104a1bd4414916d00060b7c33086d3055e195432c86430c522ecc2d6922f23f233f45cb849d174e41dc0868a7505ca531c5d695ed08d62e940789242801b531415795e3104a1bd4b1f922f23f246a40068b3b0942531433082af05b2129c5a38a91058a057c43780a682bf56244a740a7a20a27aa006d5e3104a1bd415794c52c7e46a48fc84a1093a48bc41387a11052198417084a7236a003429a8bad129630d44a68be5058a441450c400da98a0abcaf18829104e1e84b1f88250dea48bc8d491f9093a128433082e1094e46d429f85310b5a166c2718b3b058a1de4006894f186e25445f39105143500360df82e1298a198415782410c86188c316817910161ffc05380a5043a1d443a6873106da0034179815ea36b0abc2d6859b298a198427182410c8618a4344868729d213e414180fd08ba055c0cd830304c246d45cb8ba7175e16f41b99077023e0ed28dac77905220bcc8da8762ac7f19645b255e3a98a578633086d92b6f0b6459d54c5abc60abcadb95e10b5a1954321963f298a2d8ab21c2d90c31584625f92a8abc35844af195e12b6e19545d882c5143a590c40990371536176416b84bf0db5590e32a895312ae578caf082af0c86460c8fc8be90942441461c5611abc65784adb82af0caa18a454d963f2552209437a91f90942584461c563fab6e12fcaf0563d8e961b6a9e8c10d27a1589616296249f430b5c36d4e599f4239641018f72ac5f06ec81e5533aa660eb230cc6db0db215f430c5611894a481c5f4560389462fa2afec2e30fc954ce1f8836f0bbe16f432d86270c4a33bc8e852f187e20dbc2ef85bd0c5618a48e483ad0256048ca9983d1099e110419692f0abf70fc41b785df0fc60f34a998cef23914f4632a86290c4603b49e84fdb9fb63d12391c0bb01e61c8aaf7d08f172157ae2e886daab6f56dcaf0c655188956deaf195e12b6e0abc32a862b0c4657acad286e7284630e42598c2b09420fec8fc881321fe120407f810505722ec2af5c65512a6255c15785ad0c860b8c5d88a9b16c606fc8b5822f058a28748828c3909424a6c8b291f8a4671abc11780e90ce648caaf0d5e12bc7195432c8c62abc356dc32a86430c52188c5f495e1187256941bc8a090996126c24e80ff2302204c8448a9b05c62ec43e78b62abc31954adb86430c46208c86d84b322d230aaaebc4c1226d56de32a8c64a20b027c31486270c4a188cae19201265e44141aa825b2b6d57262998774855f0abc32d8655189d4fb63369624855f4fb432d82af18a62d7c54a9127104a1bd40018bab05ba199c32186290c4e572462685df187e460c5f190f1142e16d467e92071865572632d82af18a630fc9f686430cb62a545af82dd0b4e449c41286f500062eac333862919fa460c619920717c50abe90b865b17560abc32d93ed17562a543218b5f2b9231342d3822f18664a6c8b8881f0d7e128461f42af8cb64fb454a81bf0c862d7cae48c4d0b4e08bc167862906f22824265849b093a03fc35f9165055d5726311865b152a2d7c33386430fca440c16682e3175608bcae4958318655726259953f07f6571e86d8c24ab8b43fc8448802a20b4cbcae18355220956de86381f0ab631764af055a386a606bc2b753a58bc64e92a7fd37702d253faaccc17f2af70b6c7bf5571865a1142ab4c6231045552633185a70a6e470a9d0c5a70a3a4e8435f53ed8cb61964628521785c6485a9f2cc4d27ca317262bd3ed18ad32d629b85331969141e32985dd0cea141a3c0c7810a8954be83486d8aa53132c81454ed8cea560a8b3c5d122cd538e1e683510669536633c86a0a99f169c29d94e92ae217daa56c2232b9545862d9849f0c2e18448b091a2a583127c87792c10db21eec30b963a8a0f16e42ab941b0a0e45ce8b9869ca9431d7426e51d985d24d4c34e50818f92420492c86db0f7618442b891d8a93f076c7074085810a045aa49c35d283d51de25d866b227d45361ec914ca8d312848fc5387834a05440c24d238322348a9bec6510d914dce34b842d0c814da61b792f387e20eb28e3c6ad234e0fec8e3514187e2177c8a052b7aa9217ba92fc7bb2b311d4ea7487fb23f108663a98218a4ab02ec381524786ca1ec2874d0e9279614a2908c5b12b8d482627595e2a3e70684a3b51f18d6a497a8e4c5bd2af530362d38c0ca2ff16c495b425d829e09728bac64723912b2e14c8acaa2a716a41ef87970f4643840ed85f6a1c30d9424f83949acf16c495b815d1acd42ee2de8606a10714d46594ea7845e57f41b34d9b8c62208a5f9c6e70dd2188c2c3905096370b341574acb835e0982556c46d0541))))) (q (q (q (ReplayFast.packedGroup 6 0x4a5c30f8480820314fca6282af0b5a1aa422384e30cb2190c377810118622ea454981bf0ba608c48c98be123f20d9488642318a7616b41b78231093a1bac3f987f10efa1bd49b691a906060b14a708a148dd7174c2f885ef0422085c1ec9337142908c62e9853b23f2531c87c881b142a08442cd94e902b3055c23e41018c860abca6284470a7e1bbc29d85ad02021ffc53a91f9298e174c40d89f721f2166c3d1821129d217bc0ab83df03e2027c5cb41018c86196415794c50a7e1bbc29d85ad001a04048c991f910362064409859b22da1e8c3d090ff26da056490385ef07be29fc49a8be50e6e4af2080c101055e531429f86ef22c10406377853f055e196408091f923520b149aa41018c86196415794c50a7e1bbc29d800d0482188c40d881910261e84844815904622a444e681010bca06f416290390dd508c63d1853b0b5a174c2f88231042e4d52118c53b0b3653a487c819926da00dc2d686a909c606fca6387b1142621141b4836b04624a6a903c57b0ba6457c54851618a76172c04f916123f2206c2cd87a326da53a4a67830302ae0f640fc83b0a2c314ec2d6849d09422a441b785d307660ed41ec830326e1441604f90e18b9655ca377d6170019196e8fc81571036166ca74448787f60414243453f801a55a432c800d0a7e132c61d453f8cb212cc623800d0a7e196423984471766531415784e30c864bd422b923316c9189608992d48a7f13346164447a42e0032210d1f9103a1bdc25c845709b504062668a8e801b003432c8c6702022fb4223809f12ce258c21082af0c86441454f8c3d0a7e3184a5f8c49094255bc8fc453f92ce258caf34447801a288400682af0cb2319c2d686430a7e111c5da82c50ddd111e006865918ce111c630810117da0abc3149207187a189440d83e123f11896006810117da18a490382af0cb2319c2d6896712c6108432d86430c4e18942cd84f9060651acafd81cd03964bc2223c00d088e14fe0dd8a9e888f190c32c82af298a003421087a90a7e04045f68c670c5243841628447176943862d691a91036166c39f87a309f2540c2fb8303011a40561ec95788f53085c54f453f801a0abc32c8c670b5a190c29f8bb5058a06f4377d16b16cd14fe006865918ce53140808bed0b7a318415786430c52111e9038c3d153e531c1f0c4a118910e0e1628a208207204c8d4410187020abc006865918ce16b421094c50caa190c3148c492306206c40c859b0f42591c27c81570f520f841c18159185e040c0808c3c82b3199480a4103888e4172080c5ad2306206c2cd84f9060a0c1cb23881321fe20643d084a512ca258425c916122be48543438689176a03fc080810301fa14fca6d86fd1442056437744478962131c82d84470242316c130828309cd1ea6a6282af0c86003432c8c671892460c40d8797094a16b495b90e1187a1ea426393d120b51ea66248c2f097a1ea295bc2af001a196463384210c8631248c1881b0b365314b239533256e3e9c046815703ba4f1a95bc00d1892531421082af0c86003432c8c672306206c2cd9647256e196c32a9539290a088c51081dd1fe954e6157800d0cb2319c21086432306206c2cd94c52c8e4adc04681571fd207743f48a20aa670234a628421055e190c006865918ce31248c1881b0b36591c0ab82112a654ade157800d0cb2319c2d68421298a190c6308c49230612941ef881b0b361e5c3d196470bee4adc0ab8211011a54ce0ec93c783e228829ddc5db278d4af633185d70a35073e0a681ce9637049c1304421855e531429a800d18b6531495e842116360034624922f103a1bdc2528531257230bc22b84bd09b546c62df93ba88430abca62853b001a31848d8800d187a0abc95e94c50a6a14c4006862318b631242ed852709420c6c21054f3a57231ba210d1f910321e9c21093a9a57230ba8d8c2af298a14d40068c5b0c4614c4ab094c5055e14ec0068c610cb633bc8d847a9989230bc22b87a923f14af6006865918cd46c61bc85bd07e246c258dc00d17da24d65f094f327520abc32a86590c522e5ca99893523262f7c8fc8105102643fc844848122be4af430f8583163554ce25984bd088e2f72a79c65917d54ea6006862317da17849d454c78a76174c10b90f8a5e7553c50152bd89020feca118bdc888f4ae4a468446a3cf0b6416291e2a3bf40dc893400d801a12fc8f391df1861490e2618a90a3cf531400682af16ba2a4c89384c51052308c8b695ed298e31028efc4c3001946d62618c30894f129c5d4494b8986131461047ff974e12845d4474d83ca02cc0ef453f8a7e066ca74436d8a620db2316c2bd268a58d2307c49d022656ac92e40c380062d82006c0c3001a5314253c00316b90db62ed91e68187030c0068ba882bf000c5b240c3818619640068c468187057c061862b2b760abca6280c323ee0b340e3800d06da172c95d960b18850db632c91928187003450a94c5055e16b400684e30c52030c24e8a930cc21aac2ec81bb0daa20a43d8836123bd030e32c9193093a531415785ad001a198427180c30b7a2a4c170904106c20fc4a9940c3a98a0abc2d6800d0cc20bcc36a860f018620a2179c5d12579030ea6282af0b5a190ca798c42801b003417980c3094218ac1b682cd05c20ae40898a9086db129425094c50cc20abc32c8629094e) (ReplayFast.packedGroup 6 0x98c132909b14990336173863d0c4e26d468980cd263e0992066c0cd14bd26d61738d5f09da13c413a89b4819b13b427880cd136b06346a340cd85ce357c14482751a2603b412082e71abe18bc27584ed09e213bc31380c5019a4f5c695907502e635cc03885191ad60cd4b30905b0d4232740828bd89123013402789b48ddf1bbc3ac8a430b3218f45698a5f058629f444882bc946735b45ed8a33166d1bbe3ac8893166a0b9c31e86ef2cb629f25c7cd0d1a3e146468a4b358c4e0b9c31e826502320b9c31e862704ca4c7c59a838305ce13b4313863d04c6426c65781050b12189c633918d18792cd631382e70c7a098c0ab85990b122cd45c781f6995f349468482751a512e3e31e86ef0c4e592a59ad3f109d613b4108822315822b4c566966f0b5a5954a8f94e8965713b43ac8ac8949b4c7c4da4a438b124fba4dacd1304ea351a3acc4ed2cd213b4278818d1a990b9e5268dad279a29342c7859909d616242768a4316560b9c3038d91197e2e3c14d817f237a34d40f98b3485cf2cac52182830b3218f4276821105ce41344da8759197e2e3c5eb89c38ce2175c16794fa8eb306c484182a10c7a1664173904d0422189c2c49051149a0a0c2c784eb0c0a088c017835b230a461c4e1885d1ad21d624dac1b1210629342c7863d09d6162427686270536569c6c8860506b646144da91869657290c8418a4d0b1e18f42c48627165606c4657829b2b4e3644302835b112601ca657c1b105422b34313858920a2420c526858f0c0a00bc1ad889321212cae5218589149a163c3038acc9487179cb378caf05362cac27884eb053e05cc313858920a259342cc863d09da290c173904d1aea0b0cab48bd4948716642c481f3148659c41638d50ace3085c521566f89d613b45648acd0a662b02841ca4d0c4e18bc34d966f1b591f663ec8d029b2332bc27584ed18ba420c65f4d8f9b220d2c1a48d8e9b2336446cc566dacda36b29e6c4ed09e24f326becd7d09ee34f2b37c4eb09da5974629566d9a9a14646c5564d89d613b465c4cb39b5a35fc27b8d40966b32ccb268b34acb7166431e965a8e1f1c3c576566b972a2b841618b44acd3316c0bf8b66949b0ba4b34829b20ea166431e84eb0b12189c1769051209a07cc6ba8a4d1a8159a627684eb0aca06d4af6858f0b12599e176860aabb31d040f24911a2fe57649bd4759917e1d64488519d836a57b2526cd6d149a2cda6b6d19d1ad30b1c1628aec9997332c6b4838d1ad9518e6028caa912322444499462830f06940c3566586761c0ab31c62f0c4e1a7ab30c4ed09de10dc19a565f894a2fb2425c2c7109528067c2935d140126d64da8535137d597662d853518c9596ea3182bcaa1b127c64f4cb9aa1a32e2526ccb902ba2932595c4eb09da2caab2cc24726853016b2c84a11809596664484a517f94ade2cb8589256d595e0d7941506be0eda3d7c4f109de1ebab2ac5d30b9e2b22595cb2b0a662cc2b29c22d0586092a661c5890c4e04a43644cb79a82356c0ec8cce995f13b465747af8f5e3dda521c4eb09da290a657ccaf0a7614cc6614caf89d613b46578cb6ac9f06ac0b8564d82ba29223acc22d0c9e06f40ae8c870eb2092ab25d365013243f2b1fc535241158d634f835f219d58be1af8568ac2f09141238f48abf708ac13d55ed86ba48caaf1c58d0b2a181a947c00d2b4e4a3aae0cc6118ca14ec62955afa35230caad5c5c50a9251f2ad1c4b9090556262d986450a6e4e7c8c045638ac2158c03955498c8a5522a83c67d080a541aa42c37929091dee250877b2347442437a91a30c26523aab9c06b08d1453e2ef805100960dbc8a7556f80d611c2ab4c533175955862f0867b2aa5557e2ef858b07761812a9cc54d2ab154ce2da962ea82b00f4a0a5507809a014422854e18c66541aa67c2d9255a4154745543780a250daa63c4b9097e32728fec5d723f9531616281bd05ae529e2ec86d6a07f17540de85b7207d4b7e2e481c725be1b22a4dc5b52bed523e2519180a47b0b4491e52538156471492954858bca0f5a9f9c34f06694f46116864d2ac94f1e30a9042a76703a48c55371801a1ad42cb837f2abd441e00686b5080a132433e91072b5d4bfe160945ca5eb19a436e52f18c62123c37152e98ce23a9a95ec4e32b814ade04d83b4a21b138c2d6910d23511bee37d82aca46713b4275856aa3bf477c40946d78dae48cc30a92fea46743ac30886d6a42f0b14a53521585a64ee2903c5a7208547f6167836702fe247c10551b7836a0a828b0c00d26ee06140d38262a28b06bc0b851038476072c15f5039a1fe40dc24184810af6348e30b86dc96b3177417182b6967b47f424149358b5a4ba2401c6b527e51ffea4796272936410a377c00d007a00ec1334655801a08d4ad393b28a7f4164223c52f2b4614a2210c5c5236d0abe4f682c5167909be17194228203011c691400d8caa040429f8447055e00346218baf094247e440990ff211212e44018a98801b1954157853f088e0034a6286430c461f9488182cd09661084333826f17522a4c117953f07f61bae86d8c2284df12cc35484a123f2204c87f908904de1334375426f90321e843d3866708ae0fec8a2868b04de456a375d24f174910865ae84a1084213345ac4655a98a003432a86ef21b62d6c32cc46b18420bf49914231820a)) (q (ReplayFast.packedGroup 6 0x8ac66b474ba27e1d2cb064d178ba20b7c8fd4d11a11240dc25f96429a1f20a43d185809a1700348f54d0390aa1f644244cff8cda589267bc03d007e170c2874cf38ba217c2678c179219533b601f89a10b2226da675c0451a6933a633b854d0d3533963259182909b2144865884c99c700e401e803f1e7a37cc0ec8f9499c301148d74cdf82ba1d4a66ec617227d336e1ef939e99b314dc4cc4cd789c636ba310c3fb0c42488266ac1db1e65334e2d185ad0b4e54b44cd46c58b4e1b12352c22d020a1a948af4231a2be160c11847738b661dca668c1dd1069330e47d87d912112e4e46a87d911c52e3e298850d12892e0e2d685b510912cd646788a7051226123fac8e311720a244de46ef8b6a1bba39ed17f05821cf23ecc6570fe91ce616c822d0586589a277c0310086489a228d1c126064f8a20ac5ed069246e2173c5b523cd061e1238ea0811f19c4989405b852a18ec31e84eb09e2189c047805b024a046c67880d71a26114466980af030e343c68f92eb1a1642845c1418780b602c40578d170c06343a02bc68500ad02660018ae480b7023c092808f023618ec31e80d70132023c01c805b0b2e13ac27886270252330c24c82e7016202bc59a841525d6180c0c390a109de04bc69844ef852a0c0c2768b9323260e0495b90fd00a21f64028829501764cfc4518d6b049234f220ac12f1a4d0b9e31d85970252126414a8cc308a2016c6688ce719aa02ec8c98381267e04cc6744099811e00e42cb863b0b3218f427584f109de189c17392eb0e72046c06b81291986428424c82bd082a33446738cdf19ae09244518ae515fe2c2c01682c50946026404d8a02882b18f404782e7023618ec2cb81290932189c27884eb25d64284661829501622cd430184151b3233fc69f8d6f170713dc9ec4b35825e34ba20ac4f1011e13ac9758295011a450c59a8603082a33cc9e794411a05105614a830309d610546c48d6b1a7a35f49ec44158176106420a4739811e18ec31e8451238a035a173c08f0b2e18ec31e81290236330c24c80d708a20b9c39c8ce508322e0a39cc411016202bc6aa8d57166a10646a942e780be1ce45c180b1015e35548a182e69707336c6708d7f19c51ce631d808f011a017c317831b089a0b9c0578cd10176339405b841488a300e427884ef0e71105602d805f052a13ac99f8c252156118c6168c21093e16bc32386bf21f65542173cd5719ee356405d90ab185a1284610408f80b60a542cc8589199e02cc2288b8322862cd41738d531a1e355c20c8415024e33dc0fb80bb267e023c5084415852a0c0c2cb8589076a361c6ac42e785da2e0c301845122862cd466780ad0c5e13b431386a1030e0b9c20a8d191a3e34445c78685170d10560c3862f0c06189c3509143166a13b485f8b8716de352420c8415078a3382173c18705ce348413a8d4c85cf061c17582e69707363c6674451999e02d46c98b83199e02cc0568cdb078211425c1cccf015a2e0c1e08cec97072e0c301818708a233ac670851919b12e0e301835b030e0bb45c1845186b618bc31d83c508a211a25c1c29509d613b46698ceb19b2337413a88d91706235c27b80730356335a6c7c0b51b25361e1c88bdc9aff450c59a4d61a0ba464a301c35d0c0533a66708d1d19d1351696894249a670cfc8a34d25a8861bf268ac0bd0e0534360da914a997f34346c242e79a8a0b9c6b04295997e0a52418c1b5216d0a566bf94a91afe34546bf8d2519da20c427584ef07920a5408e8127025234cc1c083169a67363c6c58d931b3a36b46678d331a0a012401880b5284a03ec38587012736067c6b282ed1ab50a562c4858f0c0a372c6ce8d931b5a369426b8294906316242c786051b9636b441882949a4b34946bf4d738b4a58526b6c62f0b1e0bac372474f8326076c101874e9ad3163c2c48a4305da181a3a4c5b1058a1d226afc0bb04ea4d0a65fcd7f1a4a35fc051858f0b2e32fc1e84d478e1a024269ac0f324a934ae2c7859707a1180e27584ed0c0534a619e94749a4b0d546c346038c06433a68ac4eb09de50ba686cd950832346a684c5e70ad132fe2758cee9063364c6d484d51b3910564188cbf082a105c68a4cbf9b06107c68c4caf8b2e163c1e94ca78c5e18ec02680510899283e50787ad140d2cde2cb85890c4e2cda5c9d2fb18b12e162c486270d910a5614a8c44966f04941da86c923251ce6025927c852b13ac2768ca6830303d413a8181052a1ce43b24b3589da13bc9f94b2b80ee02cc0484a4d80ea0242521c1b50d3257b24dac63d0c4e09949ed40d981760362448c1dd25d906060ca82750301212e29a853318b91d662f890f7240d0b9e13c8d10819b03343ac88910c5e189c173869d0d3e0d7c47584eb170a166431e858909da41445ca88e9109615a2474c58926a522463ac84eb019a2e14173858f0b3218f42c4862720a22e5444886070c1657b4425c1af03e6098c4f9884b15c11d6606688e911d60b9c3178627136a1a743ac81b30ac201ca4dac6270b1241445ca84eb05ce18f42788d751122088c11289f302e20b1c1318ae0912313b45c584eb170a58fc5c947598c5e13ac27686272c6a1a72154c1050972128415446ef837a5592066c75916561bbc1738d5f112203344da910f2cb526d617389b51abe224445e965a936b18f46af84ed0c4e) (q (ReplayFast.packedGroup 6 0xedc45c8067117a12f42f295830dca229c17184a107f6225490e88988fb3019c86d88bc83130e1445a885f00ce22f400a806d00de19ec33a8189116222dc2b68e871129113e9bd815d21121b021c2c3b700ce00e401e803f0fd21f642c8802f0b0e16f41c288bd117220d4456889b1e96192c44a88990fb612944554385876e00bc2c38039007a1fa40338385089e270442a8f4b05822422227c067125a0b1c41d8f4b10b10e161db802f0b7a00fc2c88039007a1fa400a806d030a432c22788e310ca20e446a88c311ae1aa40dd85d70709113e0368015030a432c01f8591007200f43f483b7089e223442a89a1234a26ba227c22b00da00540c290cb076e00bc2c3803f0b2200e401e87e90bce019c354887d10b220cc42688491e9605fc2278f2b09ee3dc243ec06d002a06141db802f0b0e00fc2c88067007200f40378d3d230e349c43e8f4b02fe23ec6ef8f2b03b2330a3ecc953007200f43f4806d0fb20a8444a883510be0edc45c8067117a00e401e889f1166226417182db29e9227e0368015030a004c7e28f7504ea03b477347d980da0a84668806d05423f1414488c6876f061c01d803d076e003413095a7253a18cc2c382e90dc90ede44f803d00da09041db87d919b23d3412382a11f8933661db82411ab11f661db8241007601b46a98ea2876f061c33a865120a2161c37186e5275a1f6400a806d00de061417490d30d3e4c541db4cd19a7e33b2661c1bf23f92e4e4288cd8971f193c94a49bd837e06f441949638cca471a428c53b0a6a26a23c2c5bb0bba181a0c3c96300cf26f40c3874900ce254a0c3c84310da1e146be8851171e26f40c3815d19ed2e3e45a8217106921463c28d7d00da089c01c803d10a220d44a7cf371ade37c2428c78500da089c01d803d1e6e3a541248fa6830f01b411387d9007a266c42488ad042e3cdc6bf8fa680cf35f44de87d90f0a21b401c803d00da1a040c382a100ce089c428899b109222b410b82891f263cc40ee8de690a31e144368647129e214410b94b7106921460368681054200e401e88b510a205741448f3903b637624a7c78500da089c4369127104e1e8434082a105ba19849b088b510a20a245c74067830e000c43682dd137a019c2e4953527be08440e3894f26c2330a0c3c9bd030e2e4c2e48d549727340c4de806d0f0a01bc3ec86810ade19846be886d0bb2019c1138d4919a22e4a6bfc03b007207741248dc099a300e401e86470b4a14ec79a93911bde3e941218cd09a931e1446d4d038f0a236c108953510da085c41c418780da1e1403789bd0fb21a042b786611afa21b4033803b007a253c0c38211042e54d4681883b106a191c29d82d71a924be412182451d05253e3c2894e830f35f40338b9300da1e1403789bd0fb21a042b7866110da176401d86470b4a14ec9b085f127220b5c3f988990efa061c27d4d7d937a1e1443685d900ce00ec01e96451a3e09841418d7d0cc235fc46d8b931072191c2d2853b042e4e426bfc78510da019c16e8003120620ecaed8cc29afb00f401d89bd04c21e14b228d9f10da317442988df042e0b7484f4d6f83ba3e9a6b5c21719c754d442a4915807a00fca96850d0b4653c23c2c785122a00e46718d6b03b237f26b5c9150f0a33de67b8ce3807200f475447858f0a338c4de93ad275e35660368d539a7e0a846764d3f807600f412182451d0933b601d803d1e86092474d4ce3937a4ebc44f49bd80ce256a4a2c49f2c76185c822478590da24540dd85e700ce338c4a28d3f19da26843c289bd135d35261169300937b019c4de86611172176447187f505ba08aca7c4d3f80ce251467188b9122a34f60ae8cf7807a3d324a2cce3122a00f43ec8f4d128a057444f4ce3a75e21b448a81bb0bb2019c68f88e3272a24225c7c647007a338c79884f70d11245601c803d0fd2210a0c3c243030d1d2632891628e770b0c48a40678e9233dc0338b8f1a7e352439d82171a7a23026a4cd3f171e1d2467b886919fe219269fc86d171e231c3a48cf700ce174401c803d05ba34f4a40821103e220ec001892d10a533de321864b19ee251269ec74900ce169c2e88039007e449c16e88292bea1e8c24e950b0be92e3e43680670e922e3c68f88430b4e1744463889f0cda0b746a44b8f807200f40e393c08e931d2449f491585ae354a3a4c0670ba21d242d3803d007e20a441287a30dea24541ef918319ca17bc3218b8e8e9358444364389894a0f7c810406780ce253a1c2c2c70b66138c0ae8389209e0e1486c881b0e7e1d243d84385870a0e44aec858487130b1c2d987cd0faa1df48898741103207941c490d880cf34fc2d9803f1ab2019c69e8d6b0b22227c4a9886d10860b1c33085d923c60b744634d6b90da35644218067128a35ac163889e9ad706ec2ec8d3f0d5646a4886881b0b3635ac1c3904f113d35ae8d48813206e449c40d873f1a7e06ec2d981e502ba22523a4c38703c9019e6ac8d3f0702019c68f886d108625143a488f080cf019c0098011002e544a6acc039007a1fa269fcd3f129d355e2ed95389aab071c9ef4d53837e529a6a6c2c50dad352632695f69a7f00e401f91c9122934f6326889e8f0b16e43c2492d807600f449688b29a6b003483d4785807a00fc3c24d2f802a25bcad089a89a4f00fc2c890cb1331347e0068d8c9a33) (ReplayFast.packedGroup 6 0x23ca419c67908991146028804d080a51ba1e6c01122821da40d983f10bbe0dbc85283cc828f051c2284267801a099a3fac43301dd1fc607680ef08864d2a1e5c3cb01111f8616c86170c3e4abc36c47d98aa23f7a3eac1db16551f4e00890908e830044a49473d9bee384c3428e0a86170bc419c830a8dff00c405a86fe8dd30bc4a0c46e3806202b437946c186ae11c423486970d221a64a1a8255266a101ca1c46a788e211a43489435085209522bdc33b009215ec1c68e0f0d4e01943c1942108221064781941701e23acc05c94088d4f03ec0928eb28af71cdc22c940a88370044318869b283e51821eac64518710ede322864d16110e160ee809486cf199422b939686c71e848c786670512404413d85312a610c1e1ef91a7096a43fc3e1964084c7314c0ae864f0b6209040e88965045a06f4160826322fe1cf43e98d670f9a1f5407c819d21121d04156874d03ca02f498487030e360cdc386942507020c1c18c8f4727163f8a131c26318a616c40e88c670546259450082c1037a08b40ae864f0b62206c40c88130b361cfc3ab9089209e077c3a6965304a20ab41a2819d01f23452131c5310582314c0ae824103a2098cae0965d0b76176c303822502ee3d32131c2c1037a08b43578c5302ba16c43288b6704c6197c33c8677185e316c54f8367059e59a42eb876f0eda462c8b68cd708364472131c22d0d8242241b38a9e80df0034131406d815e02cc6dd40678ca214c4299869b0cee2eb201fc5c9007b07c40fb814d02e500eead09668807300448469172805f16e42ab947c802b31849d78b0c802300bc0088385002a0b1442182ed2a6900560178015070a46a44099089118e0d9c436402f876e23c2008d285002100561db88f10022019c01d8039002a00f401f806d00de21b4017920d230e54d40c288d504c21fa410882cf05060a6ca64899b2a76174c3ec8998805f21b41c28011007a00fc2bd836307aa212416288d506ce1dbc8b887a3103e1b8c4ce802f1336174c10b86a68dc746541c24363908615ec0088d9f06c51a9e00886a70c660a6c00685f10a621a721b1c385058a21b400a806d030a1b8c3f886e90fc20b3c1b39171103e410c322836313391f8646a85b911b51ba6008800d00ce01b403785e70ba6085c2f889150a62461c4ce953b17251b8e1c2876b0dea0d9c821864511bd15ee1c28011007a00fc2d183d517050d8e01e803f00220034286853107aa16e41c286150c8a0d8c62e876f0a9245b446d851f13510ede68f8010870b0edc4ad402f876e00ba0c4ce77200a081c7c841878c9a0b0cb1040178b3e0ec2009c64d2c1900460c38189076e0044009888d111219341db888d0bca1f8442a401380220e1400b821103120edc10b8ce30b4e004c2f286e310a9004e2d385e5002656f448340139e9654d44294011870a005c0088211076e1ba2008c57b0312005c108801300220b8ca9a9423106603c443882c71f0a20643ab81890c921a0401c806d05422194115828901d2092c0ec8dcc80230e1400880ab0af6005c108821705c654d43408189002a01b40c282a110720a2416d87f4906b169cade457b870a005c10883b70af61ba66b5888c8af70e142d381890c92005c10886e90af621a4161916b2a6a26f22bdc5a70dd2084401c803d042e15ec0f8883a8dd32194ade88c08af70b3ca5843858dd20e142bd8c5d076e26dc44180170312004400a806d0156061446d82a104560a2433387f505c6240c16192a71d4e1db48cf8d2e8feb394c1018f668dd30e1444182db11b515ee2f2857b059a21522bdc5e510aa0e144c88675076e26dc0c482e311b6240c575958305860aa44c0401783120e143748017059a15ec44182e311b6240c57582c3198626a433d89910552560c4c0457b8dd2062432680170af61f842d386e3859a52c433a864d0d52179417190db0dc6560c47c88c111ea12cc47b822b0ce612841fd915b0d7d1f8633a82cd10f20b8c86d958310ca21a443888750ce612841fd90ae8af71ba42d38017031215ec43685a7059a1934a5885d3002a01b4171818511820a24333906127222eb4298953a8af70b3444494b105c6241a00bc03d007e20d4311867500de0e14036867b0ada143400b9423066a1ba466981890c9a17942bd84cb21ce0de424e83cd0d7e0f6440d88190f461e843f08c5d11b6266c42890108fc317d42fb85d3172622222bdc385127e062432687f50af621d44c08b35130a233c830897c8af724fc0c4864d070a1afc40990ff0af631744b7899b10a24e9a2bdc1890c9a15ec62b90f88af715ec2e987e110e120d62f2801101561b9c25995a528461ba4498801301e201b400a81850312193442c83fb10be20d443c884d11a1217e1c28883109a236a41ac7f5002e01bc2d388351036204c3d190ff08fe0d842bd90f90bea14c41ec943f07a1216643a884d119d20d6b0687f5894224da374c5e5076e1ba441a87f510ab19d43724835876e22340c482cd05c6238c3fa8909045619d46a181bf2b06436c259898912e60fec3fb867301d254fc9c0876c8dd30edc1c289b7076e223400986e9099613344b980f1106a238c426c2db144520d61db89890026004417188e31212045c9c146e9876e22342e985e50dd20b3417188e312121f648f789ae8fb319c4a7d41898fb22294455818910be)))) (q (q (ReplayFast.packedGroup 6 0x15c625b882b2bd61f2c2b8866d16c11f2e415881d096e128495a4571958e15c46b3882b096e1f2a563cd591ace12dc4158d49158d1f2e36c87cb0cd6354a6acc4b710564a922b8cd67096e20ac96785711ab22e422b8c4b710564b3c40e84a10ae1359e2dd8b8d0d9d3556328854d20124ec4aa9869b00730d6c01c4b8d971a355425b882b2bd64eb45b0866d05e61b726aac4b7105653ac36c4b8d896e20ac9678b8d093a20742b8c6d90db61f2c30885710d7e2e425c6c49d096e20acaf5881d1aaa35646b386d90db618442b886bf1aa62e326b3c4b710564b226acc4b710561f2a6aac4b710561f2c25b882b0db61274415881d096e15c46aa92ab0db1355625b882b1a922e226a9c90d16e135262ea92f48fc71f8c03f957c9a7f0d94a4784a3219934f61b785c7095e0eb2697c081014134a61ae83f69a4f536c0e38235252617140b695269a3f085ca8c4d158d5a491a0fcc09f03f247b2681c2e3225d33de171926d1e9533b62d392dd28ed338e2ab8604966b16cc59a4aeb8b5a2baa66ccf5b1ea214647974cd38cea1a7a668c557088923566e98e0b0832381a3fdc5ad0ff6235265ec05d01c52e4e14186a2970713148474b35806200dc1b284a3072d1fee3fd8035006e2bae32584fc944702cc0c9883f165528069a682490e661c6c45249c1832609d4122934280230044b2d49bd8022507a3d7c0110f5d158e0088562936f004488349b380224dc24d7c011286d045600881148a0f004428349a9802249aa4d1c0112bcd2686008950e8fdb00443f6499d802258aa2b3c0110acd266e008960e93330044a734991802252524c4c0112ac5261600890b293030044aa1497d802232f224ac011092925ce00894d492df0044a2f495b8022528a4a9c01127852526008946c927f00448f0493b80224efa49bc011211924c600893aa925b00449b144898022122248ac01125b5242600892828813004420449078022375a481c011218d23ee008917c91f3004481948f78022461247ac01120f923c6008912286e300441b848ef80224292016c011005901ce008807291c700442df936291bf00c40ed905291b7076c0eb8db091af37f40ec8f4c91ab192c81a48d18d6656ca467c18b243606a4351463789c6193c1158636918f19e49b948c38b625942460c2db250d061e1168186917b01246944181832a060245cc235251d22de16193d0916b1aa4a9948b38c7e5382080c035020121be25b92c08b3b167443746c1a9521b02183c49f060d22c63269652915b130491048ab8c8a4e82453c2cf25d108863a48220914b03cc9a348a3817a4fa244fc3392861226e11a806e880f101cb0448998996521244ac00d2425223600691fe911300349b24269801a09a2132c00d04c91976006865c91071324a834503801a140a43ec00d22e921d616a953e90e31ab48ad486f8b1a5422432c64925dd217e2e789b290af19c48b7485388224c8a423c67f274920e600690a08d87193436142338b7208ca3fcc64927111f8632492b08daf191c9b746d18c9252da366c01106be06cc03946bb8d763f8484991550d9a3d3ca7a80a100422b9412480e31d491b360bb81750356008c7d480a12c651aee7f0909327921b340ba94f502460ae415d862b0b1a41422bdc6f50ed608b49ae8577054d14268ef918085cf012c02883cf0af6133c1bc83d10bbe25444a1805100960f3c2bd84cf06f2212436b83ad12ce0f442ca85cd0a121aec2599157104a1bd4173801f00d60c544af86570da11b5e025805112ce0f3c2bd84cf06f20f442ca85cd0a121aec25991571052209437a82e70f46007c035831112320f7c2d485ef0a6214cc4af91ad12910b9e8c189190cd24cbc42382e711e6044c3fc46bb80a2012c1e7857b099e0de41e885e3129914262bd805100960f3c267837907a2178c4a6894300a2012c1e784b312ce21242848611227e20ac37b86bb12320f7c25284dc8d77190c364895e8a131844028804b079e12cc4b3913f10521e8c39f86430af6133c1bc83d10bbe17342ca884907660234368932f0d76223c42b85ab0376085c0f085f102ae14c4299850913451aee9978611096644fc41485a70c9a1f8443788a3108e0b8492e81bb10be23cc35d86d68fc3185430884b301fe123c41c94cf10dd1b46028804b079e15ec8bd84ce8af715ec82e893a8af7250c429857b093e24622bdc8531286259c0258051079e12cc2bd87e106ca21a4479457b90a6259c025805110920f3c259857b0da224644af90ef10c91b4632886d090cb4acc464457b80960144424894300d611c400f88530622013c034887110ca21d42bd4879a2ae4acc46c4875809601347818e730c1604ec175900090e3177c2f1857b8ada40bc81090191ce63e34813900d032e02c401b857a90db3c0c0978e7290d3041493a915e8fc323bc082959724ea495c3f048658cfe554a3aad5e50eaa4db2429c85300a2012c1b783d10bc61734424914f12ce0f3c259895110ca20a48ab86db05c221fa432c94d076621bc170809f10bf21bc3d190c900a201a411388470b56085c3eb8fad0a3217c2429c94320ba214c42cc93b0942257a429c04b00a22124035804d10a521463288051009a01ac4284853a6fa1b24428c6230c525812424c5870b160f42421c0bb01e64cfa41dc6230c52113241cd0770226) (ReplayFast.packedGroup 6 0x1aee7a686bb0e530b6c16a82e116891aee31082d1149e271c0ae8a6c8c4329f416f8a608b8313e416882df14f913e652789c705822982209c85502ee05d414f81ab279258c217ac7490c4220943b582f526f627a4503865120c612743b5937b22121d24256924f14090bd6310882905ea08ac27c8b390b364eb4328905121262d4c5318587169e1f842098b5089f31d244f442f58c4220a48b68827275a1d242e08a07141a27d400a86ab212627a450b866d0c9e335c17a867709f10bd600a874913d219b432890510b46161c84993ad141a285c2e88827231e20a43d1916d0b361aec141827d10be05e417a852909f3282ca5789ca85eb285c41e8a0d108214c498d84f90be217bc17a8193016e0f9439480f723ad1ca61748ffe8d771944831849d002a20ac37b869f08a612fc26d45c1937618842e088290b3609043a4872921261aec603917f0a620ba486947298c421ca441490c90b36104c8498b4f2a9a2a124ddc5c10e5219e43108827231e20a42cd909317ca104c5ce8b4e8e534eb45f345c18c42209c8c788290b364eb432886770b821ca45d08c09002a45fc8288b530a62161c8698529050605e442f45c18cee19442e0854922791ca62d586770c4220a43288729173e00542e890510b0e2a1410b81bb2a791ca633b8621104e463c41490c90b3619448bf853120a2434c2c382830a5205e43eb872914c6217e336827a8e530054539462184824eb43a48ae3169a005442f86770bc62e4c5a48ba317422e7c411958321b6138c32784b317362e6435683fb13762ce433986210e52019e229859b00ce45fa5a4c7490482178c5c98677275a194411682c126f642245fa8c09181e208c25990db2b064dec3b887270f764224160822d0ca216ac8dd8b4917ee2fbc07481050285217e5a68ae310be08b45f8485f802a4eb45d08bad14e6085c0dd8b4b1672217c5cf4bf1969a2b8c9d6865105824dec8448bf1182a304433a85ab23762d2c6034bf195c64dec3b6918f169a4eb45ff8c1921b62a1c5f888c116a52ffe571937b0ee21eec3b6918f21120b045a685ab18022ffc5a44c019a6a14cc4884bff8ca219d486d91bb16962e765f788c115092d2e3288c9896930b043288b570cea208cac190db237612cc5a58b49169e04141fd91d5093a12025a6cae3275a1d245a6822d05824dec8448b9d180616ac5ff911f18012ffe12086510cee178c8dd8b9317fd2e769bd9089058208b412093ad0e9219448378b9d17f212dc6a48c550cee178c5c98c0917eb16c48dd4b938cee2e4a5cec2c10ba257fc5fa4b4da0de2d349d68b9d0cda2fd65a98b4b096e57aa5ced3ad21da2f9a5a6d3ad18062e742e88b4d0cda1b746d784c317e936be490899a9a6b424c6074c998b8241425c9c54921d12b8e3a48a0294a314c45c949c980e211a24ddcb3904562b8a4d9cae504562cea4cbc2e1139124be1708a5091d7193416193ec917f12fcaf547f99e8a3efc1238e9c8f9b0b6425f810521011d7e11b81708a370df44d944138a6645fa090c66521be1e8494f851b08261a1a00ac015193100ee2eb9592802b1d7c9508c650f9a125c96c8121112a0a0c69a81572126199c01d92a1002a1b5c62947cd80764a84586475f8d0200eca2e92a1161a08d496c812120e11a26323877d0f4213ec3448157050601ba01dd09300751d160e3907e8bef24bc4dd83df132d15be14486670d15069e2d483df0bed00ee2b792a1187a4a845b3875f0076194482885a30b0e44ec3a493ad254228845f6836502ba3184356864f09c62a7c47581bb297e1f043e6903d18b645fc3a28677034d1f8633b859b219245fc0d3c1a724a11d7e9508c52834f1d7c0d381a90d391d7e0bc81850fae0b349e4403ba542314c01d92a118c900ee01d92a118921b3c8aa8b6717da31842d78667051214eca6086d707be20340ab87a32ad642a2367c1c72956088c970812320fd00ee01d92a10ade30f201dd2a118a632649508c650cce22fc32784e304561ab401d87e10ff21ca43db87cd1b5e45fc61785312b8244c41f88bed234e312201dc8bf25423264632828904561b3c24e83fb185e36bc3af87b9101a12bc6248bed06ca00eca608c610d9618ac15e80ff2b4500ee54f8c650cce072c16d803b04f536be2cd917f0a624ae4b2e4c99a5422d9a367c6cf117f4a8451046cfa542314c9508c65117e52ac95086cf18c126fe217846a8d9f14ec8bf86cf0f99269e1b2849f2b451b3e2d884e329564a8436785c711d71ab45f68a9f297e492a45fd4ab0ade4a8464c8c9d0a7645fc2cd880d29822df22b7d2a1117e0904089899b095a41948d0960125be01ac034885d0fba269c4dd89bf11d615bc150815d0a760a247a048bfa542044c4cd92d9117d36a610b95211051367e0d781b504cd3666424860a8eeb16a41ef87749b2b0b3c0c34ae793c20b145734d93aaa626b26c8c5bf0446181c3a082ee9b1f4bdc6274d8d838a514a065c4990196038a387c70f05a60b745284d89817a59626c3c06f046e06126bfc0bb27d135f601880b3228d35be33084b70da926a615e93450c7a08f44d4457b858615ea6b5c4ad24091e26a14838d0f11045608981149acf13ac32986409ab312dc2b886d90db61eec9624d538b8a51f220ac19f08292b1e17781ab00dd15c625b882b0ae21b623e5c6530d39)) (q (ReplayFast.packedGroup 6 0x3ae26a6ce511e1a04bc76d4d35826a04bc76a4d33816a02b47354d2380664f4a646cc8d1889335e2c786e499ab1b9c372858707951e261a08788994b35746ad864099433e9c7d88f9d1f563a546f88f0d114602d41c68d44949b38245268e6a99334fac04880751ccd1c4e025807281531c4c0544a7185a229c2648c169053209820d8c1ab03620982350c00d053a1a82646c53719411d662d386450eb1322617492348ae715cc1fb4c8581ea39ea63bc19d01bd31be7708f0f025e395a06fc0f901be0a5a60cc56d2ac201ca608c1db012d2ffe0278bfe981f076450b4c0980420282600c0bb01d52ffe4a4802d029609a25fbc0491a652fd62de936897e3194c83c4bef883225b2563c299158d2f462508b4297870e2c9874b9f8d661ad42674b9d86820bc43c44b9b8b12165c1d84257801a095c3204b9997322e6c0cf81931ed52e6e5cc8f5d032e3e6a5ccc195034206747b04b939eda064c7ce4b8d848a092479d430ba6520c2a5c0c1a12ab52dd60cd930494c70b8416f8a6296a712dc9458d6e8d170a240bf885e851b0a3413e80f70d1517062e08e4b1b6a077471f4b5181f21c0a5a7c12720c52d365a68b4f1c1e0e2c7024b4f871a0e3c8064b4da01638241c8902096970c044a44b458336067479b494f929e235e75488d69557385c73e812f1cf50a9e16281bd0b6a4f1c15343fd8ce60fec25183fc90d312e424f836510d1100e2d487a30f2e0e4c20185ee950b19dc6aa4a7d8c9a411a536c3fb09821202530c4eb0b8a1682524c1bd1a99282e24f809293a716d4a624945837a0b149ca47e1a4d2449a3e0c35507ed1e6601080aa8a4300cc9ea41e78296148402783590a0a41640f3837128191be65b0828918b917ce4ee821714a5079611681e48b0b48dc2674413939629f463b84c119110bd6282938a84c70dbc2f183d083cb08ac59f41d5809e06a4039408f8456023a033d06f275a019c84981e5191a0bd464283df03aa1614209865120a2168c2c3826317864dec3b790c90f461be4648867515562dd42e982170fae55342f9817924a2322a37cc1d508261614849806703ca098c5e1937b22e220b49d68c8d117e3212131d3ad00ce424c0f28c8d05ea32141ef81d50ca241442d180150ba22dd437c8aaa83cb0754033858505ea104c32890510b46424c9d681e5174e005461b815d0c9e161c5ad8a910f82449c3cc8c3483cb057416081bd26f62d143b786750cee166c39f904f03ca0e1c131903f18691e663f0882883ab019c3a48a1280cf019c00a84c30e924eb4033801503aa0bd42098a48889f4a2c84741d5889e138c536865120a2019c3a48a6121264d140ba801505ea0d9435685850826168c831849d275a05744a289d315260bcc54c857107be57ac3cc83951e9a20a40ea92bc93a70d942ec81bb1a2a1ee44148d2308fd251603384c30029113e033801505ea104c8498749142e424c2618c3f0ae22a543dd894480cf424c2278bab13a6104c2c2937b0ee21eec227806705ea0d9432890510b0e418c24e90931416457c6524a0b86ca46ac25981050905113e03389d30b0a2984209865120a2168c8498749141608b4227867513e9282e2c2864f09c6019c17a8a6121261d245d48a85167626cc5058ae3a1b62e92033c9d305ea1614209865120c612749d68ae316962ebc0338ba89697274c57190931755019e25b83df2bd62d24033882895c7104c2c2937b0ede06f417a865120a2168c84993ad15c60d943568c3f1886174495e4ae3a6f645c441687710f7608b425b963b2bd6488c6268679089d274e20982f513a6130c3a493ad14930d9432890510b46418c24e89eb0cda292423f8a1b142a2b8c89f83df0cf220a45a487a308a647a42c04a498f762e3450a49d38e9227dc17a83650b0a1944828858720c612749d68749045a2d2c52491ab13a612cc94d810524612d2e3a482f506ca16145a585d313992d2e11687492126285c271865120a2168c35689cd037e435494d458594c21d244ee8a610b0a2bfa37ccda909d1161617a8a610ca241442d19093275a1ab41b28585002a2c1c2e88b0315ae2d2c529458594c24eb4583858514c22c022c2ca6115ca0bd41b286ad14c2104c84981bd0b0a174425b8b032bd64af4414458594c2424c581865105ea0f7c1b286ad14c2104c82885a314a6138c0de82170ba6161488986f90fde082c2f981790a6214cc586953b16092d2e27181bb0986442a5a4d0852bd5053e0a78174968b08b4227c2c1089d0bd653084130ca244ec17a8aee963706f4b0f4ae387f62842542c01513e929f6261959494ef37ec53b81d703ba37b253bccd51bb529ce8bc8e8a94db194408e906294c30a6c328906316360a6c328906321261d24530812704c929ae11795f294c318cc11b914521a5282e33991c6940f077427b8a16940b01c411348db9e1a3c742f68f268b83236c72081d91b6d104e166865120a2161c84990630e921704209829b05de06ac0938171029e09924facb0d1442098c5da49e985be56da4e5c4bf097a12e463749bb827e3b1a35dc6792b161a6a2e0c65120c641442c682cd0d76170408e82ba90830b7c1708a4e8d770a6c58d45c18ca241442c382cd10aa1d2484986bb0e52170235dc2cd10aa1aea41ec83d17a22e041678ab6907b20f453b82dd167d20f616b82d314d5) (q (ReplayFast.packedGroup 6 0x1f5278bc8a325a21f52730ce611e2e04bc77649199232257a81fcffb09ae400281ec35903a936e605980af1b7140d67f8949f1f71246625289189cf303dc07d8e78a027232407489328d2b0d1419c90128d1f1a543478640a06716342ca86088c03115c5f445fd8bfa1802805c1c72959401eaae8412979f019c75c43a18c9a345a165c3a105952c8e0748e8293f72c8c5e782c713f52c8e5918ae9058a278a5e7ca3d05822f3a18bc319062e01c49fe46fb8c9a08b437d4fe383d63a62720d0271e06106480c46018c02088c69746a1a0e22b2c31986a08f5b1eb47208a0e9fbf0b5c7454fc9844616fc3f481f7280607140b94fbf87de1f4a687c35507692b3668795ea94e359244f842058c9a2c3203dc205159901e603d80790f61188653886209f5b2104387c70f15c13e96b2f8c669f372a6c22b8a8e9f2b192c3268b0293ab28141fb47bf858a0b1c57241cf8b6a1efa040c5a10102073a4cbc9d513e21f84522492f94f60b6449782c7132d29ee16c8a7a9977191465d4a7b85c229ea77ccef923253e4e617845718c93df63b586f5054d0fd61fa80729ee307140164f6b800631822c9c58b0b26182a6f0cc5f094a2f9a6d9c5df07e2474253cc6611015081616c8a788403378410082051b6537866f08db89e4330e424f8be89df30a54181809f169539be7808e6f1e412aa677c8f070a323b4a545c33f068a401a540caa9150212845454f6786be0d6c3044f659c56080c7694f6186be0d6c3064dfb86ae37ea361c2d50d853d76330864909d20a249224f518c922c2a7a3c4c929393d068b8945a9e7b012c02883ce9e7740649ac8f8c9e7319345804f35a1de455a799c5bd2b210a7614e807297af0b540c34a7985c229e2566cbd705aa2b32798c2731d351ece2d387b29e5f0b4416e8620905f20bc10082051c91387670e8f2b9e5604c409a8e2a9e5738ec09d8ec69c3b3994778812f1e3534d669a8e1c9e3b0ccc1314d1f9a3e369277dcdd51ba604c46ff4ef58c8a478a74ec1311e45354e8008f03027639ca68fc7af2325347690d8e9c96eb03e45ba47cd89421f32535c2d114d52a162dd8a84995f16ac68f4c019a3a32ba4dbc0f31801220e44189b6880f157c6a9437786ee101a779c16d29fd08c625c8230882b02dc20a47398c9a1ce2726c5cf2b11268633f89a0930300344c049858b9626124adc59f12b538b67d48f0d02723eea70ece4d1c3a04c47164ee99de6227c77a4e6b9cd63fea6cfd1931b49252603989491b3d3b765498a9d09422a4276ac6530abe1a72766c1af02a93af642c89429d7331142538c489d5b3ad439a8f049bc3080c6f04d45816a3512603d023264e3eea51fca3f042e2ada19acc0706693a7e87690f519e5109633586d5224a109274ed377031a08dc0374e9983560dea740ce9f1d32090c7404d5382d6354a465c0331195304e9ad85f4981716942d58a1686f71d7c0bb43359826302a18ac029062900964a793dc802f005c74e91ef0bca504c19a80ab004a0deca7144ff89fe1592754c0b3016a3ec2753cfd90bda3f3a750c19b032a3cba3e5d51b26221f2a74ec0171a8538862348dfb86b60eba6dbc2e32405005e23583b1002d2ad612180949553129424f8ab095072ad455484a3150536c61af84689943537c2074017802e046c650811d28560eba650d23705d637ea511c2e90d39005e00b83b186b611a200bc0171c4201fc1b789c9285604a44d7951d07a1005e2358675246a0bac1748e2106de27240778469285626bc19b91dd06be005c1d783b1226a062c09385c30ebe05dc6d88db71c06236c7008ca1129e3a245118e8781e603e47704e858b9607da741cf071db617b477d4e6b8bda40122c3c5872b69397613c82751f95392e7788ed304e23b82710ce2108d538c614d806e9c43392c17584cb0b0927064e08ebd1c6204ec78949c19cba27047104e5d826a04bc7744e4b8bce37bc6fdc4cb1bf5017634e805d04a937ee234806706be12c46fd4e479c7e24ac24f898a9c83127c51c4e3f9242265425189769c531b842d04e1b9cd63c740978efa9c270fec43a486d90da3c8a701cdf11c2617b47044e019d2a3adc2f68eac9bf7464c6f9d0211f7217b48174def86b60fda4e0c1311cb915562aa8072892302ec4e040178b1a005a088c7af092204421bac375011537b67778f7d04ea3f221d6c5890b2e0eb25a5c5890b2e0ed23afc2650ebe0982247c94904c90446088848f16961902133c23704cd36de01b80311b6d37a6a728dd69a5703cc07a8e988e2706cc3894d1d9a3a34aa6f3c58b2451377e2c395ce980f14ec29b8c06964f16943239393272d2be6a089341022d2bce47883d095e32be457884a115e507be76e8fbf04f23d920f4c1ef03d1201e2f388070a762c9a660d56d0be932d665a8cc11959376e02480470086391a6e2c033006e00c46e24dd9831e062c5cc4db79b6e37a26dfc033006a00c46df4dd7804a54aa19ac3cf06a20cd26e6c36f07a1370699083d29b5f01146d743358bca0f4c1e78377066936c60228db09b7738842f68e289b6f380c2f68e009b6b010c6da4009806e1c043858391281e00248eb4db580ea00c438080a90e16085c04846e38336091c06f40a981521b8a6d8c049008e3b326d7c0470086386a6d4c3c91f5d3556838863324dd34d669a8f0b0276) (ReplayFast.packedGroup 6 0x1e346b48d711a36340438b8d7f1ac5180e317858926fa00e4025804d0c0518ee02d8c01007118be01c8127093a166431e84eb0b12189c828811d02520af4479862f04ca1f7469b8cf9115e225c45d883710c608bc167864b058a1bba317c1290c5e016c52182ed0b1200e4034859909d613c40fb8171194918be2c4862720a2016c2cc863d023a0af4667803911e604a44988127052a0c0c1768265136a34dc67c889d117620dc1628cca80b700e4025804d052a0c0c2c4805b26fa03345a5860382363ddc134cebd1a62346c0978ce6819b329c028804d1266250c48c8cbe80b700e431786270d3625ec2f3869f00a2360c026805b00d2163c2cc863d09d61624278811d024e04a482882bd0c76180c0fb817104d20ba437280cd11d2354469c8cfb1a26066467548e980d213c42758171009a016c025892f1a6a34ec6968ccd0332411a31dc5890c4e00e4317869b12f61a7c2c79666807324d46828d1f137a0d6c039858926fa0a54181862f0c4e00e434e88e9035e15cc092863a926b26f431786271a3e00e4682812709e218f413284eb025234dc0ba8cf90022347c22989bd093a0f64317858909da189c828869d11d231dc86d82ef019a0b346ba89fb097e2d245948b33126a2cb268fd6631a0b26f4682835b0fa534164de87411b9526f64de87af052a0c0c1d685891b3d26f64de862f0c4e333c36682ed0d39333e0948ccf0c5e189c34e835f0b12189c8288129126212c4ae98468999f16642c481f70d32431c65249bd8c5e189c34f8295060626f41d6858926fa347a4dec2ed0c5e189c34d89bd0ac216242c78599002204a40fb82e90dca356a600c04b180132ce14a95731286104448c889f1b09329614a84eb1aea36b46678a071a8131de27584ed139258ba31dc6810c5e18ec31e8627194a34146b28cf918ed07d62cc858903ea0a5418184eb1965367e9be8d9ea18f0a54181858909e206b49164d839b060a526adcd5b218e35e28c6c1af00dd07a603583f6810307a4040518b9ec211ba65bc51912d932ce6598cb7142d46162c78589230a181a8c3c06b00d248ca8c2d19d0c15099e9bb8267030907666ff8f4f03b23ea28c0c5df0111392e72582731d9545f690f8b60a2f716542c688f70ab218141aa95cca2eb057c5d94b938b1a054488745038a062e4a714c6b7056a38a2871cddf03e2379c8718172a2e7177c2d083bb0c1545be342902e9cbb3dfc72e8ef0a2b73fc47f584d71fd1450e9658c429b070ce41a18d82a18f27a486350fdaa3643f266bc1f128f607da35dc67d19ae2342225cddf1bce0f4220dc67908923e0422580510d76106a892c9af089540ae815901e97ef065c5fb403fa12600fa5c5c667171532167438c84a247066c0d08f5a9d5700cc01b8eaaa23f3f6475b82471eb53b2e13c8f6c83df3b2c0f78ee304ea3dba815c5ed205544762ec820c905f20bc7d48f63040e3942887d10f0309248e2c68922a22b13547d9510f8fb20632523c9d713e605fc5234ecb83de09cc1388ecaa21b112c7c0863f12112e1e330866d170d442e31f844c9717198c5c54f29833206740c98f28a20f00b420495709f03188c314844a970f19a45c34435886a3e02080c24302013706a388dc09d2f119c039455593ca278c25b89e08aa7154c2aa4e7f971a39fc1218e96a1fb33bc22650e9a7e243a287dc1af02dd2ae629b853b157143d61a3825ea1d3071c2e48ddf1bce168286fd33b18b900f62e5803ca1ab0d3c1fb4cc199821372542c5db1509434e842915690e30fec25a8870a19f14dc3ba456f8c9215ba866c6ab0bb206ec88a474b8cc219143a5484f8676213a863cc610f531ea45104ce38b72338a85fc8f705dd42de329855d239509b629b826ca16732041448b70a15f1914b0650a99872000c5ad41e38b56085c0dd81e2964f14ec5934cb595fe59145094cb1996a32c2194c5e30652154caac50a58c8a1a1a0afc15f18c542863309366a1370844aea509186c61db2846c6530d3505b60b695aaa107192c5d5479f8f3e331a1b1c22b06c509b6476879f195d0486aa2826d024142063cf85ee84ff54ec0bc827ea0ff178ca8a507d8c661a7a83dc7bb103a4b1a3b9c64d0ee541e629d917e882f3fac77384171fe529465289482a0ab14c48a04fdf8a6e1d627e3c673045e3602776d0551fbd072e0e5823b02a902a67e390791dd9010e02180a8a0f309d47bd5075801a0994837c6330d393e7e31486310d39156e2ad8f9e9947557c1404c8d988a32346514e6b9cd63ea23a7c0750e9d2e6e019920f1145140e0ca819d1ec505360a6850296a306740578b5092630a541818b9a81170734045437b9262126212dc37b04b605da6e1c0330062370a7e1c19d033e3f0a831c1ad02dd416630084a51fa330b422b8c628c0318045ee4f459762115c5d24eeb972e12945d94e5f95fa115c5844e33912a375c2474e239c66388c775812f1cbd388e09881351c453abe8318e610262389a6fcceaf1e3d303e0d7837a8ab73f6c7a28c0f1bf115662ad855900e501f603b807d1b793c569a282b1039a035c0164ebf9fa23c92719ce331e2a04ec75f483f9e4a3fcc7088fbb1d6a406c81887d5006202cc07d8049067a067c41f4fd1a0b23eea757cfb31fd63f447058f171d5d418e09a8e60a0b3384475a8ff31e2e3f5a823c1db0e12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4c155821104462a4c50a85d9058a485c48f828e89531b4c1518eb88557311c0c384a8851f330c86e8cf11881061e3378c49030e308c33582d9045a0904155828f188d061e33782a3030e2602155c66f05462f3a0c3c1870cde312416c822d04820a3e79c82c30ffd061e0c38c41051e310c3378c490cc22434622428f8cde3124a4b866f1892174415187391301061e208866f18920b64a48893d128217543348187188643b439c8829104e311c8b687a30f42019c62286490a6e147466395450b021a1c0c980b7051e43d20c3c2ab18622a4c3378c4905b2524482e9601093a061c62342ab8cde312433485d505460aac1618981979e311a337d0db16ba308c1688cbd188226046218b5d045a03a465f8a15058219bc5494cbf96ba17748d885310ec22a4a65ec98118862d742ee9177059a2a4c65f8c312b02308c65e875b0ed64a9cb008c46997f26046218a93037e45dc1668b5d045a1fdc3b6918f0dd632f6074923d166605e48658c44930352444c08067188e2a4ca588981196f0b3491b498193022d746228a93045a0a2465b8c410a6e498a65bcc45152606fc1169091254e4dec3fb8c47142a5874618498185a22d7249ac00d12860a6c4448981126a312433a9271289a36c434e493596ba250c14d8889130225cc259822f0cda24d431f849901fe533c549493585a608bc4a1829b111226044b9800d1c6205a449a8cb38cf2200a49ac4b31286308c49a8c41065201ca49acd49104e463c4608a9281ab09bc62286450bca2d746118cb3186213048b48be1126a285406a8c4104da2a4a659cc4505c6132c8739333093a048462040d596ba308c074867b05c6490465982c71602496c44680d5194132ce77182db1525329e16285b5037a3114322916b16b932968499163142d328e16e866d2b39321625f82d9058634442bd8813104a415a118c4a1046131de7b080728cdf06fc337817f27653056271853b21e53006116929a958b14ec9bf4abd88ce42fa0b1c23702c52aee9bb8d86849b19347c282c704992ae62da904290972ae44258ac30a762b1255ccabd15722aea5ffc00d0cf20a6c2b1869c97df07247b84bd78c8a470a310c7290c412e4e3258c4c95eb3f6c3fc8fdd15e92e2e0e391bf0246572a302c5b90ab218123c6c2e10f191efe3df89f7058627725bbd22b224219b45bb416382c601ba5c2c6530a92171489e4b4b968e000c5cb4a51974e2a445eb8afe811f08ac528808e966f14c495c8c149667199cb144b31a2362eb2596d11b16612ca68548ba696331a5462e4a838f6e19d49c0461d8ba606fc94d861d1a292a060748aa894d3578c15e401180224602524c0111c5117e600885f8948700448b94435802210d212dc01104b51a3e008868e84af004412b42cb80220b2a2fec0110bf926f60088db281030044040405d802201724dac01119a9079e00881e693530044697497b802232f23f8c0110fe10f2e00883ca91a3004446846a780221a9a401c0111005231e00888c6926b00448784931802244b2497c01128d52236008888c81a7004406942558022095248ec01126950e76008839c91e700449a848e980224d3a044c011011122ee00890a6915f004485c45a180221682320c0110c81113e1b2844e913b1744af295ee86470bc4191489785b65532106c2170419218e308960c907300442ef858d0b3e46041e8483785be4ee2402ce531c8a09d470f47b38326066479642698b7e071c134478d85be29a21f1c6452c1a20643d0881b0f46169caa488ab1c9a331caa2804703260f8c3c647af898613b2090c6452c1a20643d086a90b9e14dc09088aa8d8b1744b1e86c48f1b03f487a46fb89861eca377cadb02fe2c6234dcbff29b91a565b08f6b175d1a2e1db960c8c7b18ac83e463ba17a443a317c2c30df5189e65183ce8c1703fc757437b86f644e214ac22b0529181e9c38b928c070a0c6424599845e20122cbc661171516261a1869489e319147a844ed894643bc89f861106ca185c92f847e82231ad408844eb80ce4762146c66705190eb66c894fc852b0b7434542698d6e26a20faca81150503362da8a488073066c6c44011807207d403584710022162431386c903ea13b400882950606033475e8b4b02363dda0fac011170a09a40fa80110f5e0a541818bf5232509a627583ad04d113ae00887af03ea0a541818b36875b00445c281f500221ebc01c8295060618f427584f123263be41d68b4b228a467441c8cf91602163e58584a115fd15ce059904689db329c01c918700a2013c026801109da36846a58d85197e32da134c2691b5907d66d28011802200e403584710022329c01c918700a2013c02684ed1b3a3484b368bef1b1500460fa812700220bb46b682eb136a33e431e82651f5a35e20fac1270b2e00e42c7858903ea3d9c23841f781f22e6a0fac5990b1204a40fb803909d613b42b281f50c7a13ac278857302e9165e2c785890b2e162431390510072163c31e84eb09da159430591852bda09940d78cf907e200e458084b12ba6397c6ce45978c0e00e49048269807213ac2768c5704d115ce863826484d300e427584ed27c9016e71f8e47232e129448e40398c5e016c08c8f77007216249be804d009609a202dc59700720a54181863b0b1218bc035805b0c0615cc1da937d00a201344a18cb31232) (ReplayFast.packedGroup 6 0x3ba320c03923e63cdc0d78fbc82c3190478684111f66013417a8fb100e6123c38d873305064c7c74a80bd0d761ffc2318de3035e075479b8f63048e0584279831501d91aee7d98fbb01aa13447dc839f212a0c42320c04d00e6063c786848f0e3a1d9c98f8e9508e21a044008296891f4c7c74a88a31f4d0bd6320931f1d2a0ba47ce8fa7210e3c3445180ef0d7610cc7d9871f0f2a11047d7833d082203e423084d71f72012402680ed00520084247871b0e1a04a46f880b500ee02445cd942903a20bd47d546bba10e3c3407680211f7604dc0558e508c830bbc7d48fa7210e3c346ae80ed01de033c06882b9121a190435d87f1087220f488a8fba921b03b401380ef1f520a9498f8e95001a06b479b824915aa0b7ca118aec835b00340d689470ca60a8247dc0ad0062246ca1e48c382323a5245dd30d287922d608d8df0906f3aa4a134817867636a2400c2451f4d1ffe19e83bd1f5d1f8e4d485b929111e7e0da88ee85eb1e7c17a903d1d411e7e0ca81a122464f2c7c847939a6629346998c988ee3135c814430d861a4a049e4430d813e172c3b081c725fa256c3b8810f005a0c3408e83b48ee344a417590488ec308f408591be8e8f174c29b908111d91cc63368cfc8dd716cc7ca86c68dbb0d7c56580728d9f175c0bf87468d0f392413a8e2a8d0712cc6a1442387fa2bfa13ec27d0d06108a337d5f9104515d60748b328a0f1794a9292f1141113ae259952889cb0b0c16289c4851b1914146948f0f2512a62608e12889f12e4250822f037e200430984b909420414ae28e8b10261dc435f87bb0aea457a21fc91d01d910ee0d28aba88431e7c47643e98a6e14cc5e943a98ac6288a0efc1df15ce0b1c16189f883bf2f1c51c82c11639061e2da8ab92966077a06ac0a51892061c5d492a1030e2ea40528c4901aa078e2f28f4a81ab061c5d481e31886311c05280d51891078e0c38ba903c628540e380a516b231220f1cc470752078c58043a9830e2ea40528c4905c602946248a9322ee310468e959916b90a3e16d8f6e83c70b1c0c38ba9014a31241718a932c0e2d72052ca9305c217640c38ba9128602944cd8067188a46d433086dd1052078c50a828f212630fa147ca930376166c0338c45030e2ea44a1899b186252442718d1517c212bc1d494ab160241e462141e3814a019c622818717522a4c17081c70b92424c61f92bb0d9e310a052c18717522a4c17085d92922250c623828f1886108424e893f1862464c26186db1052166c3d180a5142a071c04f91350fa208440ab93770bea0f648f6932d075e23ec4ad89850606363479c84fd187d02961478c4315260b842ec8943030e2ea4210849d127e30c426186db10521e8c864873f188e13b4a4881bb042e530c3eb8caf041a17d458080a507d208d43ce879b0e62240404981e303c2055c0b08e3111863112210c28f1886311c2108a1516ba2a4c10b82e1292219b441b8d171d3e20a43228531219231143eb954d02f241fc6204421851e310c62381871752250c5ae8d171e72192c11a8421187d0a3e623818717522a4c17085d92922250c147849d087612c4089856716ba12cc8478cbb104a311437a843f142a4564add85bf0c5618cc275443f893a061c5d490d924fe2c0221dc18717522a4c17086d30d6e52444a1893b0b7a30c42618cbb188a0dbc1f89141079a26f49d88531099e10fc21784410876205c620428f988e2a4c17085d90da6061c5d49491128624fc61884c3089e03fc5ae908f09ca464cb058a1509520a3c1638b01001a08d428344e59286061c5d4893f1862130c54985d916ba423c412882905c2524465d8c4509ca2f84b0584a914291396884818717522a4c2ec86ab2922250c1b291372256308c30d86790f6222d40dc8a15057a0aec2df862b09d5113e4a18187175224fc61884c30da6113c580800d046a139441291090a0e2f848c9906a8a0f250c0c38ba9127e1adc3f184cf11760dbc1f8957d00fe0a02272ca930bb2423c5ae444f9286061c5d4893f1862130c6238a93089e464cb0594c3142912a654981bb0b7a061c5d486b710522094864908b1882139445a83610bbe0fc45fa89bd19c633ba227c4c315260b842ec8187175240e440990d9142a582c5ae844f17c10a3e62286611de9061e2548c49051e310c5ae9215104a1bd43b585d105463ae40338c47128a2854414818716021abc54981bf0f9e141c61f91f9257a127423c89351861141e2548c49051e310c5ae9215105245b42e882a31d72019c6238945142a061c580844502da14c4a4544a995261bac2548c4516ba0a3c62182d10cde1d0c620867b0a0e47bc259866f037a12a45ae818716020fec4008ca7093a125c623466f89522d746228667045e061c580800d142a458c6238645152619bc620867b23de12cc86d8c232b06384c618466f895231145ae82d1045e0a3c621853714821d8433780e9184519be0c38b0101fe04144418c3089530a3c621818716020ff693890db002d0b4e56581af024a07c2155c01724e10a3e1478c4921b60a3c6248b5d05a208bc15582d3030e2c044a18c2301de03a425482c5142a32fc3f68c4117c219ec1fe8507ab0630c2254cb5d184603a477342d3928619143258c450a0e30fa147c4a9030e2c044a1829b051e158c5ff86a3139231da147c4a916ba)) (q (ReplayFast.packedGroup 6 0x14441c82b6823f0144025804d05020de408f898d0946387408e8d52823f0b8416f886681bb01048a788c505b621aa020c8370c4e04ac3ff81910fca18c431986b30bce014402780410096013404a8ef11ff63dfc7fc80b10676047c1f58ea50f3a00cc05d80f30e32058438080dd200a0654120868f1f950646897946700d606444b4898712ee11bc22b8ffe832344bcab0804f032219144d6888b247223820c8d1170966519cab0804f1efe45a4466887302fe25b2095c967106e179c028801f0096013403580951de23fec7fc833b03223a9408f838102560c447fb41918716090441b8ffb00a23fe419d804b012a02c40278f7f009a3bc431385e7008201a40358033027a03cc45290030e361e3c5fb9147025e0fb41f590050326064478d84a510de0e042d980d120021d4c65d85fb091a205c6718978871720dc7fd80511ff20cec02580950162013c7bf804d1de2189c2f38041003a01a41c5938d2a823a9401980f30e6a0fac427879b0326064448080d11e9e024c0b781eb1bfd1cd60288ff9009a3bc419d804b012a02c409e90030bce1cd43ce812f07da3c6c252886f200212344bf8a7d11511cd60268ef10e321cd208fc0b107d61e6c480812f01263c6c08f8dfe87171f747a7804f1efe06440288ff9009602540268ef1107a5504752412b87160e34800812b1bfd20f619d80b119d5189e4af909300a20074025806900d6019c3658623277615ac3134837809601442ef82eb1b31205e4c3892721de455c36c865f1b252006028804b1b991ffe028804b11311eae028804d0c66442a228c45108e11e4e4ab845712651e1e88d84ce8d1f1a3c8db472586f2124c08e93788e470bac8e28ddf1bce0f4a338c67100751ba62e18bf0832f08bc4e1819724c50fa61f48bac8d330dbc34c46bb8b9607142d043338666479234cc5cb0b41190633984a110e1163e25c95c48a6b27641628ade8a0b575c251907a89df12dc3dc882919ba11fa21fc105254645e458d438593d2188219fceef025e398a190d17925450c7e88d81d52571040607e81d70201096621f843901dd065e298909a82e308d471840eb8472099204ace5b012a046c0758e57009a0ba470e409582e255046de8171024e39cc04a8e670722046471d807d01d6395c0278e49048209641c28e42812b05c408c8e3b00fa36f40758e57009e392400f806b032e090412c8e43062207741c08094832f55040b8cdbd01d6395c0278e49009a38ac00e80691c2e03cc3208e43063e05c40b787dd03a20c8429a4171809a38ac0278e491c2e190472180eb1cae007400f806900d60904452871b0e1a065c0b8831303a20e0404b8321816613ba0cbce17009a38ac12088a50e36013c72486411c8603ac72b80f300a239a402a85051cee065c19f8d7d09dd0c7e6de80eb1cae0c84120831f03b613be17680d086430134715804f1c921904721858f0fb90c7e733804d1c5636f445287150e361e2c386879300a239a41788339009a38ac0758e57009e392418f832109de39da320c1dd1401163e733804d1c5603cc05d80511cd2152e279830b8616036a29ac0511cd2013c72480550a0a39dc0cb833f0fce0e0400f806b062103ae027804d1c561a1c2a5864101d614d470b40eb8c82152c027804d0d0e38ac07a81191c76030407587250ece42b42c746418c82385c1228e5a8c830904aa0458f826203441758e648a97013471580511cd201ac208841908d239b229ac723136d13be20884191cda1a64a09448f832a09d467043238bbe267a0b0c047236503460688edb008a05847868d4d026204cc7d48fbb05d23e7407a8323024a37c401883c51f623aa424788170e161c045c08503168a3ef40a591da891f05847868323024a37c403b81271f7220dc7d8432381a205846a6832300fe37c2191ce9501a2058476d8f0d02623ea41748f9d01823e9c1228d7f0e36123c1919342891f03440b08d4d1db63c340988fa905d23e740998fbb04ea3d8c1e293771f623aa479b881726390c8e74a80d102c2353476d8f0d02623ea41748f9d1f4e35fc38d870d0096063c2818b45034201640398fbd03a24fdc2a58c0e82c3034476d81611f7604f48e28e5082c3123c7d9811b1be2034476d81191d2a03cc08e8fb902c20c8c7d780db0e361c343c384ef1f623aa419d943d0dd233ac7288fab031e012ca0e44ef81a23b6c08c8e9501e6058406d871b0e1a03542478fb3023637c408e8fb9078a0d6c728846908e2024c5059065094a574c61d448f823637c40688edb02323a54079811d1f7205841918faf067a1064855846301b6135c38a871b1f621c841e293191ca204ec277909f05163e72191c11d02c222d47dc83c91ca2046474a80d11db603cc45d83bd1f610bd612287ab1afd05860688edb018202ec4618f0c81a3421c98f8e9501a203e40b040d181a205867ce8f0d1f4e0ba46ae80ed019e0ae448687f11c59051e23185350645034698f8e951e1a02f417a8fb10506034419b835b06ba3ecc6f18463082203ba068cf0d091e1c543c5804d00e605847d580d11392104421b889f1f5d03460b08fab009a01cc786848f0e3e1e5438e876705064c7c74a80bd1f660d0c32080ed01de00a401080d1082211842318de3051206bc0ea89491e6e3d8c0a381d1129e04a40508fb9240245542c7416182c2) (q (ReplayFast.packedGroup 6 0x156600c855886f700641bd4567803238ca2b1c0191f7d0a7600c829c87eb00641fa41118032044208ac01902290eb600c83ac8a730064686451b8032238a287c0190d9912d600c8830892b00642b1448f8032146a244c0190ca9114600c89a2889300643f6441f80322672204c0190acd0fc600c950487db00644cc43eb803226421eec01913110e9600c8984873700644be438b803212521b8c01912e50c7600c895286270064a0341fb803207ea188c019127d0b9e00c893a856f006449b4281803224b2131c0190911094e00c914a847f006448a41e9803224220bdc0190811058600c8906825700644814095803223e2039c01911ed01ae00c88f480d30064478405b80320dc2016c0190059014600c8072809f00643e9404d803222e2025cd9709060d945ee404180320dbc85886bb101e2fba00fc6890fe5007609d8ec280371744609401980b6006400f812b00d2232402d893300320b7c00f812b00d6019c020801d07b2006c4bf89b10ae2128411f401b80b6007c00c86d3099e0134074804f1da205fc43b801905be35244129109104e1e9c026805b003e1b4c267805101d23bdc18e804f1da205fc0bd804b1c4e04ac45691a708a611640218dd100b6007c00c86d3099e04ac03580670082223c43584a1074e006a00fc0d500320de404a84bb0cd601ac033805b00820f64028804b009a55cc0f4801f12320f5c0b0848d1e562bdc36c423f8dee13720f4c04107e212ac02d9573003207a404a84bb00d600741ec894d12a2455c2d3882910561e8c39385810a62232480982df028603fca23907683d301ac033895e83231694ae4409580b624ca035c05b12660064035805b0cd612cc06a87930082504c1ec804b009a025477f813b2a5e137a035c05b01aa1e4c0209413003212fc814405b80a2013403581e90892114402d8191132a014402681e90892114c00c804107b2262c25b823f003a26c475e90d2847f014402681e92ade112202dc051009a07a4224806b08a2016c095c0a50031016e35c8051009a07a42248453003201041ec804f009601ac25f805b07ee0dbc88d83d70b9a08fc3348ebd025508fe00c84bf00820f6462a897f10fe12841708b4880b7006425f86b900a201340f4844908a601041ec804f2236453c02d84d920d2006402083d9050107a600c86d300820f6402784b3032207a411f825308a6131c3c3914f00b6098c26e87c3206e0a068ab897f0ef62492129c4c7009e00643698051009a20ec3d58253047e07a40c884b300820f648a7805b04c613743e1903710f1098e4bb89211e6a263a11fc191132a07a4259804107b208fc41586f709ba131c8a7805a84a747c43c3423f932a006427488e683d300640278041223612cc43c882b0dee0f640f484dd014907a6020806b07ee574475e81918082455442886cb03d104ae84286d480d312ec25b8968803b178c00e401f8bbe07a200ec051009e49e200dc051009a131478090170832409200cc96700320104028804b21b6226400d83f1003a12c4ab985bb253a1f74033893300d65584034856b003e0c4c06a894d00a2013c68388210256336422b84f7189d0076020801b07e201440258899280a006200dc0510096226486d85e50032558435980410036007c034806b07ee4cc41c0839b073e0e94ab9840f0b42098c00e8c19050206444d5401d8d66006c00e86751ace194c37282b10c7a143c129823e8503098cab9804100d60fdc1c08051009e1ba468380d503224b2a131c04100d60fdc1c080690ad22544ab981919266012c04a8051009a235401880ad01261c2c4a68051009e01344108aa91a0e04ac2c4853928fd00660208051009601ac00c90db113206441fb9155132a26e44ba801710b205820c8c0510096226486d801900820f641f894ab125626544ba898b00b6469c25a8189a1fe457200cd0db03121ae402080510096226475e8051009622642f2896b2ac2263c027801b00320134781901902c23cec20f9413002e1a3481689930dca0eec2ff886d1492045a0c4c18921b624ca0c4c6b90822012c028957302c2226442c416180a20134720411f81ea123a020c04112a2047c020816105ce012c04a8051009e013408e812702523cac70e8e1b05d20bac05885031556034474385ed03120f7419d83e512421fac131898e8313012c04a804d1b6a374c0978dd482c3014402588930b3a0b9c026811d1c3a386c17585f701a244d410b885c823f0104028804b079e058408f804f00960134034806b0bca132c266880115f2387470d82eb01a206441ef8bdd118a06244354191809e012c026896b11a621ec0c4c0e91ec9058608f804d00d201ac4828f3d099613344c1897115f24e0c46e412b80a2013c026901d1a0e1064554411f85c60624095818905c6047cab0898f1e7a179426584cd0dca25fc400896d0cea249418389ac823f0b8c08f8161009e48e20c4c2e3023e0584ab0804f135648e4443411f85c62374ab0806900d6219c2f286e50cea15b408f416182c2062416d88dc83130584166956100d201ac65b856d05b6047eab0804f0096238408f88d882c30b34443812b9e7a179426584cd0dca200443b887310f619d443583071115047e29b818881bb085c0684041906e189c02080dd023e445c09584cb0036006408b804b009a3872095c5dd0d66) (ReplayFast.packedGroup 6 0x73c61a420fa2ee0bac06e8a90839f09b45484177809a284c8b18623152200bc5d38cb5045a17248498c3300ce30e435880d516b60a241678857186a17848f7917705d645545ef8177186e53f43ec83bd1486093c29741778b5e174c29d83df06c615e2026c49d005e2e9c61d84b116b61b740268c3907aa05dc509842308a230da0bbc02f0fb62e9a026c02f174e040c61e8b5b0dba003433a829b0d3a013424a8c36809b00bc3728ba6805f00bc8498c3300ce30e400a8a91039e013461b82e126c1013601780671872005406a81cf0cc201348498c3325422bfc54880d1044a088c0bb8a13097e0b84ad881bb02ba29e44148f5902f2166c3c392111869073e017804d212630cc00a80671872198457f8a910422073c61b86cb295616ec31584af17162f7c50995b102ba20a42cd96470bbe23fa0e7c02f009a424c61980671872005457f8a910da22d6a026c02f152251945ef8b5b009a30f416e8067275e30e461b80d52c72424c619404da54200be01783a5005e1d840e38c3b061a2d6c0268c3d05c62d649e49203209230dc319810f0dce00b42f294230b0a203c8c98c211872048461a404d95222bfc5ad82db0456013461c90a10512209c8c787a116660a5442f901101d230d40bc853124ce3082026caff16b62a4401782db18760c345ef804d06c230da026c5bf0446402461a8a7d01a900be61d8a91142606ec2da802f18720f540268c370ba6085c0e78aff058e3e143ac8fdf103614c42a18541186a1cfc3d195030bea02d45ad8f85102640dc40c918f1522199c1158289224e093461e8ceb04fd073e5488b5b07a609b461e84211869013661d8a13005e30e41ea804d058e2bfc1078c3d039e0352107ca9116b60b6c1718b590842181c91c8c3482b3248c2fd95e2809b2a4455c8813206e2d6c89382db187a0b8c7f0402f9426013461d80d5041e08d45488d031c6230f45ad937702b2432c4128c350dea1f8482a802e841f2bfc61d8f85102640dc68181591879013661d8c3714262a440268b5b15fe0b6c32682c72c26078c61e404d809a30da0e7cc3b0cc2040c5d382a7046a284c2da8159009a209461b86f5039e00bc619905510f9073e61d8103174e0a9c509804d186e12fc3c685b50c8a073c107832f16ee45048c9420f839e30ec0818ba7054e284c2da810f02161e341cd84bf232632ea0e7c103174e2a4411a82a70cc214c41078c35039e0562107ca910fc22d6a017cbdf0d72460c2528ce509620f5461985910aae00bca168d57186a4ddc79d420ba2da43242ef86690baa06ec16e817f0076147c107820b063614c4051821110921822197ca91046a003492d94db057a4d141f580ef05c62d6c2ca81cd22c2308461e866b0bb2103c5c186310cee30e40e7852b065e15a4070802c839f20a43d18a130a62073c6578c36839f14c49d78547187630cc0e7887c881f30845ad8a910cda176411a800d0d6e22341fc894b01d22e0c41387a7084e0c6c31680d3081e00acacf4421846a003435b82e30cf6428c92d848901a632821e9c5ab1522085c2108c350cce06ec2e9800d1272449c16e95f510523a7c9b0873f21921e8c29885431866083410585f502f24ae42f18c21129614ac074831b2a2210940ab845b11f60782026c3d3187a0b8c39a867d00991cd667b8c3905c62a4400b82fd18422d6c92082db24910f4e35c83a514262a4410b81bb0ba603542d386d302b20b8441490c90f4644743eb840d0bea028c0bc8bdf07b20dbc1e98c3502fe2d6a1e9c5e30f0e0f4a1b0caff0c9a1cd461e8159104a1bd47c2960d06c2284a39aca910e6a284c10b80d105d648da39ac5a706c2078c52846e5854630ec2d3849d020630f41fe8a5088472a442e984231876169c372809f0b961cd424e86bf1036166c3d18741063a30cc29d936d0bde0c0c80a474198760a8c2d38a508e6b108c61d8a91037e174c15185a70d52027c2e583610e6a1ba4619831d14a1108e04f85cb28ca12bc8ea830d26fa30cc5d38c390b4a1abc54887350ba606fc3744361893a169c35486b92326172c04f8361174e2a4408181bf0ba630f439a883515fe108c18e8c390dd230ca39ac3d9262d1ba66b9937518291b96325864d18660c7457f46dd974e1b740818c3c8dbb30ec57f82c305a22a44953876f22e245b440f944b186e177436e8a13236214c428f8c350a8e56ba36ecf8518750d861b0830d074b482c1538c3c86c3071c2e5909300ce00546198c39061a47dc9d782cd257630da153cc3b1a4e30cc2d6864b038e056441488250b361bd48fc849d2326027c1d287d10f6a161a0acc6dd01a9040e61d80d505b2321425f8aff02b2344408188131866415c412876b054e284c18e9193258e2f7a0accc3b01aa321457f82a3058a284c36e88290f462ca40ac844519a20c740b68531186e2f7c3ba8c3482b3035461d82c514261b74414859b104a1bd461984e30c9616b48fc849d2326027c2e58a910ef20d848f683b506060d5427e812b02b11b762748b5a8207344408146cd8c921984a4d468f8bb23e82317c1bf0c5d006600c86dc875300641d4430d80320c32346c0191579195600c8bfe8c4f00645f7460580321812134c01904d117fe00c917a8bf700643a045f780322bca2a9c0190aa5162600c8e968adb0064883456b803244322b4c0191e29)))) (q (q (ReplayFast.packedGroup 6 0x52c42278aef009a49c43009528824300fc5f6803b02ca2fac2f28b4705c60cac8bb8be510aa04845f4416581aa00fc5f68411168e03a400a8b9700ce2fa401d80170c0212f471e952920e64664026403f807e29fa066c2d9019900fe01d820b17d6169c01f8aef05c2193439d8b97065657d45a3403f807e05945f48677032e14c468541658076082c5f585a7032e14c401f85d11226245c33085430a7615043228be302ca111450189d30376085c5cb8b4705ba449cafa8829104e209424e90c90f46463c3d387a10dea1f5c10685f5062205e4058804d0986128414685e32572187c13b852b25ca2f720b2c197007614ec5f1820b17d619842d38531007e174457782e10d9a1cec2808a03172e209c0e386b7231e2d1c3b0822b051209ec0bc8165267a552c311942d0a5905962e28165047d082e0cb803b00ce2fa429d909317c5065e5a3820f172e06fc16b8197007e00ec2e886ab0cda000c893944917d220a4412806705361e8c37a8beb195e169c1058a031d3e055c0b682111c622f8c31f92bd23f2535c23c804c841f065c01f803b0bce08d45a3866d224e20a441387a3195e280c6938be329721a245f4806702e22fac0ab820b8076169c33b866d05ba449c74f8829042e166c50194e9170a2f8a0cbc03b15de2d1c432912717d2209403386f517d6004ca258362807f2f9401f820b172e00ec0cb8beb0b4e2f941078aef0c9a2d1c16e832b2241083e5f2803b0a662f8c1058b970ba2349c50181bb042e2d1c0bf82dd218a449a105c03b032e2fac2d38be50ba20b5c39d80cd15de280c10585310a6608ca105c03f17c9065e5f2803b00ce2fa429b803f8fc22d1a01dc03b00ce2fa45f393af15de00fc5f2820b17da00542ee8b97168e0b441448a7f032e229c1608a0284172d1c01d806717d22f9c9d78aef007e2f9416f822b0512424c5f1885714fd00ee5f3823901aa2fac01f8be5041e340c5f68b470cd20b7c274882922da29fc3f0803b0a620c6c105804d0962464c92c8f3b01fe588a105cbe714fe0db45f38b471a062fb401f8be50fc214c406a84e9104a1bd44148f8515de003411a829b041632cc35183f308d1083e06a8beb172e083c02684b123261f340828bed1e4609fc8398b470ffa2f72107cb97047203545f58be7041e2bbc6428bed09965272107cb97065e2f745f38239168e03bc07482d11de2083c172432f97ce08e45f58f4717da00fc5f285d50cd22f9c39c865515dd08e606a8beb17d208e413f8bed1696035401f8be517d62fa411c827f17da12fc8ab88250dea19143318be7065e01348c9904b24f603fc1348a02865f19145f38405065e0db64988a02865f3e1493d860f15dd09fe5f385dd28ce56045a382cd05c6013453f844f172d08e606a8bdd08d618044298b46846711145f1403f97ce08cc06a823914fe00fc3968be2807f09fc5f684bf065e2fa457792a91052166c01f84bf05c217643308beb0e7216b465d8363972e0cae24e8311232500fe11c832b15de4ae4298855122fe280c1118313007d09fe86d823984fe08e45f6867b17ba2bbc1978be9168e08ac3f295fd059a2e5c53f80e916661d6c3b592a725362fac1b0d61d009909fe501823917da19ec577832f17d22d1c3f295fd059a0bac5cb905f07322f8a11cc32f17d22bbc06a86011eba2d1a119cbe704664ebc5f54233865e2fa41b18b97046609fc5f6423386c62e5c00683610cfe08cc5f186b906da18fc11c8237168e0e6c24e919309920fb21cdc0d50bb647e440990ff2112493cac0804c86db035435c88d110060fe40269193020a51a425c938486c700341b0867f04662f8c1978be906c657f45f643638cfe003411a8803009a05842d68661098641b416686d92ace21f21b0c36317da0d845ee832f17d20db43188b4700062e5c1cd85b525e50e6e0018b9705be131433286450c1e48aa1b6cb47001a08cc5f185ad17ba0d8c5f684c5065e2fa4332800301d24acc5cb8827046a22343d3868907f20db4213436386c20cbc33d80d508d61804275882286c31ae419780d508d6464c2588601204d0cbe1978bed225e0b34a4e8a8517d6355ca16859117c60d845cb836315de16b4a588a7e86c7355c006943319d10d861978d0317d90cbe1978b97150a2fac6ab90cb0a9a176c5a3942d0b222f8c2d6864b23624ddc501817115de0b1c6518a7e865f2a145f585db0a9a46c45018d57285a16445f1864b19fe2d1a153d5970c3e0b64926427f80062d1a127c49f049b0d941ef8402844b446441387a1044a424c16f8b032c721d543ef8aef06060f6469e42258c924dac14490110ade551429884572126309495c8c4a839f27ac0018a1c809b2d6c01781cf0dba040c61e804d186e08941fe8c38844b040c61e90db0d021962026c103187a177401781cf0dba30ec5d3804d058a284c22491b117be464c29885b3041e30e43338bd721b60bf2107c00d0cea0ea4897404d805e2e9c16881cf009a3fc47f0919305d61da2081c1cf005e040c5d341cf841e073c61e420f809a52ac61b806718724754619853b005e2e9ca5e84972c360b3457f89111425073e033802f165105de11182ef02523f22026c02f009a019c0bb8b29187905de0268067187200bc5d3909318662d6c0bb81cf275e532c57f82cd0731073e0bb8b5b009a019c61c8c37041e) (ReplayFast.packedGroup 6 0x3c5f6836521fe13dc0ad84f5006a08b40e8864f09e6138c356847307f6093c38384a305ae1074242881b05ee041c08487970de20e4c1cb870b016a4f720a4c70b0efe1bc417b85170649003e5f682f321fe05240e081c30b0615dc586822d0c9e13cc4b289610306128c16182d7103620642cd875709fa0944125830501f2003c05f80bd0909003e00793e0830711cc1274149961a13cc239803f0292204c16e4149829200fc2d7836512c2259420083ff161a08b40f9864f09e6138c35684732112444c12784a3058622dc36382ad103204243ab88b104a2068407c80db0e2a1cac37687050a2a09c4104818282932c34116864f09c61ab417981490e0d0bce58684f308e6204c5f682dd849e0b5e25182c30dd505265f6865f03e613cc27186ad08e60d942d791130a260524127c24f18cd05262d786ad09c60d9488985cd161a43fc11681f30a62193c27984a305861bac24287fb1036206408381090b361d5c27e82510496259462d830501f2036c294871502f20524376420b89e627d458684f308e62fb400a823f096228840ae8c67058e3d240ba934501fe082c3b941f383e62fb2146c4c1090d07ce0f9847309e6093c633820b1892128c1ef91a30f8a13720f9cb0d18c200fc1468c670946337c51081f305862ed432d94d283e7128c66f8a21044616fc2d7864f0d8e206c409859b211253a40ab94d303e62ed40dc822d252d0a362798473049f00bc04189f4844b0354106c4b9097a30820f0cb2507be2bea052c5d106ca08fc12784ee805f020c0338015014a035410685a509c600bc2e886ab03c200fc11f83df06ca13bc3d887970f460e54206937f03a614ec50e41e1802a019c06a84b70b4a1744a3285c7095e07846b7853b0eaa20a418187a3229a17ba0f0c0d50b4a17443558a1d16122a6c0ae96110376085c41492bd0b361cfc3d1836906d6413c0f087890be9083601780a5002a035425b8083041a00fca3280832126285c00a8067189e08945af420d802a03542e8823f07be0d9427784030f46285c20682171529029600a80a5002a00bc0418067096e0a3401f823f05ae424c1068c4f1536287427194bb0bb206ec68a87b9105244ac30b92ac841b1b2c3159093002a00bc01f8365047e020c330820d139a285c2ec95b109c652ec5a9882901fe4afc68a420d802a1b2c3159093275e52ac01f802f096e020c95082dd059a4f2415c904d02ea042c0878123005a08347088ff303ba3d62106c20d099d0b7600a86610d9618ac84993af0b760d9411f84b7208a35642b88b3d14a62a5441487bb01fe05742cd91a7268a0af4b239211151e18ec2ca853124ca2a5a16bcc5d143619842db8365096e0bcc54c86d5219a209430d91092c750a3600a802f096e020c03392a128ca12bc89d90932956188c6268c5d14362c1c330815d05e61b54414859b22fe48442988c550bc64ae429f846b2596133c7a942818c92191c581401f8a76007c9bf427f839a043c15d4277abba0b647a0424d8562058211fc49f01a908863468467009d027604e8280841f3bb434741c5838a473a106c377065a55d42ce41218bc6203a041d64502ca0c34090820d0ba2019c06a90932c36083c1268083059a2e1c87588290f46315c9bf803e841f586c0b285c9101218ac8b14083ac36059484985c9038e1d84358815704d609341668083047e586c106812102ca424c033830d2b5a1ac4091822121d2084410795011d3d093608e9048810714c4849826b0106458a11fd345047d020e31180828473201c584423389060d9401f42218b5200fa107c5d119e63a7c3f987ef0c2219a43be903709f61b6c261911b1915083600a8164841712e406a416582ca083410581210b9201345da84ad00ce03548d08c6518a62a7c29d85a50d5e174c0df820f007e0f7c2f787f320ba1e841b38c2e841f169404f932f07b21ba2105c20d02ca04842e486ad161a2ed40338c65041600fc257809f23a6314c54f8b670b4a174c0df938f0dd208441ec93368417019c632812101aa08b4356836507be082c6298a9f0ba6093c107420b8b52082c54f420dac361d2406a8121095e12b4026803f0d5a0d940cb820d161208b48498c4f1536174c0df92bd041f1dbc94d420d82421d2406a84ad009a12bc01f819701aa12bc01f84ad009a0c1c84995c701aa12bc01f84ad009a0c1c1ef85a906ca1ab486d8a8f0417174c0df8c14832f2ec41838ae282cb019c0b28bb102ca2c24b0e804d0242035411682d9117e20943b5929b153505960cb8d6b0cae0594090853b032e035410588290b361e8c9b6937f0606570c01f420b897e57920cbc04d032e035432381210a7616942e88d6f096e20a43aa859b0f460c0c27d937f02ae00fc2579104832f013409085d101aa35bc0268829032e05960b28baa832f04842e891d323aa00fc24e824d01a905960018b5e8243048406a414d9f020ef441d412182420534369822322c652ac110862b17160b920a6c1210b921ac40b294ab0d9619bc2ee82232362290c0a681290fd10596110801505c904861b084b900ce3174b0d849d095e00fc1b28121175e00543308b6105be2cf407f92e08243586c257803f25461ef48b8964515323004583403f807e2fb409090db17b9048601d816517d6035425e85a7007e2fb4208801714fe2d1c16d8121172e)) (q (ReplayFast.packedGroup 6 0x3f840c782eb05d20144068835f1f8500de09383d922b60352014c02101c5009608c80091dce3c440c18f11004a095406a402580523f9401283511fce0bc41ad8fe9066e04647888411024a37f403b93492851009608c8f1100523f9401b841100123b9c0228d77024e3fc40928dfd072204cc7f986a700ae0b747e28025284a03d47a6870b0e02070c0ce80d0805335dc0328357024e3fc408c80091dce5634360818720ca0aa40928429053a00a417d80e30932003412b805d0a1e07c44a79354853b0d5ca8d87cb0ca63b54129943880cb00240328ff3053a3b9a12fc1191e21095600482551dcd01960048ee702323c44032825584aa04bc1564255824e456a032c1191e2204946fe80091dce3fac208812f0262396c7f080f10062002477380f7008a118417582e90f2a0f14754811f00c903c61a380c08193046c788405786860ce47f5842f1fcd014e28c8f748013015c08c8f1101e23fac0298fe9068e00247f984d5024e04947f88dfd071e1c4202bc0f100a600240778057210e3c4202bcfeb1d4610447f483471fe613549fd40538192097c78880ef082203c47f580091fe6049c0948ea31bfa03ec05e80ed0052033c67a8fe5261209541a184630e363f14029826500ae56e414482b7114235f4068425585d2095202bc0f11fd603240938ea301f604a46e18dfd04be3c4407784111f8a0cbc01c8f4d05ae25bc19b835d00ae3fd216bcfc51fd6068c0d581af1eea03447fa95b9008e02cc1a590c08193097c07780091e223fcc0648ff084bf03c47f580091fe604747f884d101a9032607f80c908ee0132078cd7701e2104421b8439085a3f9c07680290172033c06282d71d463f9412f8fc501f20bde06d87150f16227a12fcd7701e203b4067825f06b6231c238425f801203c421b8fe71fd20cec8438049085a10e42088d7701da4c7c01480cf1d4600cc12f82eb01a202dc16b8fe5113e1e0c1748fc500a603e403242d786ae546c6b3847084bf3fcc788825582723f8207ec11d1fe103c607e80f0841306bc8c440fda0e63c440048ff30f3203f20d0c725082503f609b8e5a80131fd400440539f8a06540ce819b1eea3e9c1048f4c8013002402982dd1bf9014e00480fd00a63f9a07ec3c91cb602c605882f280a706847f282551f8a421c0048129024a3c4475180bd1fd63fc40298fa701fa0c2c5e184f31fd23f8c15b8f4d2b721b8a0d0c2551f8a421c0048129024a3c4475180bd1fd6014c7d394790e3e1e546bb81a11fd2456c05883091cb63fd41ac871283430e8c2fe87c080a73a8c029805f16a202dc16b40c1878a3fa2004cfeb001237f409290871e223a8c05e82551f8a03f40608fe700920cf4381819d0336047c7d38f4d1fca152c7f140c1a10e3c4405e82551f8a03f41e482f700aa1c0c0c781a111de3fd2004c2551f8a3fac07e90871e2200247f3844105ee5114a0b80b91d460ef47f481f3071a3f94060811f0e05002612a8fc51fd603f419e80310092097c8a3871b210e3c449848ea3282e049c208800884bf421c788807704aa3f140ce81a1023e3e9c7fa832b056e3fa2004cff11fd60cf4024808d00623f1407e88bd04be0024966870b22b63f94adc93dd056e094c0d7894e865f063c0d0805106ba3fd212ac2e91fc2095472d9087026a3c42191c2ed1f4d095607790871e2235dc3f8862b08823f9c17682e901a23f8415c8255025237f403b83c528463fa419585391fea18342f6807a84ab10cc7f584411fce0cf420890871e2235dc3f88623087a0c8c9fd8ea3018a0952195cb9d1fc90c8e1e2915a860b0f2472d411f9f8a066c08f8f4c85ef0d1c179c3bd1fd106961e2818382663fca08fcfc51aee06540ce81a11eea3e9c0d28ff48183012402a83c91fcd009607a8045033600d40ab8119024a3c446fe80c105ba047c37e8f751202060c01242dd816a02b416bcfe9055b0f1472d42a99fe60a7608c824f82663c42125cff104170474788420983564e8a0f9cd452611079e14e846e838706ac02841c187460d5419187e3133d0696988802903cd061ea1d846882a30be41df93390a4605441dc85a083070694028415b9cc205260a481370266387a0a4ce2f027a3aea084c679001a0a6c346869e820f0dcc35a932f2b86189c1654061903620a4431913e800f01140cd82470a422294030871b000e351a06bc0d70059003e2798473049e003c5da8b0d153e0b0c11682d505523122007c473005e319c586810714420b1c0ae86b70c9e003c0a4815b0a6204220adc3e119bd05266308b0d020e11cc0178c67144252d454f41099e6624bc10881b9030d041e186800f841607cc298800f18c2177c8d8400f801e2ed458681f3007e16bc298864f0a66316c083881321fe11cc0178c672bae4ea2083c473005e319c25186be801f2fb40078813161a13cc16b8182801f07cc00784f7161a056c27a80350416074427990ff17da0d944b281490306128c16182d70ee644ac40d810702120ffc104414992ca2c340f9820b001e2fb484484f702b613d401a822d03a2193c27984e30d5a07040a4870707fe100423d847503060d9411682c305ae0ab440d81c304131e5c3788393072e1c2c05a8090829325941b290ff08e6185c12784a305ae121440d810702121e5c1c98397069202d40a493dc8383259458681f30416) (q (ReplayFast.packedGroup 6 0x293c9a1871d097e06fc0ca876714f20a4a049c00d05da0bac9e491f720da08d4563806f044e17fcb27405985da018c02c90870012024c058800b05da0bac51980c1019f0b6453d89e7058e2b52060d0b500733c6c7e58ea5007202f41229343279606547bf4059819e421c00480930162002c17682eb0422088c095931f00c60164b35849d025a07ac04f803911fa1294531405983a2016406f870f00f6030453a8bdb0ba6169c009881b0f4610342fa8ba307b2172c04f932f2af22f24187800f17a9033e00480930162002c17680ce81bf27a402ccfcb20023c6c09381291d4a37fc45182452b7e1c6c3868058819f2dfc59f806305862b7202dc5cb00b6343c8f640c59d6609147ea40c185aa0b0c56940b185d60082049c2eb05da002c049805f2126020c86b80b1023a00e4256802f2b6e2d9a01ccea51f963d3c01c8f1a81634554041908701da30240964093818a049c24b80e280bf06c402f400b80164c7c08c82ed05d601cc70e93f5217901ce7258e5c80bf424cb22875e80170bb417580cf00164f2401090bd1cb9008684380b08017017c03390930016033c17682eb0422020c06a91551d3209840498b0913ba199c0dd802100e60304298854f0d9e2c12060c05f05d60bb4067909300ce020c06a91551d32098404989dd004201cc1f9913080433a641138a0513aa06cc91d8319018201fc08d80a10252008481f80ed1c45030613094f515e9017e06782ed05d63f2c004800b019e030417682eb01ce037c1228ae9048a017c5769177213248e45d6405f8cda12fc0758f7f00be05fc59880ee81d708440bc9377217a202c7a78027028a06ec07691c11de24c0c6bf40e78182091407c800b019e0bac07380eb01e24ddc85e8f4f004e05140cd80ed1de235fc38d871d0e661d9c8e0829703a2000c51940f1848a03e47bf805f032a05fc84380ef1e36228c38e8767052e000c59640eba2ee42647bf805f02fe03bc5978b212b0a113c37740e7819e0bb417580de8017033c06082ed05d6039c07580090016037e21d806300bd002e12280f914ea0bac52e8a5710c21394111812b14b60cdc005828b0006297c691917707ce29647fd8537056e4012005c2c5048a037c7a7819b16ea1d8c38b872f00164fa206fd3771efe065406f40eb8012033c06082ed05d6020c8498e9904c22e3452940e7819e0bb41758fca819f0bb417580e701d60024078908701da008406780ab05723db47878e57054a081c53a40f185d60bb407380eb01e103f652f8ad3058e275a078cecb1dc103ae85e9099279245dc797862081cf030407382450011039e138827305da0bac06488952792210485e82db14be4b4c8438ed281930b4407340c18182032417682711d35030674782eb1d4a002406090871cfa0a9417593870576039e16d8a7481930bac75240c185d63a9473d82ed1e61017e02f8ef0816b3f2c7ff8685200902c615c823d01d9024e73f87f880cb18fc31991251165018e98f80eb01d9017e13a8f7e80bb3f548b7902680af157435140418b960102029c09f03e207e48708355025500961af81d4801300dc7f580091dce009420b84191fce0c1401b8feb00123b9c01284191fce105c0588052804b014c0048ee7004a396c056812f019237f2012c05300be00dc7f580091dce009475180bb00ae046c08e8dfd1fe202d47f490ab078a13447f9405780a6017c01b8feb004a3a8c0048ee71e2204cc7f9805702520f148ad93fa80af014c6fe80b50181014e01b805700ba456c0298e5b00123b9c097820a80bb002401b8feb1dce018c7f38419004a3a8c03280bb01e60114381805d05ee3f92031c0530012018a032c053006e3fac004833d1fce018e1de957e80a700dc7f5805700a63fcc26a8fe900123b9c0d291c51e2101761aa806480a700dc7f580f100ae00dc1e48fe7078a3fa48ad811d006e3fac0048ee70832009475180f30066011478881291bfa018c049807106b23fd4055802300ba1bcc3c5818500a60c9202ec05d023d024e0128ea300123b9c6758065831e0142031c0091dce009475180f31fca0e340f9405780ae00dc7f580091dce009475180bb01e635dc85580db068e0d0c1a5833d0e2a3fa47f28ff51fce1c844db81511eea09d42fd8fc480af00dc7f580091dce009475180bb008a105c20c8fe700ae5024179405780123b9c0128ea3017603cc06d871f0f2a00dc7f584191fce105c208806308ca015c7e295b9032a40ec7ba4057831e015c7fa805d833e0c8a02bc0091dce009475180bb01e617ec1a98fe907920c4c72d8dfd025e22ec125403780ae3fcc0048ee7049e015c7f980371fd204747f884d301a9015e01b8fe900123b9c0128ea3017603cc02b91c50236396c6fe88bb01f9015e78880371fd2002477380251d4602ec0798045025e04c472d8fe100fe0bac1748dfd079203447e280b51fce0674b32403780ae00dc7884057823a046c6fe8057076201741c0835b00a2063c0048ee7004a3a8c0798033238a396cabf80ad0276024c2178fe10e163f9c1748719264a22941048ff480bb35847f8405786b64f9c32893ad22760fda012c25f004a3fa401bc0091dce04cc09782ad1fe5009601b81191e220f640128127024a50ac6fe8fe5075e2d3403b80b5068250a45ee8901024a37f401880091dce011407381310dfa) (ReplayFast.packedGroup 6 0x354041823f002a0a441ef8197254612e40c44291847e0d945d78b0714361a94145cbaf160e0b0450d428184ca09d406a8083002a0a045b08baf01d6286a140d29d0b460034132827501aa020c12a83df0012065c140853b254604143dc87bd0f46454c8b885ef13d615f42cc4281a126097c652419780ce099413a80d5002a065a13ad619009909ce24b84ad009909c6a32803e84cb455401f425d9e323c4c2f68f0a84ab019c622825d04aa020c8aa804d007e28740758b6284bf03ac5af425d805e019c5d84255805e019c5d880670106287425692ff0011093e7a18f550d0a3d6a125c5b72081091e02884b5231900ce079803280df08d41f9800b048e22540378119057a01440d795e2848f0a6402840d9836a4632019c0450066036211ccea504923d3a0e7c4950c19064e0cf81931f2105261d781ce8283371c1238ddc827f052409f814102723862118ce35027a3b02113d3c921c50826b0b8f3f04923f02069ce911d1a080c70a406580ca034c0e3802f0ec244a408d812901da0aec15e840905c618cc06a91930ad6272c816406581a608240e38761023603b415e923b00ca11aa104c0d3038e082408d82bc84173c047c482751fa50826069820905d2046c82442098c56034c11a8633038e046c15d807f07521a7418681fb1a5206bc6e04207844e3fb2069c1c703e24e641038209041609acae58ddf2cae02ec10480d3038e572c7428def023e1c8c15e422382261022104c1c7273207c4103820901a6071c742939903e218f415e8119023a225418b81ce8413034c11182090d45089e75882451fa5088e1ae81c72b963a141fb420b81a607e61059458832b06740ca8f5e83db2c7c5be82891939034e0e380d30c66413415e95cb1d0a379c6ef91c50e4643541eb41739d6a3c147eb84911f1d034e0e395cb273207c46ef817304d6111c2b280d303da4c7c0fc90311e0e04cc79341f9823207b20b9c20b03d9034e0e395cb1bbe4e640f886b70a6205cc223852704d6052c00694db111a034c17f805e82e707b40e395cb273205cc0fc820b8232536a0b9c745038e572c0f893991d0a08240f68cb1048209ac08c9345109605cc0388127191a0fdc1058389066907b60e395cb273207c46ef8209112a09ac22385650ec207b407680091e0e03447ec8f9109223ada0f6c76103e24e646ef81c72b96082444a826b088e07b47428745196207e432680ed00123234068884b04160cd42f684a52306031440e811d0dee46fc2048ebf09c218fc9ce841284172d8437c928d18a908260e3939903e2081e12e82e9209907b66ef82e303d907e611c90de83db566c90141eba8c63014a868c1e83bf128c02641dda2ea319a0e7cb4d007d070e05b80b31c1106ee08284b925ae425c40990ff046106ce6ac88250ed615c43dd82a68363133c81641ab869e158430641a58cea42320cdc2d91755060e0e789f682a312fc84741218c961422024c495225e0ba400586a31ec2436c23440478092011c7c1411f8c5641ba088c2cd0175016e04f805a81e31abc7e340eb85a210fa073c36f0595037e0158120819f17748d840cb8502363a060c0fb2a8d02ee00582ee817307c42ad40b1801a0442049c0af1b6902163438e5680ef042c172405f821e00b202cc327089900e605d80b080170bb401c800d00162d3c02f400b819e016401c809300ee002400580b9018202142508507055d021606082ed0072018c444809300b20bac283808481830bb401c806300b21acc1758127023a099470e8633136902e659f82c513dd02168008d531e06021474e403980ee0164004800b05da0bac01c80c101764f249698625290e046408d811d0172128406f40bb8d7202ec16382c313cd03064f782c715b902e656d82c713d900e602c800b05d600e490c8b64807301dc02c800900160bb417582110162424c5f994bd22aa035401c94cb16c100e608e8127007212742598c0b09f2174c66083df05aa2ce2058c9f116860b0456f407780b2002400582ed05d6020c07380b900ee2b7c0588fcb018209140f58ea51bfe4c7c0938119019502e602c82eb240618cc91a4077a2ee426459d82c3149e0b547e580771efe03b498f819501724d0c75240e780160bac02c91772132002417682410126018c03b8a6505aa2cea058cb4305aa29ba02cc2ed00b200bc058805f024e125a017d5ad005d02c602c90930162435c004800b05da0bac56b8b3b13ea0b6406040df818a383c7ab81dd13b102c604180598162024c175805901be41249299159061a04748c98d5281bf02c404982eb2792002400582ed019e521c06f80c113b253d4092811b0071037e04980090016037c005884115c1037e16389f305c2271a067c00b16c903067e582431e9d02c602c800b05da0bac0588241001210ec1c280779f963bc47bf804501ea065414887630ece1c5c3978d7f1d4a049409381191bfe40044488f4f035601dc0288227066e0fcc37f8ffa81630164004800b05da0bacb3580b1024a049c08c80c113d23bec7e580cba00201de78d80771de235ec0e881331c3a400c05583cb078a008c0f68ffb217a3d3c1c78ab51efd03064fd84bf019e387480190011e360f1c06581df020a2f42058c00b0012016417682eb042202c205dc53515a902c6b3589e91f963bc47528603048a02ec6bf8add15aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2da20b2c2ff016a0b8c33d867d0c66413415c8959022605945518c6b05b605fc25084b904db3de40a98f7a82cb19f41368a8e816b18cc17192030cf619f405a89eb144e273c0bf8b5912b255ea05ac67505c610cc17f867b0cfa02d45848b6f18f62a94163817f16b2256414740b586260da405a816515b10da60b28b108627059452a40b582fe0b6c7bf921b2bd2062c23680b485ff19ec33a867d0cbe18cc1b4837b06260b8c90182cb086e0bc43248401045610e417f8b59279202ec1b681b912b2418c16d85d702fe3cb47b781d729ed10e633d867d06260dec33a836920c20db221bc67d0c660b8c90182cb0cf60c4c1bd867506d20db4219826d05fd10ce171906d00de248c217c2ed017510b6299877521ee3392215c00b283510a607486372a45107eb16841e884f440c15d82b90b2a073411e89a088433c94782812f1ce90b5e16b846b08421acc33a80bb05361a5c4bd442188d6049409382d70176013c14d86910d2e25ec35a8b9f0826108216bc125024e046416b806b25aa104c2678425884211a2211c00b092a047c53442d780160b34172842305ae01248c542d7802e049c092942b16c2388400b8def169a2fe416b8c03150e113c5d0442385ca049c28344219bf60e8c816441d839e462a20cc1f1169a253c50644179d8e04f471d4415ac060132207c35f00a10cfe1018e7284bb270469a85ed04ba0cfc71c81311b750cfe09d81351d89097669a89c10bda0cfc12e41dd8046009c34d40038006077207ec00301f900e60018038880b000c8ba440380062272200c0032165057e001815e87ff000c7e843fd80063baa1f6c00320b10fae0018cb887c3000c53843d78006265a1eac0031bc10f4e00187ac879f000c53d43cb80063e921e4c00309e10f1e0018edc877f000c50741f5800607d20f5c00303d50ee60018af0875f000c51943a5800630321d1c00323250e6e00193548733000c4d243978006353a1c9c00312510e3e0019190871b000c472438980062e221bfc00316850df60018b7a86f7000c5b8437580062ac21b6c003154d0dae0018c1a86d3000c640436780062ef21b1c00319350d860018bc686bb000c6364359800632521a9c00318cd0d2e0018a9c8683000c5bf433b800632aa19cc00314dd0cd60018b94865f000c63a432b80062e42192c003159d0c8e0018cc88633000c5694313800631f2184c00319050c160018cc485ff000c63f42fb8006307a17bc003193d0bce0018ade85e3000c58942ef80062c72175c003165d0b7600184b085af000c60b42d3800628e2165c00314590afe0018a3c856f000c52242af8006323a156c003157d0aa60018cac854f000c63142a580062d9214ec00318a10a560018c5e8527000c62c4291800630b2140c003161509d60018a1e84e7000c5d942718006197211bc0b32335025604a910306f60afc1be837f043b08f401640cb833e1e02048cf23205a04dc739407580ea02b438480908133026458680cb0cfa208c04c8b0d099a032e0018b0b0d522c2456b866715ca026458684f115fa03a4065804d01aa11ac72f84bd09963bf4839930726f10266584809915ad08261048e8083d3115c10e41d5a57206320aac1270232126204dc467009e014404d81e902aa07547cf4155885218fc7cf81af01760554172859521c907a631f862908ce013c028867902c23e7c0128ecc813707a4215842908ce013c33c817b1f3e02ec24a809b021e208c172409b879e51cc1fb809b06e907a6214863f0c52119c0278679238a07a4411823684cb40b43b89022819f1774a7e80cf04ab0b4c07541ab8176002c14f8d570356014211fc67701bd08de17280ba828703fc0a141bd837a2442116c4a1020a12e42c788132c1a184c30a9299090106f60ae85b10c9e06f4160822d0ede1db42cd873f0eae413c643874d171e09441a2819d1195066e51a89fd1452060e35680ca82cb0b1c004415b8cca192411684a88207172c04f812d0016014c99b8de7076a0d54028816902d64ffa075c35d00a1032e11782d107f615fc14683fb2a6d0076305815b003a38da061c133026e3892052ce551fa604f476f40678cce2f5a017c763052d007e33b852c802b04746f44003a2aa00fc017801f002a1b4c0338255094e029434a80c3104e463c3d080cb00062b948088f5d0a623d1495c8a75052a2eb2065c015167621a4b00804c818712fc95995e0814b095400a802f094e007c2d483df04aa00543308067097e44fc41487a30b0214ec0b28183014a2eac0cd90d0803f00bc00a8255094e4ebc00f80cb04aa030c00a40cb84aa005400f800304e21984065913f10521e8c9bf853b16be02968d080a50099032e25f8014803f09c400a800d04aa198407584ad23421b242c585a30206032c25984bb0716124c11b8405003e2eea065c661227e2eac0658828820700549d786d30d2a0952075d3af175e09c400a8103002a09541b2823f014a13bc5d580cb8f462b12041c0f30829005606580eb002a020c84989f484bf285c0078a3a81d7020c0658265002a03541398bb5144203ac5b3419786f217e2065c27504ca005412a8067010603548498197275e532c06582cd05d61e142988281142e097c5d5428189c60a044d9896315c50a06140891101d62b5a140c9dd139a4a8c082822d14e5065e140826504ea) (ReplayFast.packedGroup 6 0xc4408981530811051e07d80db0e2a1e2c1858343028d03063ea92d10181064e3138e84826353bc05540e585be0b6c4eb40d780123f347ec8df7140e3d0a065c64d15c9021e79281311e0901160598c10805f0064011c01f0175006616b800b003e008c002846b003200043598017009219d45b080450dc211a4038835f06b60d441dc91dd005e3e7c34e8d6718f2190c043920106de16741e8869900fe096c4a7819a810f021c096807f2a4a0e8c54c8b070117396406982451caa3da41018f96810f132c16e404588d6350c000403788d61a0c000c2d708d6006400280230016007c01b8001025227241d881fb083a3e7c9fc81b10746011404f828a800300dc00580d108d61a0400282d7003e0ec4234833706be0d5c75580011f9e3f647878df7033e17b42b9400181a2070c0ce8039048a03e414b87630eca1c5c8a3800127d100e60688e7d1c0215cc6e3402fa3ba062a002c46b0d0200e4839811b05ae002c00f850301a200dc04180b303b6021c73d8ee11d0e0914002802e810f034401b80830a06021c7b6874f238a395a043c60305ea3a3c3a791c51c2d020e6f28dc71ba612446fb4039a0e6047408d802305ae002c012846b00320ec4234841d06ae37ec9bb81f1006e2d3420c803916462f72027cbad05d60b0415b402385c6011c027808700464d14055811b023a044c0418424810f27240c2404f809e47140558087057a007c23583b908d1013e171804701de0b5c005801f0106013c0b98036810703bc17182d7003e133c131811306220de4235846902524d1440a808b0772035a027cf991d263b647d18f5f032a09146af40478966088c2094019803e006483a401f803e0d6c028804f2475007e0f3801f08d501162678413180d007e041800b01a2079c16b840f05d21a0414f8051135e0cdc1ab8eab0326007c022804700fe494c0e1838500e640147358ea5213a3fe407985190195011607780d10c1a20bc02280e51d063a2413c8a6483270144194921a81070ba491b81e7002e0ba48bb840f0016183423689af01060396077921b16c220bc5618a811545020e237833708da00dc00b917700160344306807f24a64fdc94481c303261fd48be80e4808b01cc7fd90051d4a011404141e785420034005840f05d200dc1b481e721b61ca412c41e78912496c90d81e684b3002c068860d1af63fec8028e6b04b202dc1a4819f01cb2d8477880450016034407283d311be37fa1e9c11b00fe38721b4c0d1001a183486d83691af63fec8028e6b04b202dc1a4819f16c222044428ef101ca46e21b4c00d070a1adc92d906d046a22bc21a91c528e50a86150829f24750a862c482a0857f0f4c1b482be881f06d4207441587fe0352037c06f0016248c92e906d02320ba444a4239847200221d4c00d00163d840c383a88803154c35141a58a9206921dfc29b01750ee631e835f023d0da61b483be87073c0c81681331e450da61e984a314610c961dc84a3094a2c5a0d8c413036104864ed89e513d627140908a168643523c026423187060d4a061ce6f018608c204ec5cb23ea02740164313897e1d2a114ccdb2305077e2bd8825058618648b2905683130c843fb404b86260844894818900961274188841506d50626025849d06220c4c1089129031210541b141898096128c153404b8626084402583250656174c16d8c4522520dac1ef818906c6456417181de831344a41b583df097208a4171904901fe0624219422987be077e163832280970c4c108912903be2c243268013102643fc81b836904522a245aa8bfb05b657d460e82e3188a412425c80ff2846012a114c31303be2c240098813206e0da487f8819231e1d84200801105c636dc6229049279208a407f810f005a2a6c219942301be30ac64988c116f110ce1b295a288030c4c0ef8b090026204c81b8369103a1bdc62294c722a10da68ac8c45059a0b8c45f8c6484d74e6413541df862647dc1668d270422482c03284b318ca17441b486db06562d7c41291292a9e192c37a8b5503be58321b4c211062601948fb82cd0422482c2598c6527722094622910929b603fc894954f1e4208cc0264313943a0a3c10b8a9a85ff0b1400442c7897e49da147c00b01a1089e8fb9403044d059607482891dc102d68df82bd025a0734050407381de3bc2008c0d500e602d4008867502ca115c5b1416585c619f4920863305723ffc77f813b238a39b205ac0730cfa005c5b0867505c610cc55680ba80e7004433d86750cfa18c431982e3209a4f2415c9241031a167c0e68113021600b403980b5023a21340b241e7a38a20ba0b2c3c71f36409a091c4a1009902d6556881503cd004633e8633016a00446db8a2480230b8c05a867b0cea19f4359801117ba0cbc5b58c4518e22a8416d817f0e8631cc2ee84330b7a0dbc58785a1058e25647b740118c660b8c15c81130cf641344ac858d037216dc05a86750cfa1acc1978b6b188a31c45508c690d5205fc16d8365094622ac7bc8f6f222231cc09181db0022080205ac2ff0cf619d433e865f0c660b8c90180b502ca27ac5158a271452273c29b85a711da1d1c0bf916d1156203426b90a482cb19d4171867b0cfa18cc0b28b6f18f6413455289592b31059633d867d184e0bfc32280b505c619f4319816514ce2db42e982170a6e0ae487c81130942)) (q (ReplayFast.packedGroup 6 0xa441a583fb096621d433982a484bb130408283fb0cca08bc0c180e905a205f43ad87a504f907f61538c45009a00445d8822d153507b614a828b00a1065e265819682b30bb40ac4197aa4a04743598823001618c4249859f083e065c1dc40cf8016033a0f0c3b70d7d031e063812c832b129406a413988360652043c0871e363bc40999002810f021c09c89bb1e35068607d81f2832b12cca3081a0827f277c1d08a2e811b0974212401d827e0072023c3c30581006e0e3801b29b641b4aa7810f05d204642b3401b8036071c209811b04d1006e18681e10036023402381130622102424e84b30026207437b803f01aa00441ef84d92b523e4a023c30d00360edc0f08011011a09ac0238bfd03da0c840088b7d1032463c3d090112a8a14c464b8ab305b615d4a794047832a03fc186801b076e0784046826b002207ac009881b1032204c3cb87a121fe29b40fe8d3f166a41ac4d383f90966011c1f18847195107f65ab8bdd05124044aa28b36832b0c3400d83b7011a09ac22d800b268a169c008948f09460d9440d8813103a43fc37b80d100ca12cc23f861b032a56842674195802245b40ca85d31a2a07f428e9151195109ae0088c64811b0234005804b01a1023600d845b011a0b348ac87af0f19023600d83b708b6140441286f52c1a1274188832080370784008830d00360a4c15181eb05ee0bec19d8365060e16a41ef830905920c8c1828335202220343cb87a3072a069c046821103e209ac88d432380221dd43f987a120220cd2164c01105f60cec17b8307061214c429b92b906090a8e186803f01aa0c3400d82a320920e6407f8403104a44244d3804c85470c3400d83a3059a0f7c14ec5d1058d0a4e008832306c60dac62285d106ca127c27787a30096103200dc0112b76044c8ac84090c5618cc16684b301aa0a4c191836b065616a41ef866d0096006a149c353007e140441487a32c724dfc14e85310a6e171489e829283c30a045848011061a0a8c0e8800905921ddc386846103c2169c584801102260c44204849d096632ec58641e18b4e0c94857881b10261e5c87f90370a022c7c57d81e1164a0d940058395134e2cac06844618022210457082db14bd116e186803e88af3e54903445183ae076c53b85c1027a3722227ce01041d11266ef81f114c23b22223c33b09720bda220c1af1a1110fe80181351ce9042651f80d08077042401d92728753198436c8827104a1e8437a83a9054a49ec4f543a9a022294c3f08b0480770ea401d406f80de00ea21ec5e709fd108e211803a819f033c01d41ab835600ea21dc6350075065e0cb803a82b3056401d41cf839e00ea084c10900750126024803a8443088401d417782ee00ea21cc605007509a6134803a886f290c01d44358bce4352215c42b007510ce2ac803a884f46c401d4425a06600ea20fc59300751076805803a88334c2c01d4413a95a00ea1fac3f50075103e7b0803a87ef179c1fb43f38bce37ba1eac5e70f810f362f38d28875b0eb401d43b9ac6e00ea1cec51b00750da6af1803a86bf125401d4351a17600ea1a4d3bb00750d0e2f38ef28663417c01d4329879a00ea18cd57700750c2ea7e803a85d724bc01d42e3a8ae00ea16bc5e7133d0b162f393308583179c1ce42b78b2200ea150d0cb00750a5e3b4803a852b154401d428b8a9e00ea137c5df007509b62ee803a84c716fc01d424b8b7200ea11dc3f3007508762f38564841f183401d41e3809a288401f827509461bea063c0c72be2038a007cac1001e2aca072c0e513d506ee196844c836706cc25f80d48367004454f419586322b4455b8ac9151a169c32285cf0a6e08a20b6c23b0439059e174802f0d3d054e25081ba81630b640d9407b86ca176436d8825221211fc30d8617049501062f18040800f03d4003405f891a02c201dc295007601ec15180d516c245f42278a98807700ec14a807b0942035201dc16700762ebc0f182e316c24f2454c82db02da315499994a500be054c4df91431ff9017e9e494a5084e0cc402f416d96c20b6c288817f031a09b201dc03b18c1059e01d8c6100f6130425c8bcd04de31ca08ac4c30f92584201dcb61022a0a54583864d05be01ec06a88eb10de1cc45d7803b0b6a0c3450d411596c219b416f807b09860a5406a92b309421f3492c8827104a2ebc07f918f0dea08d49a282bd237e51a454c91610b2a286c626927b0c2a48fc1ee95171852230462a410b8b86059c20f405f8216017a03dc07b022a450c2358c2926462d8203dc07b032a013203dc07b29da013203dcb6100f6013408a829518522ebc63080d50ce608bc47584e9160e209c412918f0dea3df491e8a1b041e05b49308a98841f30a463084c5052a1aa45c98c4d09c647e46c0849d07f2083c9fc4115809a2d8408a829501aa318427484bf104a1bd40ca8baf163208bc6428b0704c62e4c8c1803b26ae083e07f820f1531098e14d8258822b035414a8115175e132454c94ed04c603fc4419499160e0f543614263852a317408a8baf153203543e79171103e48bcac3803a822b1324171811484b71aec1c542598cf2194c34f8ed50b11091606c80eb0b39077e16c81de84070a0c2298cd283f70a6ca3081551aa9004600882e32469079e0d8800883870b0413941b181aa4cac20a82c51e89066e44a82e4832b) (q (ReplayFast.packedGroup 6 0x12c012816f00e211c406a802100ba049c0948df90e7a117c22e80b303b621143f34025803a002c068800500360ba411a8063112a04c4093802480534d1487d9415046a091492e400f800a0074174889b268a003c8ed801b001600440148433006e049c09480d11e52002446b89dd028215cc78782431e1100de44d801b00d60a5c016c0d1074600247ea8f5703ae090c09082748053001400e82e91136003c9a291db0a6212cc00d800b01ca004400480d100960f24014806b0f0e00841d48f8d1eae075c523402981a204a446b89eb13ba288443289cc801f003c077802f003a0ba444d80050036002c016803701a20024025824f03ae27ac2f98289049231bc74d8029015500de107823b00a100b6007801d268a0ba400581b7031a00b41b4820f057a18cc1de8348805b03bc017801d05d2226c002801b00160344004804b049e075c4f585f302ca2842007c01d05d24d14005800f03aa06da007c037005a014400782bd0c7e08f40768058801f001400e82e900a20cdc0059345030a2e6401b80d5005a006c35b858d0b2a0734158836902c2003c044817b04e20d341aa8ddb01a20c3c22688db2056012c050931f00fa117c6df8e0311ae08da01bc005003a0ba444d802d0036002c3198443057a04c41b4800901a231bc025824f048617ca016c01d05d24d14002800b137e1fd4218802d036e567c0c6402d803a0ba444d9345000a006c00586b700a20614207835706b6002474180d11d12003c15e862b0a1a25ec700849118de01fc06b400f8b1a0ac40b0850b04e1001600e8005268a0ba4007811f057a071c7cf80110d46000497186b70cf2359c0ba800b08ce01440db92b912b1003e002801d05d2003c11a945901b205c41ee8247299a00bc02b400f805a0014007801d05d2108c005806508120044021931f008e00bc01b863d0261011e35b86790ad61a4c4bd4043825a034403f8021012100de80380ef084100b6002800f003a0ba4211800b00ca10249a280e50022049c094819b01a243ec24e85530a620b7401686530abe170c1f8400f800a003c82d801d000a0ba4211801d000a4d1401b82e9005e18f415e81c721f6003c89980ab0b2a0044077806b093a122c8ed800b01a2011c2008042808f085c7b289eb01d204fc1f04043801214c4072801101fa04a425588d7079a20444e84037801e001493f806a801f001400884cf07ba00741748011099e00149a291db0f0e14c400580e5001e127416e812908460964894914501a200b646b89eb04be0f5c7ca95f4801f007400884cf0cf2001435b800f11e6119c3499433049a25ec1af8589025a06bc03f804700160344002884929a200964368021878e085c1cd400f8022001400e82e90016039431e82bd08461adc2c685950112133c33c869f0c7a51846b384b30a62003c98f8125029a4c5c1d1886c801f071c60580d1016a003c1ec8acd0f51003e2cf858d2bbe1672002c01d05d2004408c819b001e01dc087802d0236471484382b50566002c35b823f031a00843518f9f000a119c0c380511ace0ddc196856d036e0c5c073844b02e90086007801d002201dc087802d047e063403482e90232066c08d8113210e0ad4159800b0d6e112401084cf0cf205ec47480948043003c00e82e9002204640cd90fb0236047408990870566002c35b8021027200dc04d88e8804329dc4f5839b0415003e08c800f039600741748011033600ac84380ff0016044c08e811b03e200840028467030e009412c8043013643f2021c0330412253c4f0825f138a09d408a89e280670f1c1d1839b0b0e03741a840218802233a007c01d05d2051401591c5210e1a04005814b023a046c00780210226002c1e383a3225203741cd402181a200cc0108df51caa3da43a78fc08067373c0568ee48043067407a80211d1a0bd47b94021867e0602007c11b023a044c00e82e90022066c8e290870d02002c1af82a1083a1a8c1dc8f9f1bb20014208867904b243f420c83a3004200cca1980a5001e010c7da400f8116003c92182068087294c72c80d301f20bd46e78f0103b61552019cdaf1516010c72c808b01a6023403680331b9e02b6712874f1d9d02366f58e4f1dae02b40194043811a37ac7278ed71d2203cc021408d9b8a01b410d91b90ea21dfc6958ee880433edc7c58e711fde1d3c706401d8016023400e80e50226047408c811b2792516405d829f044e05bc0ec8020812b05ec0dd408d885e039400e801b023637fc068800903b6044c08e80218736400200ed25b2206412400886b704fe0ae415d816d047a16540558021003a023404a84cf06ee0cb42fb81c1018d0236824800b01ca04a492d82b905761634881862b04fe05b409d82f9278a053c0ec89eb024e371405580211a6a36e400e863301be0ddc1de90c3005e27040468daf0f66388c1a3879f1cf2257482988050126080209dc27f01560aec2cf859507a20aec2ca859f04fe02ac15c863f02da0c0409d83d5022104ee1cf83d08223056405d40e58222002c166801100420f4c147800904fe089c05580e503b604ea149c399088d05060a08df6851737cc107413b9b7a04ec6e9427d85c20b7c19c426b9a2e034410b89ea84072de4615850516a905f6339817d0c86060a0bec3fb020a350c2599237059a08bc0be875b0f4a489410188ac84d3) (ReplayFast.packedGroup 6 0xa92007c0d5002e0084003819700160a5c16e804921b611ac0088123204e40047a281b105a2003c1014021800e09b41d64017800e002c14b803f0b66436c0cb804900220b742358123059a005c04c90271e8a52c47cd4017800e065c005829705ba012486d846b0022048c00b81e7204d005e0678007800e0022007c0d5082a0bf40a98f44800f0044003800f21b6005c15588230c621c9411281fd00b240a2007c007001e132c05d9423002e45dc14c818b246e03540fe800d00221acc01087f100b23bfc7ff8f8704f20b54532402194ea3d145d68f8702fe2cea007c6e10dbe002c265800700221acc2668017055603bc0fe80d501a2016477f80332056407c29885eb07be00fc1b78021204e017403181d703b63d540078e0a80c70f8403389ea80bb0c7423e83430439008624e9337004100ce2668017000e03bc1558011099607f402c8eff0016034436f83c51cda00cc644812f00420e8c4448f1f1bae0272019d02719120b741d38127023a37e2003c06500d601b400385e509962264292834f0589001e036805d00ca01ac24e8069007e16a40088033000e179426588990a4a018c18d834f01321a2c09582c3103607c453a916d0f464ddc2e985ef0a6254ec5d685370ce22d02036c05d00ca01ac03f80a3093a01a401f85a9002200cc00386b306f2179426591ab076e1a2c06a809910360b0c86487a314ea174c11485f50a6208440f893772a762eb41f4853714c22d040dc80c9229101ae283806480d31acc1b984ab0bca132c12d40658022019486d805d04e60134148806903fa097419c815b05e501a61c786d3002200dc04f8675246e018c134864302cd019686d806503fa01a403582c3009a08b452a817d149d01ae0268011174a004406584a10022583459d89b30c8101a603281fd246e0b3486d801700220e5c0348bb917822ba453a8b3f07f619340f28673011e2eb40d2840117960a0c214406985862c3c58b817d15b9019686d80d500ca0b0c34080110131019634085a70022019402684a103c220740f480111749019625e84b9176d018e8d5800b1bbd017602e80110f7d01760088281038609d202cc0d5082a3d1417e822d1f35015e9bd82748097194ca6c404783220aba021c6330c7e123c24c403ba05204a4093811d1c223ad40d08f24806f0d4c019c0d50066436c00b803701de132c1488415097a3bf401cc0e9054900dea768033809a436c01984c109720cba019d0db007e00cc197837b06ce08bc01b82cf037e062201bd0db06da00ce01f85a900660dfc1a091a70f721ef48b8861d067100ce01f836504e60b4433980e904ba060c1538a83051900b61d18232805709bc1af842680030efc01d835f00024732012c02b03b9003e1d58080800f001c265800f276d001e0038196801f132c6cd400781aa0f7c01f4005803a002c174800f004a0344004802d210e471408d811908a2001473a8fd71c223c1475a8f59015e001a002c02d022600740058025000a006c016811b001e471400480d1210e1144174889b023200442aa811d07360822016c01d0012002c0688025001e001400d82e900221024016803300fe00dc0eb8f591e1204dc7214037800a006c0078011003a0ba40128409005a00cc094807f07360242019c00b01a2235c75f80292b1d00b6012931f001e049c1c180050036102400580d1024a235c1cd4025801e088c012931f001e001400d800b0232049c016823500de04c4061802101a100b60128119024e4c7c00780050036002c01680d100420e0a016c02502324d14002801b21f6002c0214025801e088c00e82e90022066c00780050036002c012849d023a4d1487d81291d7e0a4c1db8043005206cc1358108805312e40264025803a002400580d105d200440cd9377001e001400d80250052421c8e2811b02e6020c0ed89eb0366021409e8f648053006c068812d00fe02440108328804b0024012812d016a01fc11e809101da07d40b98f650266105a012d087023605cc04181db0aaa0afc062400f800a006c00e82e90016004435b800f056a421c8e2811b0226047408c819b004a10dc175824b00524ddc9c58b9901a2002404181db00ea0afc7394029803600b2012c01d05d2004400781190336044c267811d000a006c08d91c5210e0ad407f800b01ca1adc00480d10096009446b802900e200cc1ec83c307760fdc2d085c3063e285c10e853b0fbe447c4f24033899e034446b802103c60a2c0a4836f07663c7421e402981a2235c02883270052212498b81e2805303ac1ad835500660172012c0d1099e4ddc28187870b2e0094014805101d60d6c010805c80530f0c1dd85a1077a055c03881af07ee0e042e180e71d5600a46e38e071c0a210c6e940298166076c04b8a170e1614ec36b8b27117a4072012c0d1004a06bc7448e031d06113c3a784911cad00960688051064e212498b8021206a078a007c01d001e4ddc9a2800500360ba400580110a06009403584ab024e066c87d8038804b0074174800b001e4ddc28180d1268a001400d8011005200dc01c8043004a05bc03883f7051607d410b82be808701bc21d824b02e900e600482e90016049c094819b02de05d40388039049610ea01cc0d107ee236c70180391e2e3a9a01bc01d000a006c007802926ee0ba40058503001203449a28381052e)))) (q (q (ReplayFast.packedGroup 6 0x463c41487a3003e0a6c1418013007e4dfc298802d05de0d74afd92b906b205fc1ba402d81aa22fc01f83df10561bdc25f95d305d2137401280728027001400984c308e60f3c06a88bf0ae220943dd876b00620414058802d054a0054535839a8063001400982728053002c06e4013802611cc04480d509421bec07f8005012a03bc0434013898600a495488250dea20a486484ed007e007c06a87cd09421bec009960d01fe00c45728b3b2106005c19989f7112e2eb2018c01f07ba0c349a28ad713ba568444b8b04805300a40028a7480531f3406a4027802a00fa011c2ef04ee0d8200fc01f004e0f140148127023a04a400280d5012a02d40118f1b1bfe3ffc7528ffb01f60f7c0f94027801603440148127023a04a40028009003e025405a80230176387478d8dff1ffe3a946bd80ed01821fc401381ad047100a6002801f0062131c06a80290246000a014c00900621044014838101aa002c068803720420a2c1f283e7291a409c01d825311de403439b9018807706bc0d481b51eae3e340808fd4806f002c0688029003e0fbc1de83c527ce014480c80551ce6409c0c780af067a00dc791886d026a4c7c8008eb305d207dc7ea40378016034408d81191c1e3acc07d8092806300a400f84b3005e02241888031204e035420a8f45014a077c16c86c51cbe010c0d84031803e0224188802f005212cc00580d1002a035400481b1006e00c4615885316c500de00480c300b900c633095e528a2209c2f687a1214a1012014c01f006e00a4018808906f2035401f83df20420f14a27811b10d900a601b80d5007e0f7c00f84110052408416b83cd077a0fcc806902f2032409c08d81251e463acc05e8146806f035401f83df0b52007c259800b01a200dc20895d3005202648108da31c1e13741de83c5079a0f5405987c7203239cc817900d033e17a41c3889f0f621e440ff81d3043100de00580d101aa00fc1ef801f005e02241bc94550062408470790271e060f141fb83cd01ee39cc19b902f033e024a018c01f000a035401f84b3094a00dc063803e805312cc263803f01aa129424f80a11e42579441487a326fe433c29892b906b1007e06a801f00523844018902d007600f40148031205a007c70883810016046400480d1008a076c385871900a641cc7564053802a574c1cd403d806200a400f955d007a40b400a800b01a240b4708839b03b6002201ed02d1c22035401dc03f07be0e4481183d5201d00c600f80291c2200c406a849d00a600bc814805f0702047405284151e4a17442d3831300c230ac3d1803b08aa11642c085f512aa067c01e405f80a600a400f811d01aa00fc1ef9023005e40a40058127086a0f3441f4053823a007c014805305ba01c402f800b291a301a038c3811c2240a408e8f2500be408c0d081271d69017e792838108220e7c807873720360f0421f842100164c7c1748ebe80a71274255803f2ba616a400f80291c2200c46d58da701aa00bc81480a5082a174403083130f4601e4615937f081a33b422a8459033e25540ed82368053035425e84bf0052574c02c40298052035200fc0d5003e12e4094811b2aba013200fc01f0252046c816955d0745007e1c08005003e025405d401f82363c940928eb5017a04a406a82e9003e10fc8148265078203ec16b901b267e403a01ec0b31a4900960128015007e065424e905d007300e4148402587460056012830d012a027c01e9403093a01c4012830d043e014c0b581a300be038c0c9812d002a12cc89a81c9022e03fc6ef81af0b96379c1da8cef0a560c0c0ab9087016a028c82e80c9016a025c6f681ef01561af403280330c5e0172064c5d10db620a4412882b0b361bd439380c915d6115c58182c31755032615290670521028e24e831880bf172c04f8de7062a0ed201ec49d007a172c04f800b00a2379c18783b4807b027c012800b00790096012849d0746010e04f85cb038a017c070804280bf172c04f8c910016014499b8de71a1d016e14d81631112010e02d805302d20142012c49d01460094064810d0086016c64880508087010c06a954f00bd032624e80a300860354aa7812d013e017a051c04301aa1274070905d06f2046409281552aba102c00584b3020e0e7401f80a3018f0fb41ef950128a1017e01f80a307fa12940af404380020de424e905d00860354aa7829b002e0dc4259802f02320554081935f007e028c1d285310191010e24e80250716031c14d90710d42555c319804311de094c02f40c987be27a456640c7804a0e2c263802e800f001c1024001800e0002062c0070335030e00382308007001c00140b5800e0e12056c0070c4102ae00383ea814b001c7c940a3800e0f2a050c00703d5027600383ae8137001c8804099800e0e4a04bc00716cd025600382e48123001c564408f800e2efa046c0071629022e0038bd88113001c2674085800e2dca041c00717910206003890e80ff001c485407d800e0d4a03bc007149501d60038a3a80db001c517406b800e216a034c00717a9019e0038ac080cb001c5864063800e314a02ec007176901660038c2e8093001c62d4033800e2a7a010cf9f003e511a00bc445080e15740284011800e0a4c08294ce801f1294a50922e800f436c0078007032e012402680d500160ffc1488297007e469c3db87a7115a) (ReplayFast.packedGroup 5 0x9600f829b01aa004c04280ef011208340544023807e007c00a829b02c6001c00980232b420162011c01501aa004c011842d0091005600a8024800f001c00ac01501a9001e012800703f2007a003c411005e001c2d3801f004a035435f881321fe206c3d18819002e0a6c009802d005200fc1ef91a7004e008c02e8097009a138c0c880f10d6a01241fc867704ae535a014c0070b4e007c01286bf10361e8c40c801700520f64013812700b500b600385a7003e009406a86bf10361e8c40c829b02c6004c10890bd005a00fc01483d90bea174c019402d8026007c20681a70ba6173c298907f012100a6009932f0136008c02e809709c603c2013c01f0536169c009826120e2055caab85310ea617bc2e98066804b169c009800500ca017404b8d950065001e3258013000e008e009801f002e018a00ac4a5004d004e00985d101aa0094014802f002a007c1b98023005a321406681fb13b900b601185d101aa0094014802f003e00b48b388250dea00541b982e713ee3e140fd8ae4802b029c00a402d85ce2e9401682d9002900b65d280cd142100a601f80a701aa0f7c01184a505390096ae9801380260132011c013009a035413e85d1005a0054011803e802b005499783d9058d008e0168023005e035413e88bf10561c9c37b88290f4600a425f801f07be4dfc298935f06f2137424e802502861262016c01f004600bc01492e701aa09f445f88290f4609d4657834a8047001400f8013005a574401185a50b560abc16990b7080e0142011c02d2ba2035413e88bf10521e8c01480130ba200c41ec80230be2084401c803b05a6027c2e59135006e55e466b8ddf038a07241ac8889134100ee06a827d117e20a43d18023005a57440098caf06e900e6011802d2ba2004c95c8359006f0dd43f0837c8047035401883d9005a574413e88bf10561bdc01484bf0026174400f853125720d6429982af00965554229802305a6005426d4023897e008c444810b093a136a018c013005a574406a827d117e20ac37b88290f4600a425f801f159a14c495c835903220abc025845309bd00b600f802901aa09f445f88290f4600fc9bf853107be12fc00995d307462d2422992b90096011c1ac402984fa00a4208866b01aa22fc413918f003e0a6c1418039054a4b0c1404029805a00c400982d300520dd2018c02d01aa22fc41487a3003e0a6c2e88031007e1034ae982cb042e0db2018c0d5117e20943b582e72ba20bc402b8366805b004c018837d06f65744016403181aa22fc413918f003e0a6c14180130cda00c42b1932f06ea0bbc1ae95fb02f205fc88d8358806319b406a88bf104e)) (q (ReplayFast.packedGroup 4 0xb740bb849b276a12cc0ec80b913d64a4404e400d800e003435180110442001404a4011800e002c006820f07621a8a006c00706bd000e001800d002a0014152828100fa19b4115827300220d2a00ac00d0099000e003800100de000a006c007001a005403e828100de101200ac001050100360028007001a1a0406a807d097e002c00a83cf002e0e341bf95dd22e206f44168b5f1a920cc41c4401780fa0f3c06a84bf0cda005c3b6882726f64ab453a401780fa0f3c00b8007231e1d5c115807d0cda0f3c06a84bf03a209040a88d490b9a10ac00c827b02f20a840278b8f0551006600380d500fa05442e6842b097e0f3c6a4866d255a1d5c3be822b0d021aac1418287050a0064156864f02ba34648bf904f04a20d1405f8545277a036a00cc00703a2090402781ab05c6574c00c400d802a001406a807d097e0f3c0068017904a1dac9bd8272802b09d4003802b04ea001c35a82630036001c06a807d097e0f3c00580952006044421b400d80fa4acc0064013978a28dc4e98aae801b01f4967832a80030004003c007002601f2003c0070026007c0028095077e02740044007803e0054003802300b6049c00f805b0956005c14d8889001a004ca2c80c504c241c46488267015a18e4319863f008200940768589003e536441983270881) (q (ReplayFast.packedGroup 3 0x36003800b084e0c2c1ec825509ba1d740f04009800e0014005826f097212f425f800d00120b0c00984270616013412a95d30119004e03a95d300d90046002800301aa004417f800c8023000c17f800703a20014001800b052e00fc2d980d5094a09bc0008a750022029cb08807b197620ac00986f72ba6079c26d4011800e03441098215094a022c040807f245e003c40c881d07b20f6c3d086f7041e10e426d853103da01a422f8bad19be139c29e9400801b12e425e84bf0106574c0474001800e003414f80010016000c06a835f00420ba402881cf077200741aa83f5016a0adc01f8f95094a16cc800811d0252) (ReplayFast.packedGroup 2 0x380010016000c06a826f052e00fc25285b3000a03440088009001a003c1ec80b707b6083c21c853103da285c3a98ce5006a0664409881d206e1bdc26d801300ee01ac22f90528027455c50c400f894a003c26e89ff00ee1f143e182d90dea40dc8c186110db1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34533 : (runProg 6 (evenMask 217) (s34533,get4 s34533 0) p34533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h64 h78 h80 h87 h91 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u16 := (R u80 Z758 80)
  have u76 := (R u96 (R u80 (R u78 Z796 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z798 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z800 78) 80) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34533 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3840,(R (R Z7793 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z1134,Z5114,Z1134,Z1134⟩,⟨(R u57 Z2102 57),(R Z5688 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2901,Z6857,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z207 65),(R Z4237 u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1367,(R Z5250 u87 87),Z1367,Z1367⟩,⟨Z2318,Z5814,Z2318,Z2318⟩,⟨Z3052,Z7091,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z612 15),Z4404,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1706,(R (R (R Z5375 u42 42) u106 106) u112 112),Z1706,Z1706⟩,⟨Z2600,Z6154,Z2600,Z2600⟩,⟨Z3353,Z7287,Z3353,Z3353⟩⟩,⟨⟨Z938,Z4634,Z938,Z938⟩,⟨Z1924,(R (R Z5493 u91 91) u112 112),Z1924,Z1924⟩,⟨(R u53 Z2732 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3621,(R (R Z7611 u64 64) u128 128),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R (R Z7839 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1221,(R (R Z5156 u42 42) u106 106),Z1221,Z1221⟩,⟨Z2210,(R (R Z5753 u42 42) u106 106),Z2210,Z2210⟩,⟨(R u57 Z2929 57),Z6911,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z277 u72 72),(R (R Z4275 u42 42) u106 106),(R Z277 u72 72),(R Z277 u72 72)⟩,⟨(R (R Z1444 u76 76) u91 91),(R (R Z5278 u87 87) u112 112),(R (R Z1444 u76 76) u91 91),(R (R Z1444 u76 76) u91 91)⟩,⟨Z2351,(R Z5838 u112 112),Z2351,Z2351⟩,⟨Z3102,(R Z7135 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z685 78),(R Z4488 u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1788 u39 39),(R Z5398 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2646,(R (R Z6230 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3422,Z7392,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z990 4),Z4686,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1962,Z5528,Z1962,Z1962⟩,⟨(R u117 Z2752 117),Z6694,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3696,(R Z7648 u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z88,Z4143,Z88,Z88⟩,⟨Z1288,Z5181,Z1288,Z1288⟩,⟨Z2233,(R (R (R Z5769 u42 42) u106 106) u112 112),Z2233,Z2233⟩,⟨(R u121 Z2945 121),(R Z6949 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4314 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1505,(R Z5302 u87 87),Z1505,Z1505⟩,⟨(R u15 Z2414 15),Z5866,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3180 u64 64),Z7184,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),(R (R (R Z4563 u42 42) u106 106) u112 112),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1831 4),(R Z5428 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2683,(R (R Z6398 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3534,Z7520,Z3534,Z3534⟩⟩,⟨⟨(R u53 Z1041 53),Z4730,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2010 103),(R Z5559 u112 112),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2784 117),Z6736,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3756,(R Z7693 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4191 u87 87),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1335 u94 94),(R (R Z5208 u87 87) u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2264 u42 42),(R (R Z5785 u42 42) u106 106),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3000 57),Z7006,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4360 u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u15 Z1573 15),(R Z5326 u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6074,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3257,(R (R Z7247 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z888,(R (R Z4585 u42 42) u106 106),Z888,Z888⟩,⟨Z1871,(R (R (R Z5469 u42 42) u91 91) u106 106),Z1871,Z1871⟩,⟨Z2709,Z6498,Z2709,Z2709⟩,⟨Z3579,Z7576,Z3579,Z3579⟩⟩,⟨⟨Z1099,Z5080,Z1099,Z1099⟩,⟨Z2045,(R (R (R Z5665 u42 42) u106 106) u112 112),Z2045,Z2045⟩,⟨(R u117 Z2843 117),Z6809,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3799,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R (R Z7802 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z1147,Z5132,Z1147,Z1147⟩,⟨(R u121 Z2125 121),Z5694,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,(R (R Z6873 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z214 65),(R Z4242 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1398,(R Z5255 u87 87),Z1398,Z1398⟩,⟨Z2322,(R Z5822 u112 112),Z2322,Z2322⟩,⟨(R Z3074 u64 64),Z7098,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z619,Z4414,Z619,Z619⟩,⟨(R Z1734 u42 42),(R (R Z5379 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2608,Z6170,Z2608,Z2608⟩,⟨Z3373,(R (R Z7319 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z967 u91 91),Z4642,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1933,(R Z5501 u91 91),Z1933,Z1933⟩,⟨(R u117 Z2738 117),Z6646,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3641,Z7627,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R (R Z7847 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1235,Z5161,Z1235,Z1235⟩,⟨Z2216,(R (R Z5757 u42 42) u106 106),Z2216,Z2216⟩,⟨(R u121 Z2933 121),Z6915,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z304 u39 39),Z4284,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1470,(R (R Z5285 u87 87) u112 112),Z1470,Z1470⟩,⟨Z2382,(R Z5846 u112 112),Z2382,Z2382⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7150,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z4506,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u103 Z1797 103),Z5404,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2661,Z6250,Z2661,Z2661⟩,⟨Z3477,Z7490,Z3477,Z3477⟩⟩,⟨⟨(R u68 Z1006 68),Z4694,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,(R (R (R Z5544 u42 42) u106 106) u112 112),Z1966,Z1966⟩,⟨(R u53 Z2756 53),(R (R Z6706 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3722,(R (R Z7659 u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4166,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1305,Z5189,Z1305,Z1305⟩,⟨Z2237,(R (R (R Z5773 u42 42) u106 106) u112 112),Z2237,Z2237⟩,⟨(R u57 Z2950 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4332 u42 42) u91 91) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5306 u87 87),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2439,Z5872,Z2439,Z2439⟩,⟨(R Z3205 u128 128),Z7202,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z833,(R (R Z4568 u42 42) u106 106),Z833,Z833⟩,⟨(R u4 Z1837 4),(R Z5445 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2694,Z6430,Z2694,Z2694⟩,⟨Z3540,(R Z7527 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u117 Z1059 117),(R Z5059 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2021 103),Z5565,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2788 117),Z6750,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3762,Z7703,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4198 u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1339 u94 94),(R (R Z5214 u87 87) u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5789 u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u57 Z3010 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4366 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5333 u112 112),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6090,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3261 u128 128),Z7259,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z901,Z4592,Z901,Z901⟩,⟨(R u53 Z1888 53),(R Z5473 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2715,(R Z6538 u94 94),Z2715,Z2715⟩,⟨Z3589,Z7584,Z3589,Z3589⟩⟩,⟨⟨Z1108,(R Z5090 u91 91),Z1108,Z1108⟩,⟨(R Z2052 u39 39),(R (R Z5669 u42 42) u106 106),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2866,Z6821,Z2866,Z2866⟩,⟨Z3806,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R (R Z7817 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1182,(R (R Z5148 u42 42) u106 106),Z1182,Z1182⟩,⟨Z2189,Z5698,Z2189,Z2189⟩,⟨(R u57 Z2914 57),(R (R Z6882 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4250 u87 87),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1415 u32 32),(R (R (R Z5269 u42 42) u87 87) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2336,Z5827,Z2336,Z2336⟩,⟨Z3088,Z7114,Z3088,Z3088⟩⟩,⟨⟨(R u78 Z634 78),Z4420,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1760 u106 106),Z5385,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,Z6190,Z2613,Z2613⟩,⟨Z3380,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z973 4),(R Z4658 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1942,(R Z5506 u91 91),Z1942,Z1942⟩,⟨(R u117 Z2743 117),Z6666,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3649,(R (R Z7632 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3935 u42 42) u106 106),(R (R Z7852 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1253 57),(R Z5165 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2221,(R (R (R Z5761 u42 42) u106 106) u112 112),Z2221,Z2221⟩,⟨(R u121 Z2937 121),Z6926,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4294,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1484,(R Z5290 u87 87),Z1484,Z1484⟩,⟨(R (R Z2395 u106 106) u112 112),Z5858,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7167,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4554 u42 42) u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1805,Z5411,Z1805,Z1805⟩,⟨Z2666,Z6278,Z2666,Z2666⟩,⟨Z3491,Z7501,Z3491,Z3491⟩⟩,⟨⟨(R u68 Z1013 68),Z4704,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,(R (R Z5548 u42 42) u106 106),Z1973,Z1973⟩,⟨(R u53 Z2760 53),Z6717,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3732,(R (R Z7677 u64 64) u128 128),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4174,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1313,(R Z5194 u87 87),Z1313,Z1313⟩,⟨Z2241,(R (R Z5777 u42 42) u106 106),Z2241,Z2241⟩,⟨(R u121 Z2973 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4342 u91 91) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u15 Z1565 15),(R Z5311 u87 87),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2455,Z6030,Z2455,Z2455⟩,⟨(R Z3209 u94 94),Z7224,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4576 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),(R Z5449 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2699,(R Z6454 u94 94),Z2699,Z2699⟩,⟨Z3547,(R (R Z7551 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z1076,(R Z5068 u87 87),Z1076,Z1076⟩,⟨(R u103 Z2026 103),(R Z5571 u112 112),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2808 53),Z6761,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3778,(R (R Z7726 u64 64) u128 128),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4218 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1346,(R (R Z5221 u87 87) u91 91),Z1346,Z1346⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5797 u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u57 Z3014 57),Z7032,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4382 u42 42) u106 106),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u1 Z1663 1),Z5355,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6102,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3321,(R (R Z7264 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z913,Z4608,Z913,Z913⟩,⟨(R u117 Z1903 117),(R Z5479 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),(R Z6554 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3595,(R Z7589 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R Z1123 u94 94),(R Z5100 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2059 103),Z5676,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2881 u64 64),(R (R Z6828 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3827,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R (R Z7829 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z1203 u32 32),(R (R Z5152 u42 42) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,Z5704,Z2198,Z2198⟩,⟨(R u57 Z2922 57),Z6901,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z262 78),Z4258,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1431 96),(R (R (R Z5273 u42 42) u87 87) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2346,Z5834,Z2346,Z2346⟩,⟨Z3098,Z7124,Z3098,Z3098⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R (R Z4476 u42 42) u106 106),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R Z1764 u106 106),Z5392,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2623,Z6214,Z2623,Z2623⟩,⟨Z3415,Z7368,Z3415,Z3415⟩⟩,⟨⟨(R u4 Z982 4),Z4674,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1950,Z5523,Z1950,Z1950⟩,⟨(R u117 Z2748 117),Z6682,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3677,Z7640,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4130 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1271 121),Z5170,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,(R (R Z5765 u42 42) u106 106),Z2225,Z2225⟩,⟨(R u121 Z2941 121),Z6930,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,Z4306,Z387,Z387⟩,⟨(R Z1496 u94 94),(R Z5298 u87 87),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u15 Z2405 15),Z5862,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3158,Z7176,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4559 u42 42) u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1822 4),(R Z5419 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2673,(R Z6362 u94 94),Z2673,Z2673⟩,⟨Z3503,(R Z7512 u94 94),Z3503,Z3503⟩⟩,⟨⟨Z1023,Z4716,Z1023,Z1023⟩,⟨(R u103 Z2004 103),(R Z5552 u112 112),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2780 117),Z6722,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3738,(R (R Z7684 u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4186,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1328,(R Z5203 u87 87),Z1328,Z1328⟩,⟨Z2249,(R (R Z5781 u42 42) u106 106),Z2249,Z2249⟩,⟨(R u121 Z2979 121),(R Z6997 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4352 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u15 Z1569 15),(R Z5318 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2475 u64 64),Z6050,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R Z3234 u64 64),Z7235,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z871,(R (R Z4581 u42 42) u106 106),Z871,Z871⟩,⟨(R u68 Z1860 68),(R (R (R Z5464 u42 42) u91 91) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2704,Z6478,Z2704,Z2704⟩,⟨Z3568,(R (R Z7565 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨Z1088,(R Z5073 u91 91),Z1088,Z1088⟩,⟨Z2030,Z5585,Z2030,Z2030⟩,⟨(R u53 Z2821 53),Z6795,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3786,(R (R Z7732 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4226 u87 87) u112 112),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1358,(R Z5231 u87 87),Z1358,Z1358⟩,⟨Z2304,Z5807,Z2304,Z2304⟩,⟨(R u121 Z3028 121),Z7044,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4394 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),Z5361,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,Z6126,Z2581,Z2581⟩,⟨Z3339,(R (R Z7277 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z917,Z4626,Z917,Z917⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5485 u91 91),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2726 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3603,Z7601,Z3603,Z3603⟩⟩,⟨⟨(R Z1127 u94 94),Z5107,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z5683,Z2083,Z2083⟩,⟨Z2891,(R Z6839 u94 94),Z2891,Z2891⟩,⟨Z3833,(R (R Z7781 u64 64) u128 128),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R (R Z7795 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1135,(R (R Z5128 u42 42) u106 106),Z1135,Z1135⟩,⟨(R Z2105 u42 42),(R Z5689 u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2904,Z6861,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z208 65),(R Z4238 u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1394,(R (R Z5251 u87 87) u112 112),Z1394,Z1394⟩,⟨Z2319,Z5816,Z2319,Z2319⟩,⟨Z3068,Z7093,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z614 15),Z4406,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1712,(R (R Z5376 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2601,Z6162,Z2601,Z2601⟩,⟨Z3355,(R (R Z7289 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z942,Z4636,Z942,Z942⟩,⟨Z1925,(R Z5494 u91 91),Z1925,Z1925⟩,⟨(R u53 Z2735 53),Z6634,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3633,(R (R Z7617 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R (R Z7841 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u96 Z1223 96),Z5157,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2212,(R (R (R Z5754 u42 42) u106 106) u112 112),Z2212,Z2212⟩,⟨(R u121 Z2930 121),Z6912,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z281,(R (R Z4276 u42 42) u106 106),Z281,Z281⟩,⟨Z1447,(R Z5281 u87 87),Z1447,Z1447⟩,⟨Z2356,(R Z5839 u112 112),Z2356,Z2356⟩,⟨(R Z3103 u128 128),(R (R (R Z7136 u64 64) u94 94) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u78 Z687 78),Z4494,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1789,(R Z5401 u112 112),Z1789,Z1789⟩,⟨Z2649,(R (R Z6232 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3424,(R (R Z7394 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z999 68),Z4688,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,Z5531,Z1963,Z1963⟩,⟨Z2753,(R (R Z6697 u64 64) u128 128),Z2753,Z2753⟩,⟨Z3706,(R Z7649 u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4150 u42 42) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1299,Z5182,Z1299,Z1299⟩,⟨Z2234,(R (R (R Z5770 u42 42) u106 106) u112 112),Z2234,Z2234⟩,⟨Z2946,(R (R Z6958 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z405 1),(R Z4322 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1507,(R Z5303 u87 87),Z1507,Z1507⟩,⟨(R u15 Z2417 15),Z5867,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3181 u64 64),Z7185,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R (R (R Z4564 u42 42) u106 106) u112 112),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨(R u4 Z1833 4),(R Z5429 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2684,(R (R Z6400 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3536,(R (R Z7521 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u53 Z1043 53),Z4732,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2011 103),Z5560,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2785 117),(R Z6738 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3758,(R Z7695 u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4192 u87 87),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1336 u94 94),(R (R Z5210 u87 87) u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2266 u42 42),(R (R Z5786 u42 42) u106 106),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3001 57),Z7007,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4362 u91 91),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u96 Z1583 96),Z5328,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6078,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3258 u128 128),(R Z7248 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z895,(R (R Z4586 u42 42) u106 106),Z895,Z895⟩,⟨(R u53 Z1877 53),(R (R (R Z5470 u42 42) u91 91) u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2710,Z6518,Z2710,Z2710⟩,⟨Z3582,(R (R Z7577 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨Z1100,(R Z5081 u112 112),Z1100,Z1100⟩,⟨Z2046,(R (R Z5666 u42 42) u106 106),Z2046,Z2046⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6810,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,⟨Z3801,(R Z7746 u94 94),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R (R Z7807 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z1151,Z5133,Z1151,Z1151⟩,⟨(R u121 Z2126 121),Z5695,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2909 u128 128),(R (R Z6877 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z225,(R Z4244 u87 87),Z225,Z225⟩,⟨Z1403,(R Z5256 u87 87),Z1403,Z1403⟩,⟨Z2323,Z5823,Z2323,Z2323⟩,⟨(R Z3075 u64 64),Z7099,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4417,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1736 u42 42),(R (R Z5380 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2609,Z6178,Z2609,Z2609⟩,⟨Z3375,Z7334,Z3375,Z3375⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z4644,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1935,(R Z5502 u91 91),Z1935,Z1935⟩,⟨(R u117 Z2740 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3642,Z7628,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R (R Z7848 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),Z5162,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,(R (R Z5758 u42 42) u106 106),Z2217,Z2217⟩,⟨(R u121 Z2934 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z328 u72 72) u79 79) u87 87),(R Z4286 u112 112),(R (R (R Z328 u72 72) u79 79) u87 87),(R (R (R Z328 u72 72) u79 79) u87 87)⟩,⟨Z1471,(R Z5286 u87 87),Z1471,Z1471⟩,⟨(R u78 Z2383 78),(R Z5852 u112 112),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7151 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4508,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1799,Z5407,Z1799,Z1799⟩,⟨Z2662,(R Z6254 u94 94),Z2662,Z2662⟩,⟨Z3483,(R Z7491 u94 94),Z3483,Z3483⟩⟩,⟨⟨(R u68 Z1008 68),Z4696,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1970,(R (R Z5545 u42 42) u106 106),Z1970,Z1970⟩,⟨(R u53 Z2757 53),(R (R Z6707 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3726,(R (R Z7666 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4168,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1310,Z5191,Z1310,Z1310⟩,⟨Z2238,(R (R Z5774 u42 42) u106 106),Z2238,Z2238⟩,⟨(R u57 Z2951 57),(R Z6972 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4334 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5308 u87 87),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u103 Z2441 103),(R Z5990 u94 94),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7217 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4570 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),(R Z5446 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2695,Z6434,Z2695,Z2695⟩,⟨Z3543,(R Z7528 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u117 Z1067 117),(R Z5061 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2023 103),(R Z5566 u112 112),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2789 117),Z6751,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3763,(R (R Z7704 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4208 u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1340 u94 94),(R (R (R Z5215 u87 87) u91 91) u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5792,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u57 Z3011 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z517,(R Z4368 u91 91),Z517,Z517⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5336,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6094,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3263,Z7260,Z3263,Z3263⟩⟩,⟨⟨Z903,(R Z4596 u112 112),Z903,Z903⟩,⟨(R u53 Z1891 53),(R (R Z5474 u91 91) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2716,(R Z6542 u94 94),Z2716,Z2716⟩,⟨Z3591,Z7586,Z3591,Z3591⟩⟩,⟨⟨Z1114,(R (R (R Z5092 u42 42) u91 91) u106 106),Z1114,Z1114⟩,⟨(R Z2053 u39 39),(R (R Z5670 u42 42) u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2875,Z6825,Z2875,Z2875⟩,⟨Z3809,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,Z7825,(R u65 Z21 65)⟩,⟨Z1183,(R (R Z5149 u42 42) u106 106),Z1183,Z1183⟩,⟨Z2191,Z5699,Z2191,Z2191⟩,⟨(R u57 Z2917 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4252 u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1417 u32 32),(R (R (R (R Z5270 u42 42) u87 87) u106 106) u112 112),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2342,Z5829,Z2342,Z2342⟩,⟨Z3092,Z7115,Z3092,Z3092⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4473 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1761,Z5388,Z1761,Z1761⟩,⟨Z2618,(R Z6194 u94 94),Z2618,Z2618⟩,⟨Z3382,Z7364,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z976 4),(R Z4660 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1945,(R Z5507 u91 91),Z1945,Z1945⟩,⟨(R u117 Z2744 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3651,(R Z7633 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4122 u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u57 Z1254 57),Z5167,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2222,(R (R Z5762 u42 42) u106 106),Z2222,Z2222⟩,⟨(R u121 Z2938 121),Z6927,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4296,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1485,(R Z5291 u87 87),Z1485,Z1485⟩,⟨Z2401,Z5859,Z2401,Z2401⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7169 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4556 u42 42) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u103 Z1808 103),Z5413,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2667,(R (R Z6290 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3493,Z7509,Z3493,Z3493⟩⟩,⟨⟨(R u68 Z1015 68),Z4706,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1974,(R (R Z5549 u42 42) u106 106),Z1974,Z1974⟩,⟨(R u53 Z2761 53),Z6718,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3733,(R (R Z7681 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4178,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1316,(R (R (R Z5198 u42 42) u87 87) u106 106),Z1316,Z1316⟩,⟨Z2242,(R (R Z5778 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u121 Z2974 121),Z6983,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4344 u91 91) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1566,(R Z5312 u87 87),Z1566,Z1566⟩,⟨Z2456,Z6034,Z2456,Z2456⟩,⟨Z3211,(R (R Z7226 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4578 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),(R Z5450 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2700,Z6466,Z2700,Z2700⟩,⟨Z3550,Z7558,Z3550,Z3550⟩⟩,⟨⟨Z1079,(R Z5069 u87 87),Z1079,Z1079⟩,⟨(R u103 Z2027 103),Z5574,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2810 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3780,Z7727,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u76 76),(R Z4220 u87 87),(R (R (R u68 Z174 68) u72 72) u76 76),(R (R (R u68 Z174 68) u72 72) u76 76)⟩,⟨Z1347,(R Z5223 u87 87),Z1347,Z1347⟩,⟨Z2295,(R Z5798 u112 112),Z2295,Z2295⟩,⟨(R u57 Z3015 57),(R (R Z7033 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4384 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u1 Z1666 1),(R Z5356 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6114,Z2560,Z2560⟩,⟨Z3323,Z7268,Z3323,Z3323⟩⟩,⟨⟨Z914,Z4614,Z914,Z914⟩,⟨(R u117 Z1905 117),(R Z5480 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2722 53),(R Z6562 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3596,(R Z7593 u94 94),Z3596,Z3596⟩⟩,⟨⟨(R Z1124 u94 94),(R Z5101 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2062 103),Z5678,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2882,Z6831,Z2882,Z2882⟩,⟨Z3828,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R (R Z7831 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z1207 u32 32),(R (R Z5153 u42 42) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2204,Z5705,Z2204,Z2204⟩,⟨(R u57 Z2926 57),Z6904,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4266,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1433 96),(R (R (R Z5274 u42 42) u87 87) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2347,Z5835,Z2347,Z2347⟩,⟨(R Z3099 u128 128),(R (R Z7127 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4482,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1765,Z5393,Z1765,Z1765⟩,⟨Z2634,Z6218,Z2634,Z2634⟩,⟨Z3417,(R (R Z7369 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z984 4),Z4678,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1952,Z5524,Z1952,Z1952⟩,⟨(R u117 Z2749 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3690,Z7641,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4134,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1279 121),Z5171,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,(R (R Z5766 u42 42) u106 106),Z2226,Z2226⟩,⟨(R u121 Z2942 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4308,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1497 u94 94),(R Z5299 u87 87),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2407,Z5863,Z2407,Z2407⟩,⟨Z3177,Z7179,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4560 u42 42) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1825 4),(R (R (R Z5421 u42 42) u91 91) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,Z6366,Z2677,Z2677⟩,⟨Z3527,Z7513,Z3527,Z3527⟩⟩,⟨⟨(R u53 Z1027 53),Z4720,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2005 103),Z5553,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2781 117),Z6727,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3739,(R (R Z7686 u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4187,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1329,(R Z5204 u87 87),Z1329,Z1329⟩,⟨Z2252,(R (R Z5782 u42 42) u106 106),Z2252,Z2252⟩,⟨(R u121 Z2981 121),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4354 u91 91),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u15 Z1570 15),(R Z5319 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6054,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R (R Z7237 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z873,(R (R Z4582 u42 42) u106 106),Z873,Z873⟩,⟨(R u68 Z1862 68),(R (R (R Z5465 u42 42) u91 91) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2705,(R (R Z6490 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3574,(R (R Z7566 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z1090,Z5076,Z1090,Z1090⟩,⟨Z2041,Z5586,Z2041,Z2041⟩,⟨(R u117 Z2833 117),Z6803,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3787,(R Z7733 u94 94),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4228 u87 87) u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1363,(R Z5233 u87 87),Z1363,Z1363⟩,⟨Z2308,Z5808,Z2308,Z2308⟩,⟨(R u121 Z3036 121),(R (R Z7052 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4398,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),Z5362,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R Z6130 u94 94),Z2582,Z2582⟩,⟨Z3341,(R (R Z7282 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z926,Z4628,Z926,Z926⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5486 u91 91),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2728 53),(R (R Z6600 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3604,Z7602,Z3604,Z3604⟩⟩,⟨⟨(R Z1128 u94 94),(R Z5108 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),Z5684,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2892,(R Z6845 u94 94),Z2892,Z2892⟩,⟨Z3835,(R (R Z7786 u64 64) u128 128),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R (R Z7796 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z1137,Z5130,Z1137,Z1137⟩,⟨(R u121 Z2121 121),(R Z5692 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2906 u128 128),(R (R Z6862 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4239 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1396,(R Z5252 u87 87),Z1396,Z1396⟩,⟨Z2320,(R Z5817 u112 112),Z2320,Z2320⟩,⟨Z3072,(R (R Z7094 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z615 15),Z4408,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1718,(R (R Z5377 u42 42) u106 106),Z1718,Z1718⟩,⟨Z2602,(R (R Z6166 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3357,(R (R Z7291 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z4638,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1929,(R Z5498 u91 91),Z1929,Z1929⟩,⟨(R u53 Z2736 53),Z6638,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3635,(R (R Z7622 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,Z7843,(R u65 Z30 65)⟩,⟨(R u96 Z1226 96),(R Z5158 u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2214,(R (R Z5755 u42 42) u106 106),Z2214,Z2214⟩,⟨(R u121 Z2931 121),Z6913,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z289 15),Z4278,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1450,(R Z5282 u87 87),Z1450,Z1450⟩,⟨Z2362,(R Z5842 u112 112),Z2362,Z2362⟩,⟨(R Z3104 u128 128),(R (R Z7144 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4496,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R Z1790 u39 39),(R Z5402 u112 112),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2659,Z6242,Z2659,Z2659⟩,⟨Z3428,(R (R Z7396 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z1002 68),Z4690,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1964,(R (R Z5542 u42 42) u106 106),Z1964,Z1964⟩,⟨(R u53 Z2754 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3718,(R Z7650 u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4151 u42 42) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1300,Z5185,Z1300,Z1300⟩,⟨Z2235,(R (R (R Z5771 u42 42) u106 106) u112 112),Z2235,Z2235⟩,⟨(R u57 Z2947 57),Z6962,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4324 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1509,(R Z5304 u87 87),Z1509,Z1509⟩,⟨(R u15 Z2420 15),Z5868,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3182 u64 64),Z7186,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z811,(R (R Z4566 u42 42) u106 106),Z811,Z811⟩,⟨(R u4 Z1834 4),(R Z5430 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2691,Z6406,Z2691,Z2691⟩,⟨Z3538,(R Z7522 u94 94),Z3538,Z3538⟩⟩,⟨⟨(R u117 Z1056 117),(R Z5057 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2012 103),Z5563,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2786 117),Z6740,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3759,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4194 u87 87) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1337 u94 94),(R (R (R (R Z5212 u42 42) u87 87) u91 91) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2268 u42 42),(R (R Z5787 u42 42) u106 106),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3002 57),(R (R Z7008 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4363 u91 91),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5330 u42 42) u106 106),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6082,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3259 u128 128),(R Z7253 u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z897,(R (R Z4587 u42 42) u106 106),Z897,Z897⟩,⟨(R u53 Z1879 53),(R (R (R Z5471 u42 42) u91 91) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2713,(R (R Z6530 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3585,(R Z7578 u94 94),Z3585,Z3585⟩⟩,⟨⟨Z1101,Z5087,Z1101,Z1101⟩,⟨Z2047,(R (R Z5667 u42 42) u106 106),Z2047,Z2047⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z6817 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,⟨Z3803,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R (R Z7814 u64 64) u128 128),(R u1 Z17 1)⟩,⟨Z1153,Z5134,Z1153,Z1153⟩,⟨(R u121 Z2128 121),Z5696,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2910 u128 128),Z6879,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z228,(R Z4246 u87 87),Z228,Z228⟩,⟨Z1404,(R Z5257 u87 87),Z1404,Z1404⟩,⟨Z2325,Z5824,Z2325,Z2325⟩,⟨Z3086,Z7103,Z3086,Z3086⟩⟩,⟨⟨(R u78 Z632 78),Z4418,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1744,(R (R Z5381 u42 42) u106 106),Z1744,Z1744⟩,⟨Z2610,Z6182,Z2610,Z2610⟩,⟨Z3376,(R (R Z7342 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z4648,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1937,(R Z5504 u91 91),Z1937,Z1937⟩,⟨(R u117 Z2741 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3644,(R (R Z7629 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R (R Z7850 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u57 Z1242 57),Z5163,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,(R (R Z5759 u42 42) u106 106),Z2219,Z2219⟩,⟨(R u121 Z2935 121),Z6920,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4290,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1472,(R Z5288 u87 87),Z1472,Z1472⟩,⟨(R u78 Z2384 78),Z5855,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7162 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4510,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u103 Z1802 103),Z5408,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2663,Z6258,Z2663,Z2663⟩,⟨Z3488,Z7492,Z3488,Z3488⟩⟩,⟨⟨(R u68 Z1010 68),Z4700,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1971,(R (R Z5546 u42 42) u106 106),Z1971,Z1971⟩,⟨(R u53 Z2758 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3729,Z7669,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4170,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1311,Z5192,Z1311,Z1311⟩,⟨Z2239,(R (R Z5775 u42 42) u106 106),Z2239,Z2239⟩,⟨(R u57 Z2953 57),Z6973,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4336 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z5309 u87 87),Z1553,Z1553⟩,⟨(R u103 Z2444 103),Z5994,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7220,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4572 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R (R Z5447 u91 91) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2697,(R (R Z6446 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3545,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3545,Z3545⟩⟩,⟨⟨(R u117 Z1069 117),(R (R (R Z5063 u42 42) u87 87) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2024 103),(R Z5568 u112 112),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2806,Z6753,Z2806,Z2806⟩,⟨Z3775,(R (R Z7711 u64 64) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4214 u42 42) u87 87) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1343,(R (R Z5216 u87 87) u91 91),Z1343,Z1343⟩,⟨(R (R Z2292 u76 76) u106 106),Z5794,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u57 Z3012 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z4374,(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5339,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6098 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3317,Z7262,Z3317,Z3317⟩⟩,⟨⟨Z908,Z4604,Z908,Z908⟩,⟨(R Z1893 u39 39),(R Z5477 u91 91),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2717,(R Z6546 u94 94),Z2717,Z2717⟩,⟨Z3593,(R (R Z7587 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z1115,(R Z5094 u91 91),Z1115,Z1115⟩,⟨(R Z2055 u39 39),(R (R Z5671 u42 42) u106 106),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2878,Z6826,Z2878,Z2878⟩,⟨Z3823,(R Z7763 u94 94),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R (R Z7826 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1185,(R (R (R Z5150 u42 42) u106 106) u112 112),Z1185,Z1185⟩,⟨Z2194,Z5701,Z2194,Z2194⟩,⟨(R u57 Z2918 57),Z6897,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4254 u91 91),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1419 u32 32),(R (R (R Z5271 u42 42) u87 87) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2344,Z5830,Z2344,Z2344⟩,⟨Z3093,(R (R Z7117 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z645,(R (R Z4474 u42 42) u106 106),Z645,Z645⟩,⟨(R Z1762 u106 106),Z5389,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2620,Z6206,Z2620,Z2620⟩,⟨Z3412,Z7365,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z978 4),(R Z4668 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1948,(R Z5508 u91 91),Z1948,Z1948⟩,⟨(R u117 Z2745 117),Z6674,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3661,Z7635,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4126,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1268 121),Z5168,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,(R (R Z5763 u42 42) u106 106),Z2223,Z2223⟩,⟨(R u121 Z2939 121),Z6928,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4298,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1487,(R (R Z5296 u87 87) u112 112),Z1487,Z1487⟩,⟨Z2402,Z5860,Z2402,Z2402⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7171 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4557 u42 42) u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1815,Z5414,Z1815,Z1815⟩,⟨Z2668,Z6350,Z2668,Z2668⟩,⟨Z3495,Z7510,Z3495,Z3495⟩⟩,⟨⟨(R u68 Z1016 68),Z4708,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1975,(R (R Z5550 u42 42) u106 106),Z1975,Z1975⟩,⟨(R u53 Z2762 53),Z6719,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3735,Z7682,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4182,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1317,(R Z5199 u87 87),Z1317,Z1317⟩,⟨Z2247,(R (R Z5779 u42 42) u106 106),Z2247,Z2247⟩,⟨(R u121 Z2976 121),Z6988,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4346 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u15 Z1567 15),(R Z5313 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2459,Z6038,Z2459,Z2459⟩,⟨(R Z3232 u64 64),Z7229,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z859,(R (R Z4579 u42 42) u106 106),Z859,Z859⟩,⟨(R u68 Z1857 68),(R Z5451 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2701,Z6470,Z2701,Z2701⟩,⟨Z3563,(R (R Z7560 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z1084,(R Z5071 u87 87),Z1084,Z1084⟩,⟨(R u103 Z2028 103),Z5576,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2817 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3783,(R (R Z7729 u64 64) u128 128),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4222 u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1349,(R (R (R Z5225 u42 42) u87 87) u106 106),Z1349,Z1349⟩,⟨Z2296,(R Z5800 u112 112),Z2296,Z2296⟩,⟨(R u121 Z3026 121),(R (R Z7035 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4386,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u1 Z1668 1),Z5357,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2573,Z6118,Z2573,Z2573⟩,⟨Z3331,Z7274,Z3331,Z3331⟩⟩,⟨⟨Z915,Z4616,Z915,Z915⟩,⟨(R u117 Z1907 117),(R Z5482 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3598,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3598,Z3598⟩⟩,⟨⟨Z1125,Z5103,Z1125,Z1125⟩,⟨Z2068,(R Z5680 u112 112),Z2068,Z2068⟩,⟨(R Z2883 u64 64),Z6835,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3829,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R (R Z7832 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z1208 u32 32),(R (R Z5154 u42 42) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2206,Z5706,Z2206,Z2206⟩,⟨(R u57 Z2927 57),Z6905,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z264,Z4268,Z264,Z264⟩,⟨Z1435,(R (R (R Z5275 u42 42) u87 87) u106 106),Z1435,Z1435⟩,⟨Z2348,Z5836,Z2348,Z2348⟩,⟨(R Z3100 u128 128),(R Z7128 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z4484,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1773,Z5395,Z1773,Z1773⟩,⟨Z2635,Z6222,Z2635,Z2635⟩,⟨Z3418,(R (R Z7387 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z987 4),Z4682,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,(R Z5525 u112 112),Z1954,Z1954⟩,⟨(R u117 Z2750 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3691,(R (R Z7642 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4141,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1280 121),(R Z5176 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,(R (R Z5767 u42 42) u106 106),Z2228,Z2228⟩,⟨(R u121 Z2943 121),Z6946,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4310,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1498 u94 94),(R Z5300 u87 87),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u15 Z2408 15),Z5864,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3178,Z7182,Z3178,Z3178⟩⟩,⟨⟨(R u15 Z723 15),(R (R (R Z4561 u42 42) u106 106) u112 112),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1827 4),(R Z5423 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2680,Z6374,Z2680,Z2680⟩,⟨Z3530,Z7514,Z3530,Z3530⟩⟩,⟨⟨(R u53 Z1032 53),Z4722,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2008 103),Z5557,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2782 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3741,(R (R Z7687 u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4188,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1330,(R Z5206 u87 87),Z1330,Z1330⟩,⟨Z2259,(R (R Z5783 u42 42) u106 106),Z2259,Z2259⟩,⟨(R Z2998 u106 106),Z7003,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4356 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1571,(R (R Z5320 u91 91) u112 112),Z1571,Z1571⟩,⟨(R (R Z2478 u16 16) u64 64),Z6058,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3237,(R Z7238 u94 94),Z3237,Z3237⟩⟩,⟨⟨Z882,(R (R Z4583 u42 42) u106 106),Z882,Z882⟩,⟨(R u68 Z1863 68),(R (R (R (R Z5466 u42 42) u91 91) u106 106) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2706,(R (R Z6492 u64 64) u128 128),Z2706,Z2706⟩,⟨Z3575,Z7567,Z3575,Z3575⟩⟩,⟨⟨Z1093,(R (R Z5078 u42 42) u106 106),Z1093,Z1093⟩,⟨Z2042,(R (R Z5663 u42 42) u106 106),Z2042,Z2042⟩,⟨(R u117 Z2834 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3789,(R Z7735 u94 94),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4230 u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1364,(R Z5234 u87 87),Z1364,Z1364⟩,⟨Z2313,Z5809,Z2313,Z2313⟩,⟨(R u121 Z3037 121),(R (R Z7067 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4400,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1694 65),(R (R Z5373 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z6142,Z2585,Z2585⟩,⟨Z3351,Z7284,Z3351,Z3351⟩⟩,⟨⟨Z928,Z4630,Z928,Z928⟩,⟨(R u117 Z1914 117),(R Z5487 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2729 53),Z6602,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3613,Z7603,Z3613,Z3613⟩⟩,⟨⟨Z1130,Z5111,Z1130,Z1130⟩,⟨(R u57 Z2097 57),Z5686,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2895,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2895,Z2895⟩,⟨Z3837,Z7787,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3859,Z7799,(R u1 Z13 1)⟩,⟨Z1146,(R Z5131 u112 112),Z1146,Z1146⟩,⟨(R u121 Z2123 121),Z5693,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2907 u128 128),(R (R Z6868 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4240 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1397,(R Z5254 u87 87),Z1397,Z1397⟩,⟨Z2321,(R Z5821 u112 112),Z2321,Z2321⟩,⟨(R Z3073 u64 64),Z7096,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z618,Z4410,Z618,Z618⟩,⟨Z1724,(R (R Z5378 u42 42) u106 106),Z1724,Z1724⟩,⟨Z2607,(R (R Z6168 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3359,(R (R Z7292 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z966 u87 87),Z4640,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1931,(R Z5500 u91 91),Z1931,Z1931⟩,⟨(R u117 Z2737 117),Z6642,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3637,(R (R Z7626 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R (R Z7845 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R (R Z1231 u72 72) u87 87),Z5160,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2215,(R (R Z5756 u42 42) u106 106),Z2215,Z2215⟩,⟨(R u121 Z2932 121),Z6914,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z295 15),Z4282,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1469,(R Z5283 u87 87),Z1469,Z1469⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z5843 u112 112),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3105,Z7145,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4504,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u103 Z1796 103),Z5403,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2660,Z6246,Z2660,Z2660⟩,⟨Z3465,(R (R Z7397 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u68 Z1004 68),Z4692,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1965,(R (R Z5543 u42 42) u106 106),Z1965,Z1965⟩,⟨(R u53 Z2755 53),(R (R Z6705 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3719,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4152 u42 42) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1302,Z5186,Z1302,Z1302⟩,⟨Z2236,(R (R (R Z5772 u42 42) u106 106) u112 112),Z2236,Z2236⟩,⟨(R u57 Z2948 57),Z6964,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4330 u42 42) u91 91) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1518,(R Z5305 u87 87),Z1518,Z1518⟩,⟨(R u103 Z2438 103),Z5869,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3183,(R (R Z7187 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4567 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),(R (R (R Z5444 u42 42) u91 91) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2693,(R Z6410 u94 94),Z2693,Z2693⟩,⟨Z3539,(R Z7523 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z5058 u87 87) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2018 103),Z5564,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2787 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3761,Z7702,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4196 u87 87) u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1338,(R (R Z5213 u87 87) u91 91),Z1338,Z1338⟩,⟨Z2276,(R (R Z5788 u42 42) u106 106),Z2276,Z2276⟩,⟨(R u57 Z3003 57),(R (R Z7015 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4364 u91 91),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1637 96),Z5332,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6086,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3260 u128 128),(R (R (R Z7256 u64 64) u94 94) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z899,(R (R Z4588 u42 42) u106 106),Z899,Z899⟩,⟨(R u53 Z1881 53),(R (R (R Z5472 u42 42) u91 91) u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2714,(R (R Z6532 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3586,Z7579,Z3586,Z3586⟩⟩,⟨⟨Z1103,(R Z5088 u91 91),Z1103,Z1103⟩,⟨Z2050,(R (R Z5668 u42 42) u106 106),Z2050,Z2050⟩,⟨Z2859,Z6818,Z2859,Z2859⟩,⟨Z3805,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R (R Z7816 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1155,Z5136,Z1155,Z1155⟩,⟨(R Z2131 u106 106),Z5697,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2911 u128 128),(R (R Z6880 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z244,(R Z4248 u87 87),Z244,Z244⟩,⟨Z1410,(R (R (R Z5268 u42 42) u87 87) u106 106),Z1410,Z1410⟩,⟨Z2334,Z5826,Z2334,Z2334⟩,⟨Z3087,(R (R Z7106 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u78 Z633 78),Z4419,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1750,(R Z5383 u112 112),Z1750,Z1750⟩,⟨Z2611,Z6186,Z2611,Z2611⟩,⟨Z3378,(R (R Z7352 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z970,(R Z4656 u112 112),Z970,Z970⟩,⟨Z1939,(R Z5505 u91 91),Z1939,Z1939⟩,⟨(R u117 Z2742 117),Z6654,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3645,(R (R Z7631 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,(R Z3915 u91 91),(R (R Z7851 u64 64) u128 128),Z35⟩,⟨(R u57 Z1248 57),Z5164,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,(R (R Z5760 u42 42) u106 106),Z2220,Z2220⟩,⟨(R u121 Z2936 121),Z6923,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4292,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1473,(R Z5289 u87 87),Z1473,Z1473⟩,⟨(R u78 Z2394 78),Z5856,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7166 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4512,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u103 Z1803 103),Z5410,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2665,Z6270,Z2665,Z2665⟩,⟨Z3489,(R (R Z7500 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z1012 68),Z4702,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1972,(R (R Z5547 u42 42) u106 106),Z1972,Z1972⟩,⟨(R u53 Z2759 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3730,(R (R Z7672 u64 64) u128 128),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4172,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1312,(R (R Z5193 u87 87) u91 91),Z1312,Z1312⟩,⟨Z2240,(R (R Z5776 u42 42) u106 106),Z2240,Z2240⟩,⟨(R u57 Z2955 57),Z6978,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4338 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1564,(R Z5310 u87 87),Z1564,Z1564⟩,⟨(R (R Z2450 u79 79) u112 112),(R (R Z6026 u64 64) u128 128),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7223,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4574 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R Z5448 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2698,(R (R Z6448 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3546,(R (R Z7538 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R Z1070 u87 87),(R Z5064 u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u103 Z2025 103),(R Z5570 u112 112),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2807 53),Z6760,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3776,(R (R Z7722 u64 64) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4216 u42 42) u87 87) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1344,(R (R Z5220 u87 87) u91 91),Z1344,Z1344⟩,⟨(R (R Z2293 u76 76) u112 112),Z5795,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u57 Z3013 57),Z7031,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z4376,(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5353 u42 42) u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6100 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3319,Z7263,Z3319,Z3319⟩⟩,⟨⟨Z911,Z4606,Z911,Z911⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5478 u91 91),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2718,(R Z6550 u94 94),Z2718,Z2718⟩,⟨Z3594,(R Z7588 u94 94),Z3594,Z3594⟩⟩,⟨⟨Z1121,(R (R Z5095 u91 91) u112 112),Z1121,Z1121⟩,⟨(R u103 Z2057 103),Z5674,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2880 u64 64),Z6827,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3826,(R Z7764 u94 94),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,Z7827,(R u65 Z23 65)⟩,⟨Z1186,(R (R Z5151 u42 42) u106 106),Z1186,Z1186⟩,⟨Z2196,Z5703,Z2196,Z2196⟩,⟨(R u57 Z2921 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4256 u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1420 u32 32),(R (R (R Z5272 u42 42) u87 87) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2345,Z5831,Z2345,Z2345⟩,⟨Z3094,Z7119,Z3094,Z3094⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4475 u42 42) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1763 u106 106),(R Z5390 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2621,Z6210,Z2621,Z2621⟩,⟨Z3413,Z7367,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z980 4),(R Z4672 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1949,(R (R Z5522 u42 42) u106 106),Z1949,Z1949⟩,⟨(R u117 Z2747 117),Z6678,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3675,Z7639,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4128,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1270 121),Z5169,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,(R (R Z5764 u42 42) u106 106),Z2224,Z2224⟩,⟨(R u121 Z2940 121),Z6929,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4302,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1495 u94 94),(R (R Z5297 u87 87) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2404,Z5861,Z2404,Z2404⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7172 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4558 u42 42) u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1818,Z5417,Z1818,Z1818⟩,⟨Z2671,Z6358,Z2671,Z2671⟩,⟨Z3498,(R (R Z7511 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z1018,Z4714,Z1018,Z1018⟩,⟨Z1976,Z5551,Z1976,Z1976⟩,⟨(R u53 Z2763 53),(R Z6721 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3737,Z7683,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4184,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1322,(R (R Z5201 u87 87) u112 112),Z1322,Z1322⟩,⟨Z2248,(R (R Z5780 u42 42) u106 106),Z2248,Z2248⟩,⟨(R u121 Z2977 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z436,(R Z4350 u91 91),Z436,Z436⟩,⟨Z1568,(R (R (R Z5317 u42 42) u91 91) u106 106),Z1568,Z1568⟩,⟨Z2465,Z6046,Z2465,Z2465⟩,⟨(R Z3233 u64 64),Z7234,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z864,(R (R Z4580 u42 42) u106 106),Z864,Z864⟩,⟨(R u68 Z1859 68),(R Z5453 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2703,Z6474,Z2703,Z2703⟩,⟨Z3566,(R (R Z7563 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z1087,(R Z5072 u87 87),Z1087,Z1087⟩,⟨(R u103 Z2029 103),Z5583,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2819 53),Z6793,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3784,(R (R Z7731 u64 64) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4224 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1355,(R (R Z5228 u87 87) u112 112),Z1355,Z1355⟩,⟨Z2299,(R Z5801 u112 112),Z2299,Z2299⟩,⟨(R u121 Z3027 121),(R (R Z7036 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4390,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1680,Z5359,Z1680,Z1680⟩,⟨Z2576,Z6122,Z2576,Z2576⟩,⟨Z3337,Z7275,Z3337,Z3337⟩⟩,⟨⟨Z916,(R Z4624 u112 112),Z916,Z916⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5483 u91 91),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2725 53),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3602,Z7597,Z3602,Z3602⟩⟩,⟨⟨(R Z1126 u94 94),(R (R Z5105 u42 42) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2082 u72 72) u112 112),Z5681,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R Z2885 u64 64),(R (R Z6838 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3830,(R (R Z7775 u64 64) u128 128),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R (R Z7836 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u96 Z1219 96),(R (R Z5155 u42 42) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2207,Z5707,Z2207,Z2207⟩,⟨(R u57 Z2928 57),Z6908,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4274 u42 42) u106 106),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u96 Z1438 96),(R (R (R Z5276 u42 42) u87 87) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2350,Z5837,Z2350,Z2350⟩,⟨(R Z3101 u128 128),(R Z7133 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4486 u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1787 u39 39),Z5396,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2639,Z6226,Z2639,Z2639⟩,⟨Z3420,(R (R Z7391 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z989 4),Z4683,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1961,Z5526,Z1961,Z1961⟩,⟨(R u117 Z2751 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3692,(R Z7643 u94 94),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4142,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1282 u91 91),(R Z5177 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2232,(R (R (R Z5768 u42 42) u106 106) u112 112),Z2232,Z2232⟩,⟨(R u121 Z2944 121),Z6947,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4312,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1499,(R Z5301 u87 87),Z1499,Z1499⟩,⟨(R u15 Z2411 15),Z5865,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3179 u64 64),Z7183,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z724 15),(R (R (R Z4562 u42 42) u106 106) u112 112),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1828 4),(R (R Z5424 u91 91) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2681,Z6382,Z2681,Z2681⟩,⟨Z3531,Z7518,Z3531,Z3531⟩⟩,⟨⟨(R u53 Z1038 53),Z4728,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2009 103),Z5558,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2783 117),Z6734,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3746,(R Z7688 u94 94),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4190 u87 87),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1334,(R Z5207 u87 87),Z1334,Z1334⟩,⟨Z2261,(R (R Z5784 u42 42) u106 106),Z2261,Z2261⟩,⟨Z2999,Z7004,Z2999,Z2999⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4358 u91 91),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u15 Z1572 15),(R Z5325 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6062 u94 94),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3256,Z7244,Z3256,Z3256⟩⟩,⟨⟨Z885,(R (R Z4584 u42 42) u106 106),Z885,Z885⟩,⟨(R u68 Z1864 68),(R (R (R Z5467 u42 42) u91 91) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2707,(R Z6494 u94 94),Z2707,Z2707⟩,⟨Z3577,Z7575,Z3577,Z3577⟩⟩,⟨⟨Z1098,Z5079,Z1098,Z1098⟩,⟨Z2044,(R (R Z5664 u42 42) u106 106),Z2044,Z2044⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6808 u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,⟨Z3792,(R Z7739 u94 94),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4236 u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1365,(R (R (R Z5248 u42 42) u87 87) u106 106),Z1365,Z1365⟩,⟨Z2316,Z5812,Z2316,Z2316⟩,⟨(R u121 Z3039 121),Z7086,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z599,Z4402,Z599,Z599⟩,⟨(R u65 Z1700 65),(R (R Z5374 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,Z6150,Z2598,Z2598⟩,⟨Z3352,(R (R Z7286 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z935,Z4632,Z935,Z935⟩,⟨(R u117 Z1917 117),(R (R Z5492 u91 91) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2731 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3620,(R (R Z7604 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨Z1132,Z5112,Z1132,Z1132⟩,⟨(R u57 Z2100 57),(R Z5687 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2897,(R (R Z6855 u64 64) u128 128),Z2897,Z2897⟩,⟨Z3839,(R (R Z7790 u64 64) u128 128),Z3839,Z3839⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34533 ok34533)
