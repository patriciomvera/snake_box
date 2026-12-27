import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s37784 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359023) (lf 90117) (lf 90117)) (node (lf 1035923583082487942) (lf 12482723868) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4765294659) (lf 9298239976024551850036) (lf 4765294659) (lf 4765294659)) (node (lf 15906709669) (lf 6936714444521079078934) (lf 15906709669) (lf 15906709669))) (node (node (lf 1646761) (lf 3359079) (lf 1646761) (lf 1646761)) (node (lf 130304812884133) (lf 98967589650476) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663115) (lf 12751495230) (lf 1663115) (lf 1663115)) (node (lf 130857723052202) (lf 7010510433512864399392) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 792721505079378060) (lf 123154228576284) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16174686353) (lf 126457662455886) (lf 16174686353) (lf 16174686353)) (node (lf 120960776175764) (lf 8117423153333391573004) (lf 120960776175764) (lf 120960776175764)) (node (lf 2023603) (lf 8560118003799113007142) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 1008901982968873006) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 9298194935630231552044) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14765605018) (lf 118756785979406) (lf 14765605018) (lf 14765605018)) (node (lf 140204310388959) (lf 8560280143281303289912) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1335431) (lf 3309881) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 1080958476085461020) (lf 15637749927) (lf 15637749927)) (node (lf 1646789) (lf 1144046255204073526) (lf 1646789) (lf 1646789)) (node (lf 135805324288167) (lf 8191183113528157863958) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743823) (lf 113261375242286) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306960629901) (lf 6936642381429482881036) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484269) (lf 7969840204539308245024) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182836929063844724740) (lf 12482723845) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 131956831289446) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 122055186694156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114800375) (lf 120957419880486) (lf 17114800375) (lf 17114800375))) (node (node (lf 85837127663781805736280076) (lf 112159246352438) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 855786745484361882) (lf 1080959575597170734) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103322218701) (lf 6493974571253223391252) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227913) (lf 990895278289190972) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1351813) (lf 3342661) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 1080962874132037660) (lf 11611234443) (lf 11611234443)) (node (lf 8486430125394151096454) (lf 9298276008120105762874) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 120956346138646) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 136351522422836) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 6936669403027247153164) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175194287) (lf 999887084515360800) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 15435874311) (lf 1677910037) (lf 1677910037)) (node (lf 846777897163571364) (lf 9150368781461153497132) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1108007568553853078) (lf 6789122473134578204686) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775325369) (lf 7305766433879904206896) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2886000675) (lf 963882479369502796) (lf 2886000675) (lf 2886000675)) (node (lf 12685058221) (lf 9371864819434403758126) (lf 12685058221) (lf 12685058221)) (node (lf 140202699579599) (lf 8117360107336654782484) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326223) (lf 122058542137406) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598041) (lf 3178841) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651596) (lf 1080976068271767580) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270279) (lf 9371954909019137376334) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 8560117997202043240474) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 229381) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914795126800) (lf 123157785346106) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 6936723446222775697420) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057856689) (lf 7010609514903689986084) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563877013) (lf 94566925910060) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136297) (lf 8855274919476792344620) (lf 66524279136297) (lf 66524279136297)) (node (lf 136903762043033) (lf 96766553096206) (lf 136903762043033) (lf 136903762043033)) (node (lf 14020088513050138345532) (lf 127555160834096) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12148056227) (lf 1144031962022789206) (lf 12148056227) (lf 12148056227)) (node (lf 12819341489) (lf 1116991671687888948) (lf 12819341489) (lf 12819341489)) (node (lf 12986944728738600452128) (lf 108861583835156) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211553) (lf 14496235600) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3522863) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 15033171996) (lf 3288670247) (lf 3288670247)) (node (lf 13624713411) (lf 1135009369000722486) (lf 13624713411) (lf 13624713411)) (node (lf 15839592612) (lf 7305658333195195957270) (lf 15839592612) (lf 15839592612))) (node (node (lf 1812045835) (lf 3506535) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486564) (lf 113261241024556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 5903597691702104670220) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 792721500716531744) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812127763) (lf 139646903238684) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 139651802185806) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 8560172032700990390284) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 8117414160427787976742) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069837) (lf 1135002772535476270) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124557991190806554) (lf 810743594062610478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555702301) (lf 127552879132686) (lf 53332555702301) (lf 53332555702301)) (node (lf 140204243271870) (lf 855787288662622268) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1597579) (lf 3473723) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 95661135872028) (lf 12416589993) (lf 12416589993)) (node (lf 56630151028807) (lf 8265060181606887161914) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365787996326) (lf 7969840199041750106134) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 131953073193006) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464460) (lf 8559955859918876213260) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523751535) (lf 855771895499833376) (lf 8523751535) (lf 8523751535))) (node (node (lf 810731505810817156) (lf 13691297868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568007182266614972436) (lf 136355548954736) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881943) (lf 7010429358823966933006) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 7305739412282139934768) (lf 17114783959) (lf 17114783959))) (node (node (lf 53328528777233) (lf 123154228576310) (lf 53328528777233) (lf 53328528777233)) (node (lf 68723570860085) (lf 7527109347266800336942) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 7969714097152671875092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490059) (lf 8191327249606954909756) (lf 3490059) (lf 3490059)))) (node (node (node (lf 319495) (lf 3342667) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 126450682740764) (lf 12550758563) (lf 12550758563)) (node (lf 1646665) (lf 9298086866831360507980) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 6936696432321592819738) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43433863553039) (lf 3506557) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651750) (lf 13690830902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978770998051014) (lf 84671790792716) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114718415) (lf 120957017227296) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214797333) (lf 16644104312) (lf 2214797333) (lf 2214797333)) (node (lf 846777897163456660) (lf 7896017206044386557996) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 66526963769417) (lf 90169483231246) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905708208312) (lf 104465416306736) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 11476983971) (lf 1117004866700378188) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 9298086850338686091310) (lf 1564735) (lf 1564735)) (node (lf 53332690051153) (lf 7010591491709087449108) (lf 53332690051153) (lf 53332690051153)) (node (lf 3277077) (lf 13153992772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3342681) (lf 1253511) (lf 1253511)) (node (lf 103915728511147) (lf 1135020364117164060) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638143177) (lf 9372026966613175435342) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 8117414153830718210074) (lf 909387) (lf 909387))) (node (node (lf 2214731789) (lf 94567060045852) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 138550948364346) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192777) (lf 7231916387398939181068) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124990128) (lf 11006509092) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7969822190145161576596) (lf 1008900883457245228) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94300641405253634983526424) (lf 7600977387255553949740) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711885001) (lf 846754800640425998) (lf 16711885001) (lf 16711885001)) (node (lf 16980476092) (lf 103366441533496) (lf 16980476092) (lf 16980476092))) (node (node (lf 6641602578041397330052) (lf 1144037459580928096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819243169) (lf 9297996781644673400884) (lf 12819243169) (lf 12819243169)) (node (lf 123710025179297) (lf 8191345242015231868948) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195173) (lf 1044957166320730192) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 16912449564) (lf 3825541157) (lf 3825541157)) (node (lf 11953832472922519257092) (lf 1135020364117164086) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 6936768487716607623190) (lf 1892455) (lf 1892455))) (node (node (lf 5033287691) (lf 3260777) (lf 5033287691) (lf 5033287691)) (node (lf 8707709976289488437388) (lf 131952938975276) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 639588118269378572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974509) (lf 96767761055776) (lf 1974509) (lf 1974509))) (node (node (lf 10403111059) (lf 11677319175) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 136353804124246) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 108861046964236) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 8117423167627042734118) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129505521685) (lf 918833289090400308) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399648923) (lf 7896017207143898185774) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843421) (lf 5903651739295679725588) (lf 1843421) (lf 1843421)) (node (lf 3162371) (lf 8560145037491505184828) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3244351) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 963865983540641820) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 8265069188806141919290) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 855766397941694486) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 3375481) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155303) (lf 12080037940) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784583) (lf 6124994649384040972300) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927759) (lf 882793493264105504) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256777027746147745798) (lf 14362386518) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973740181) (lf 139654620758136) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068487) (lf 6124994650483552600078) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528305946681) (lf 8560118009296671146032) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1297089471455658000) (lf 136348368306230) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 33538661785629) (lf 9150422825756193669166) (lf 33538661785629) (lf 33538661785629)) (node (lf 1576329145255452750) (lf 6493992585651732906004) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3260685) (lf 127555966140476) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3440975) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 1008908577555300380) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028807) (lf 9371954907919625748556) (lf 7047028807) (lf 7047028807)) (node (lf 16175145161) (lf 7010510430214329516058) (lf 16175145161) (lf 16175145161))) (node (node (lf 96216999387275) (lf 3408255) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 15435874358) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770998018190) (lf 8117288045344570212364) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 91270471270436) (lf 1974385) (lf 1974385))) (node (node (lf 5972959257) (lf 16912539772) (lf 5972959257) (lf 5972959257)) (node (lf 31339772698647) (lf 9371756731943835041836) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900407449987383320) (lf 8191102044336818536462) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1040507) (lf 107763951239216) (lf 1040507) (lf 1040507))) (node (node (lf 29140078338083) (lf 1080977169327194190) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216672815) (lf 9371954891426951331886) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689952801) (lf 101165002326036) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211543) (lf 13288210502) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253509) (lf 3244383) (lf 1253509) (lf 1253509)) (node (lf 103915460059277) (lf 1135030259721961500) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893214411) (lf 9298240003512342544486) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 10335420442) (lf 614443) (lf 614443))) (node (node (lf 5436088337) (lf 98959536390149) (lf 5436088337) (lf 5436088337)) (node (lf 11879702673) (lf 123158993305676) (lf 11879702673) (lf 11879702673)) (node (lf 101553901350691461164236816) (lf 6936804511016068513804) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958563) (lf 6936768496512700645414) (lf 958563) (lf 958563))) (node (node (lf 1270046982567772170) (lf 1135001673023848492) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12416622745) (lf 9150503889449974857772) (lf 12416622745) (lf 12416622745)) (node (lf 9150593986187843141784) (lf 8117423154432903200782) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2089087) (lf 7969885253729721565240) (lf 2089087) (lf 2089087))) (node (node (lf 88858040197222780681601030) (lf 1144046255673950320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12416589985) (lf 8855355988668131672116) (lf 12416589985) (lf 12416589985)) (node (lf 1013431976714764448) (lf 6125012669280108625942) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162407) (lf 122060286967896) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 837764092583575580) (lf 7046897705) (lf 7046897705)) (node (lf 13758931139) (lf 1144037459110920246) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563297027211302) (lf 7305739397988488773654) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 98967723868206) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939107644646129676) (lf 6051198665889813790732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2072813) (lf 8191183119025716002848) (lf 2072813) (lf 2072813))) (node (node (lf 1220629) (lf 442373) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 131956428636256) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 9395896332) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800631) (lf 990883183661285414) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537050976269) (lf 1116991671687872519) (lf 33537050976269) (lf 33537050976269)) (node (lf 855787295844221098) (lf 9371756733043346669614) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 2072797) (lf 693635711844433940) (lf 2072797) (lf 2072797)) (node (lf 3547567) (lf 8117459208518689669180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 303109) (lf 3195205) (lf 303109) (lf 303109)) (node (lf 3959775243) (lf 918833285130780700) (lf 3959775243) (lf 3959775243)) (node (lf 127007486173379) (lf 9298167921729048674362) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642313) (lf 990874387568263190) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552835723) (lf 3473785) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221903) (lf 117659824472116) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465414) (lf 82472767504396) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 7969885240535582031904) (lf 7449731119) (lf 7449731119))) (node (node (lf 963853893275631750) (lf 15033475168) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447589) (lf 7527055302971760164908) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568621101254) (lf 6125012664882062114830) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 13872496543863466033208) (lf 8117414165925346115632) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100813457) (lf 1008908580038639674) (lf 15100813457) (lf 15100813457)) (node (lf 12685107381) (lf 8265060175009817395246) (lf 12685107381) (lf 12685107381)) (node (lf 123710025162959) (lf 747678907372978196) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211535) (lf 12751339582) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335879) (lf 3244369) (lf 335879) (lf 335879)) (node (lf 33538124849165) (lf 1144016568389681180) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973352521) (lf 9372026965513663807564) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803273) (lf 792718202181648410) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927820697673220230) (lf 3539327) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 62125695672361) (lf 17046683702) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192783) (lf 7305649320498383061004) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 7010591500505180471332) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416393367) (lf 17046757502) (lf 12416393367) (lf 12416393367)) (node (lf 93696104703966975552176150) (lf 1144008871808253996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384921) (lf 792711605111881742) (lf 14564384921) (lf 14564384921)) (node (lf 68726792364093) (lf 11811815472) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10773132748219717271556) (lf 1008923973201428566) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114325167) (lf 9372062977818008420398) (lf 17114325167) (lf 17114325167)) (node (lf 53332287299617) (lf 103364025614356) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162395) (lf 8191345269503022563398) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384593) (lf 3408225) (lf 1384593) (lf 1384593)) (node (lf 103915728511117) (lf 1144046255204073500) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198019) (lf 11811971120) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 127553684439066) (lf 1941675) (lf 1941675))) (node (node (lf 11879456911) (lf 9060139036) (lf 11879456911) (lf 11879456911)) (node (lf 132503030833321) (lf 138552156323916) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832836757) (lf 7010609501709550452748) (lf 14832836757) (lf 14832836757)) (node (lf 974899) (lf 96768163708966) (lf 974899) (lf 974899))) (node (node (lf 18143888236565) (lf 837765197128482862) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622809) (lf 9298086849239174463532) (lf 16711622809) (lf 16711622809)) (node (lf 14966939803) (lf 8117459183229922230286) (lf 14966939803) (lf 14966939803)) (node (lf 14093884496544902529086) (lf 12348686392) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 127005338427555) (lf 11543085084) (lf 127005338427555) (lf 127005338427555)) (node (lf 104466222547104) (lf 9298122882434240004148) (lf 104466222547104) (lf 104466222547104)) (node (lf 843875) (lf 6789122477532624715798) (lf 843875) (lf 843875)) (node (lf 3391789) (lf 127558247841886) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 13690830876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5570601027) (lf 9372080995515052818484) (lf 5570601027) (lf 5570601027)) (node (lf 15637979301) (lf 8191093041535610290198) (lf 15637979301) (lf 15637979301))) (node (node (lf 7379454317793767374980) (lf 3408231) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 11543167020) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 122052435230800) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 747685504442744864) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 126452897726492) (lf 1204243) (lf 1204243)) (node (lf 8855234388183685070992) (lf 131955220676686) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14765719700) (lf 104463000387596) (lf 14765719700) (lf 14765719700)) (node (lf 2015410) (lf 101166210285606) (lf 2015410) (lf 2015410))) (node (node (lf 33537051025429) (lf 1080959575597105157) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 9298239971626505338924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14899822746) (lf 8191345238716696985614) (lf 14899822746) (lf 14899822746)) (node (lf 140204310257855) (lf 120958627840056) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 1116987273641295900) (lf 11879653541) (lf 11879653541)) (node (lf 1679557) (lf 1144050653250650166) (lf 1679557) (lf 1679557)) (node (lf 128108608413863) (lf 101165136543766) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 117659421818926) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097464516) (lf 666609716033650700) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906480301) (lf 8117414157129253093408) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182836931263069331460) (lf 12483338298) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33538661720085) (lf 136354877866086) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 127552744914956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 122056931524646) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663780156267462668) (lf 113258757996598) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 1116988373153005614) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 6789122476433113088020) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 999902477678149692) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1613957) (lf 3211591) (lf 1613957) (lf 1613957)) (node (lf 11745452195) (lf 1135006070465789980) (lf 11745452195) (lf 11745452195)) (node (lf 8486466154191170060422) (lf 9372062984415078187066) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257833) (lf 122055857782806) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131404458746023) (lf 138550545711156) (lf 131404458746023) (lf 131404458746023)) (node (lf 131406606491847) (lf 693631313797922828) (lf 131406606491847) (lf 131406606491847)) (node (lf 17114718439) (lf 10738073632) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797335) (lf 15436144742) (lf 2214797335) (lf 2214797335)) (node (lf 846777897163571348) (lf 9371729710346070769708) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1777753) (lf 720654011073822734) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 855780691592855600) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11208532131) (lf 1035940073541779532) (lf 11208532131) (lf 11208532131)) (node (lf 16980091061) (lf 7896134300734210031662) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621446862) (lf 8191147083631627206676) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3178773) (lf 127556100358206) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598057) (lf 3211609) (lf 598057) (lf 598057)) (node (lf 90673421238057828838834188) (lf 1135019264605519900) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 8855473096552094679118) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 101165404979226) (lf 893003) (lf 893003))) (node (node (lf 2214731791) (lf 229383) (lf 2214731791) (lf 2214731791)) (node (lf 11216124826914795094032) (lf 126456320278586) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192781) (lf 7010510422517748121612) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990184) (lf 846766895268331556) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12416458905) (lf 837764097616855084) (lf 12416458905) (lf 12416458905)) (node (lf 66524279136281) (lf 9150422824656682041388) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272265) (lf 8560117990604973473806) (lf 15101272265) (lf 15101272265)) (node (lf 114852565098911132447113276) (lf 7010609525898806263864) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517413531813) (lf 1080987064797626464) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819341473) (lf 1144013269854765108) (lf 12819341473) (lf 12819341473)) (node (lf 12986944727638820388896) (lf 999880487445594132) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244321) (lf 999920069864292432) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3178801) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 15435874332) (lf 3825541159) (lf 3825541159)) (node (lf 13624729795) (lf 1144016568389681206) (lf 13624729795) (lf 13624729795)) (node (lf 129757942939812) (lf 747680006884605974) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 2885787659) (lf 3539303) (lf 2885787659) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 117659287601196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59929625501773) (lf 6124958620587021942796) (lf 59929625501773) (lf 59929625501773)) (node (lf 8389501005) (lf 7969786161343779700768) (lf 8389501005) (lf 8389501005))) (node (node (lf 10134659219) (lf 11543814188) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 123159664394326) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721043) (lf 107761535320076) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023543) (lf 8191201136722760400934) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569883) (lf 1144009971790233646) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559987) (lf 6862999539014284247086) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725987057693) (lf 5903633724897170210836) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204243140798) (lf 7969849227131725791292) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1335443) (lf 3506491) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 837765192095219740) (lf 15637815465) (lf 15637815465)) (node (lf 47834057990211) (lf 8855355991966666555450) (lf 47834057990211) (lf 47834057990211)) (node (lf 1071984270166769830) (lf 8117414151631694954518) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1155085) (lf 3473779) (lf 1155085) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 136351119769646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062970472097415308) (lf 81373255860236) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211023) (lf 7969849211738563002400) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 13691314252) (lf 1237015) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 138554572243056) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 666610815545278478) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 828759093828583472) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297054836503805968) (lf 123154362794038) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 33539064438813) (lf 7896044228741662457902) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701903) (lf 8117288049742616723476) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178765) (lf 118759872987196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3457357) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 131948911968284) (lf 12550758539) (lf 12550758539)) (node (lf 4899528773) (lf 9371873843126332932172) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 720660608143589402) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 13825065014) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999912930287337614) (lf 6493974566855176880140) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17114718383) (lf 122056528871456) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410069) (lf 16912449541) (lf 3825410069) (lf 3825410069)) (node (lf 31339772796967) (lf 8264952087519248678956) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691792317210438467608) (lf 6936723447322287325198) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1121531562716496056) (lf 882802289357127728) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013854883) (lf 1117004866834595916) (lf 12013854883) (lf 12013854883)) (node (lf 34638576148527) (lf 9298122879135705120814) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690051105) (lf 828743700665794580) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293461) (lf 8191345268403510935620) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384583) (lf 3178845) (lf 1384583) (lf 1384583)) (node (lf 97318390292621) (lf 1008923970718318620) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 9298167937122211463254) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 103364428267546) (lf 909355) (lf 909355))) (node (node (lf 3288473613) (lf 95660598853637) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526737) (lf 139650460008506) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192721) (lf 792710505600253964) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124957360) (lf 120957285662756) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1269787) (lf 1035922481221517356) (lf 1269787) (lf 1269787)) (node (lf 11511308765289750265880) (lf 7896125292435443646508) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711884953) (lf 8117414147233648443406) (lf 16711884953) (lf 16711884953)) (node (lf 16980345020) (lf 855785089639366712) (lf 16980345020) (lf 16980345020))) (node (node (lf 1368103) (lf 1080990363332509798) (lf 1368103) (lf 1368103)) (node (lf 12685090993) (lf 9371783757939645825076) (lf 12685090993) (lf 12685090993)) (node (lf 123709890961569) (lf 120956211920916) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227941) (lf 14898937936) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 17046683676) (lf 7046766629) (lf 7046766629)) (node (lf 1459205866317692932) (lf 1035945568885194806) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 57731273252903) (lf 8191147084731138834454) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5033385995) (lf 3359083) (lf 5033385995) (lf 5033385995)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 78074720927756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980517101) (lf 7010591498306157215776) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013723795) (lf 11678048302) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 138552827412566) (lf 12550824099) (lf 12550824099)) (node (lf 65427317923927) (lf 972854491232206860) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121147447) (lf 8191210143922015158310) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477261) (lf 1008905281503756340) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399583387) (lf 8486313017503677579310) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305037) (lf 6493947549655459119124) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 104466221613116) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3309887) (lf 1089541) (lf 1089541)) (node (lf 3959791659) (lf 1135002771930857500) (lf 3959791659) (lf 3959791659)) (node (lf 127007486189767) (lf 8855364999165921312826) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642343) (lf 8117423158830949711894) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 102266661453876) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523106831) (lf 6936651388628737638412) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 7969876233336327274528) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 14362001415) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996995749) (lf 139654889193596) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976533143) (lf 6493929531958414721038) (lf 122609976533143) (lf 122609976533143)) (node (lf 66527500640313) (lf 101166881374256) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1297089471455625232) (lf 138547391594550) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570810925) (lf 9297996778346138517550) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321431) (lf 7010501419716539875348) (lf 15101321431) (lf 15101321431)) (node (lf 3293453) (lf 108864402407486) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1630343) (lf 3457359) (lf 1630343) (lf 1630343)) (node (lf 33538393350181) (lf 1080966172666970140) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416069) (lf 8855473095452583051340) (lf 5436416069) (lf 5436416069)) (node (lf 16175145129) (lf 91269800181786) (lf 16175145129) (lf 16175145129))) (node (node (lf 113811198713999) (lf 3441023) (lf 113811198713999) (lf 113811198713999)) (node (lf 1450033) (lf 16107044918) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 8191075021639542636556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856716849) (lf 6789194542823244169252) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5973155865) (lf 17046683653) (lf 5973155865) (lf 5973155865)) (node (lf 34638307581975) (lf 837764092583657516) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272279) (lf 91268994875406) (lf 15101272279) (lf 15101272279)) (node (lf 1007675) (lf 108863462883376) (lf 1007675) (lf 1007675))) (node (node (lf 29140078370853) (lf 1135020364721520718) (lf 29140078370853) (lf 29140078370853)) (node (lf 1432179320012849198) (lf 9298194936729743179822) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332555800657) (lf 7010609506107596963860) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227927) (lf 8191327255104513048646) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384581) (lf 3277151) (lf 1384581) (lf 1384581)) (node (lf 103915728511141) (lf 1144037459110920220) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980291) (lf 9396051980) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 118757591285786) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436219409) (lf 98959536390151) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 126457528238156) (lf 16174686383) (lf 16174686383)) (node (lf 5839151171) (lf 8191183108030599725068) (lf 5839151171) (lf 5839151171)) (node (lf 958547) (lf 8117360117232259432486) (lf 958547) (lf 958547))) (node (node (lf 12550627475) (lf 1144008872278605868) (lf 12550627475) (lf 12550627475)) (node (lf 16711622837) (lf 9298077842039919706156) (lf 16711622837) (lf 16711622837)) (node (lf 14967087307) (lf 8191210130727875624974) (lf 14967087307) (lf 14967087307)) (node (lf 69826975096895) (lf 8191246182614638837816) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 88859811084653856798556166) (lf 1135043454465704056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 855787295642878112) (lf 8265069185507607035956) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123709958095008) (lf 7010456384819777716246) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227943) (lf 8560289170271767347292) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3211577) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 918828887084204060) (lf 11342766245) (lf 11342766245)) (node (lf 1614019) (lf 1080990361923141686) (lf 1614019) (lf 1614019)) (node (lf 131407277777095) (lf 828744800177422358) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 11677384750) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 6124985642184786214924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941709) (lf 101165807632416) (lf 1941709) (lf 1941709))) (node (node (lf 29139004465171) (lf 1089590) (lf 29139004465171) (lf 29139004465171)) (node (lf 33538661834773) (lf 136354475212896) (lf 33538661834773) (lf 33538661834773)) (node (lf 52232641470487) (lf 118756651761676) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986798679) (lf 11140726822) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129237020685) (lf 1135006071070359604) (lf 51129237020685) (lf 51129237020685)) (node (lf 855787295844221082) (lf 837765192095285294) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16980353229) (lf 8117261028144852451348) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 8191246184813662093372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 565253) (lf 3227973) (lf 565253) (lf 565253)) (node (lf 11745468587) (lf 927840484519739420) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044291) (lf 9371954898024021098554) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642281) (lf 10066984982) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105904807) (lf 123157382692916) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929465358) (lf 5903651734897633214476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 108862389141536) (lf 16175194343) (lf 16175194343))) (node (node (lf 117657945956486) (lf 15033171975) (lf 117657945956486) (lf 117657945956486)) (node (lf 103916265447573) (lf 7895990184446622285868) (lf 103916265447573) (lf 103916265447573)) (node (lf 999917878962077846) (lf 7010456380421731205134) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 13872496543862660726840) (lf 8191201142220318539824) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 123156108083344) (lf 1080966174076698682) (lf 123156108083344) (lf 123156108083344)) (node (lf 12685107373) (lf 8486421103894734667822) (lf 12685107373) (lf 12685107373)) (node (lf 14967038159) (lf 91269397528596) (lf 14967038159) (lf 14967038159)) (node (lf 3244303) (lf 8191327250706466537534) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598023) (lf 3260753) (lf 598023) (lf 598023)) (node (lf 90671650296583557193433100) (lf 927853678659469340) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047094345) (lf 9372081008709192351820) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803241) (lf 8117360110635189665818) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927837190414786694) (lf 9060139013) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 62125695672337) (lf 112162668904506) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412305) (lf 8191093036038052151308) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225344864161882050265136) (lf 828752496758816804) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14563877015) (lf 783720902088310828) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730988573316399126) (lf 7527109346167288709164) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 7969786151448175050766) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050675347548) (lf 118759067680816) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 95119098552483) (lf 1080981567239487574) (lf 95119098552483) (lf 95119098552483)) (node (lf 140200551866543) (lf 9372080992216517935150) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738600517712) (lf 8117423157731438084116) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277083) (lf 120959567364166) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1646737) (lf 3473761) (lf 1646737) (lf 1646737)) (node (lf 130304812916909) (lf 1135043453861691420) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695947) (lf 846777891659677752) (lf 1695947) (lf 1695947)) (node (lf 1958091) (lf 738678305187987488) (lf 1958091) (lf 1958091))) (node (node (lf 10805715085) (lf 102263507337244) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 139651667968076) (lf 11879686289) (lf 11879686289)) (node (lf 14564237461) (lf 8117414146134136815628) (lf 14564237461) (lf 14564237461)) (node (lf 811091) (lf 6936804525309719674918) (lf 811091) (lf 811091))) (node (node (lf 18143888236557) (lf 837765197262700590) (lf 18143888236557) (lf 18143888236557)) (node (lf 1116994424494424216) (lf 8265105209906579554348) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14899970250) (lf 108861181181966) (lf 14899970250) (lf 14899970250)) (node (lf 14093884496544902398014) (lf 8191327247407931654200) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 783718705347707014) (lf 11677319196) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 104465954111648) (lf 8855446060660679245876) (lf 104465954111648) (lf 104465954111648)) (node (lf 811075) (lf 7010483406417541988374) (lf 811075) (lf 811075)) (lf 3457325))))) (node (node (node (node (node (lf 155655) (lf 3440943) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 13825064988) (lf 1384489) (lf 1384489)) (node (lf 5033746499) (lf 1008908577555300406) (lf 5033746499) (lf 5033746499)) (node (lf 15906414757) (lf 90170020102166) (lf 15906414757) (lf 15906414757))) (node (node (lf 1138699) (lf 3424615) (lf 1138699) (lf 1138699)) (node (lf 130304812884109) (lf 102266124582956) (lf 130304812884109) (lf 130304812884109)) (node (lf 42336231399437) (lf 811088) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 7969741125347505913888) (lf 8389533805) (lf 8389533805))) (node (node (lf 1543675923) (lf 131950321729564) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 136353267253326) (lf 1466419) (lf 1466419)) (node (lf 14497120404) (lf 882782498147827724) (lf 14497120404) (lf 14497120404)) (node (lf 8389599349) (lf 7010609516003201613862) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129237069845) (lf 1080959577006932014) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550600218) (lf 9298276000423524368428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 120955809267726) (lf 1810525) (lf 1810525)) (node (lf 140203773386943) (lf 122058139484216) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204363) (lf 3391803) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 1144008871808172060) (lf 12416524453) (lf 12416524453)) (node (lf 1630279) (lf 1144052852273938486) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 7010609507207108591638) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476885643) (lf 3359091) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 123156980039726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 990904631520952460) (lf 8117234002149041668108) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 8191201133424225517600) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 12482723847) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337380) (lf 138553901154406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 6051198666989325418510) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130775) (lf 127554489745446) (lf 16712130775) (lf 16712130775))) (node (node (lf 1318945) (lf 117656670355510) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 1135002771930923054) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 6936696429023057936404) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 12617121852) (lf 3293449) (lf 3293449)))) (node (node (node (lf 122887) (lf 3260743) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 1144013269854748700) (lf 12550791339) (lf 12550791339)) (node (lf 8486466157489772093574) (lf 9372080998813587701818) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136905372803303) (lf 127553416003606) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918828891648401540) (lf 3441021) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131403384938639) (lf 139650057355316) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439662223) (lf 8117261023746805940236) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040911055) (lf 118757993938976) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410071) (lf 16107217008) (lf 3825410071) (lf 3825410071)) (node (lf 828761849185206420) (lf 6862999537914772619308) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332287348809) (lf 7969714093854136991758) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905708339416) (lf 8117423173124600873008) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 11476967587) (lf 1080976069681348684) (lf 11476967587) (lf 11476967587)) (node (lf 16980091053) (lf 8265069182209072152622) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 96766955749396) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 108864805060676) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605869320014184452) (lf 3227993) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307602444) (lf 1008919572671741980) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564270277) (lf 9298194954321929224270) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 7010609509406131847194) (lf 892971) (lf 892971))) (node (node (lf 3288473615) (lf 1105948) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914660876304) (lf 131953878499386) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750395921) (lf 91268860657676) (lf 53331750395921) (lf 53331750395921)) (node (lf 1085498367919587504) (lf 103365099356196) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14563942553) (lf 918828890909671468) (lf 14563942553) (lf 14563942553)) (node (lf 66524279119897) (lf 9297996777246626889772) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711950553) (lf 101164599672846) (lf 16711950553) (lf 16711950553)) (node (lf 139104127525053) (lf 7305757431078695960632) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11611218085) (lf 1135030259721961477) (lf 11611218085) (lf 11611218085)) (node (lf 12819308721) (lf 7600896326860307644468) (lf 12819308721) (lf 12819308721)) (node (lf 123710025212121) (lf 9932767252) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277089) (lf 1044956066809086032) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 16107044892) (lf 7046766631) (lf 7046766631)) (node (lf 111063963566275) (lf 1008918473160097846) (lf 111063963566275) (lf 111063963566275)) (node (lf 15570862244) (lf 8117315072439892623382) (lf 15570862244) (lf 15570862244))) (node (node (lf 5033271307) (lf 3178857) (lf 5033271307) (lf 5033271307)) (node (lf 8707709976289488486540) (lf 123156845821996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140365) (lf 6493893502061884063756) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389500973) (lf 8117360113933724549152) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403094675) (lf 11543830572) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 126458199326806) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587207) (lf 891789697402585100) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523817079) (lf 103365233573926) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888187405) (lf 837768495663366196) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559979) (lf 7527082325669036064814) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718491165) (lf 6789077440436839301140) (lf 68725718491165) (lf 68725718491165)) (node (lf 140203706269886) (lf 8117423179721670639676) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 918829986595848220) (lf 15637881001) (lf 15637881001)) (node (lf 56630687948871) (lf 9298077849736501100602) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108013067185733798) (lf 8191201127926667378710) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 24740957888523) (lf 3539315) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318524510375) (lf 138550143057966) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 5682272791614206427148) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 8191210140623480274976) (lf 7584210991) (lf 7584210991))) (node (node (lf 47832447000599) (lf 13825531982) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447603) (lf 139654083887216) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441649815) (lf 81373390077966) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050661371723990) (lf 8117396151526836600880) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10625756950164750401552) (lf 131950321729590) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 68723570860077) (lf 8264979110216524578862) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418639) (lf 8191075026037589147668) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195149) (lf 120958896275516) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3490125) (lf 1171591) (lf 1171591)) (node (lf 6862972516324592599178) (lf 136347495350300) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436416071) (lf 8855446073854818779212) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915945) (lf 87971265249306) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593089371192508422) (lf 3359103) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959783715651726) (lf 14362001462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071970524325265550) (lf 6936696424625011425292) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040714415) (lf 127554087092256) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972893717) (lf 16912523388) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930791) (lf 8855247897879028072492) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691900403601495359512) (lf 747675608838094862) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136904768684216) (lf 7969876242132420296752) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 801734203301724323) (lf 1135019265209892940) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 69823216705591) (lf 8486511175887282241582) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 7969822183543728963604) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326229) (lf 120959433146436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646727) (lf 3342685) (lf 1646727) (lf 1646727)) (node (lf 103915460059301) (lf 1135024762163740700) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 9372026976508780085344) (lf 5302231115) (lf 5302231115)) (node (lf 811083) (lf 104463939911706) (lf 811083) (lf 811083))) (node (node (lf 5435957261) (lf 95666437472284) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 113263388508236) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553310987325458780586000) (lf 8191147079233580695564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132506990739632) (lf 122056797306916) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 32437539397651) (lf 1080958477495304236) (lf 32437539397651) (lf 32437539397651)) (node (lf 11511308765289616048152) (lf 8486421102795223040044) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930377) (lf 8191201123528620867598) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104060407996) (lf 8117423177522647384120) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 30239724199971) (lf 1135033558861054054) (lf 30239724199971) (lf 30239724199971)) (node (lf 12685090977) (lf 7600977391653600460852) (lf 12685090977) (lf 12685090977)) (node (lf 123709958095064) (lf 122055723565076) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260709) (lf 15570108496) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 783720896249823260) (lf 3825606697) (lf 3825606697)) (node (lf 1459208065542299652) (lf 1080987063388209206) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 108203214782563847118798918) (lf 96767089967126) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 80396297311661228071944203) (lf 3391851) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 26941189349415) (lf 138550008840236) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827885064449117683724) (lf 5682263784414951669772) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177933) (lf 828750297735561248) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013756563) (lf 12080685108) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 139652339056726) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 990868890010124300) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 104464745218086) (lf 8523800679) (lf 8523800679))) (node (node (lf 51129505521677) (lf 1080962875541815348) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015911276699) (lf 9150395804158429397038) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980386013) (lf 6789095454835348815892) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 107764756545596) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106501) (lf 3350935) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 98959670804508) (lf 3959808043) (lf 3959808043)) (node (lf 127008023060679) (lf 9298086856935755857978) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 104463671476246) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221927) (lf 112162266251316) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232238784527) (lf 7010438364923710062604) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735119) (lf 107762877497376) (lf 8523735119) (lf 8523735119))) (node (node (lf 10256777044238889312262) (lf 14362402902) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103915996995733) (lf 783720896786710572) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653068439) (lf 7305586271203111387150) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466164312) (lf 7010609521500759752752) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10625756950164750401552) (lf 918836587491065914) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 68723570810909) (lf 7600977388355065577518) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321423) (lf 738671708118220820) (lf 15101321423) (lf 15101321423)) (node (lf 3326221) (lf 972881979022901310) (lf 3326221) (lf 3326221)))) (node (node (node (lf 139271) (lf 3490127) (lf 139271) (lf 139271)) (node (lf 26941055082509) (lf 1116994970222805020) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286981) (lf 9298194953222417596492) (lf 5973286981) (lf 5973286981)) (node (lf 16712016073) (lf 6789194537325686030362) (lf 16712016073) (lf 16712016073))) (node (node (lf 113811198697611) (lf 3473791) (lf 113811198697611) (lf 113811198697611)) (node (lf 62125695688749) (lf 16643981366) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412365) (lf 87970325725196) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 8560081973902582349860) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893333) (lf 17046741118) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 918828887084285996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384969) (lf 6789194530728616263694) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 990888681219424304) (lf 2072701) (lf 2072701))) (node (node (lf 88253503491431971867082756) (lf 1135020364855738446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 9298239972726016966702) (lf 12819325103) (lf 12819325103)) (node (lf 53332555800609) (lf 846758099175309332) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277079) (lf 8560262136579375169606) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646725) (lf 3318163) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 1135033558256893980) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679563) (lf 990874388038123542) (lf 1679563) (lf 1679563)) (node (lf 1958125) (lf 120956614574106) (lf 1958125) (lf 1958125))) (node (node (lf 9731956877) (lf 98965106622492) (lf 9731956877) (lf 9731956877)) (node (lf 132503030849681) (lf 131955086458956) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839151123) (lf 8560117989505461846028) (lf 5839151123) (lf 5839151123)) (node (lf 958515) (lf 8191147093527231856678) (lf 958515) (lf 958515))) (node (node (lf 12550627467) (lf 810743599498428462) (lf 12550627467) (lf 12550627467)) (node (lf 136901614280857) (lf 9371864818334892130348) (lf 136901614280857) (lf 136901614280857)) (node (lf 14967087259) (lf 104463134605326) (lf 14967087259) (lf 14967087259)) (node (lf 69826438225983) (lf 8560181064089500958776) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88859811120682653817520134) (lf 1144050653720461432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 104466222612656) (lf 8855364995867386429492) (lf 104466222612656) (lf 104466222612656)) (node (lf 123709958062240) (lf 84672461881366) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260711) (lf 122060555403356) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3227961) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 927836086473162780) (lf 11879653543) (lf 11879653543)) (node (lf 13758963909) (lf 1135033558256894006) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777063) (lf 7969822184643240591382) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624254603) (lf 3408241) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 102266258800686) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793849485) (lf 6493920523659648335884) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941677) (lf 7010609512704666730528) (lf 1941677) (lf 1941677))) (node (node (lf 83417800140907063963435012) (lf 442375) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286629) (lf 138553498501216) (lf 33538930286629) (lf 33538930286629)) (node (lf 47834326425623) (lf 8191345237617185357836) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 118758396592166) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384569877) (lf 102263507337270) (lf 51131384569877) (lf 51131384569877)) (node (lf 855787295844155546) (lf 918829986595913774) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305037) (lf 8559982885914686996500) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 108864268189756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155205) (lf 3260741) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 963869282075574300) (lf 11611234467) (lf 11611234467)) (node (lf 127008023109831) (lf 9298239979323086733370) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757367775272) (lf 118757322850326) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 774698310208405636) (lf 3219847) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96218744414351) (lf 126455917625396) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 6493947545257412608012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114734831) (lf 972865486348484640) (lf 17114734831) (lf 17114734831))) (node (node (lf 117657878806662) (lf 15033491552) (lf 117657878806662) (lf 117657878806662)) (node (lf 101716973625493) (lf 8264925065921484406828) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568621101206) (lf 84671925010446) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 136905775456473) (lf 103365904662576) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1335331) (lf 1116994971095728186) (lf 1335331) (lf 1335331)) (node (lf 16980091067) (lf 9150503890549486485550) (lf 16980091067) (lf 16980091067)) (node (lf 17114587351) (lf 7010555462912068419604) (lf 17114587351) (lf 17114587351)) (node (lf 3260687) (lf 118760007204926) (lf 3260687) (lf 3260687)))) (node (node (node (lf 204817) (lf 3342673) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651620) (lf 1008918473160097820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047159881) (lf 9298122896727891165262) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579047833768) (lf 96767358402586) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 927837190347636870) (lf 131950321729543) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11215841098488869093392) (lf 113262180548666) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434513) (lf 90169349013516) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510795824) (lf 8560118002699601379364) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805780629) (lf 783720902222528556) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 7600896322462261133356) (lf 1515577) (lf 1515577)) (node (lf 136904298930391) (lf 8117360104038119899150) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020088513050675347516) (lf 120958090969136) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517413499043) (lf 1135024762768031830) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796044462) (lf 837768490630168628) (lf 139650796044462) (lf 139650796044462)) (node (lf 106389051217826615441096736) (lf 104463537258516) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3490077) (lf 122059079008326) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1384601) (lf 3490145) (lf 1384601) (lf 1384601)) (node (lf 130304007577741) (lf 1144052852273938460) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893197963) (lf 990895278759051324) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 90170691190816) (lf 1958059) (lf 1958059))) (node (node (lf 11879456909) (lf 102263641554972) (lf 11879456909) (lf 11879456909)) (node (lf 16174686381) (lf 117661569302606) (lf 16174686381) (lf 16174686381)) (node (lf 14832672917) (lf 8191201122429109239820) (lf 14832672917) (lf 14832672917)) (node (lf 811059) (lf 828753596270444582) (lf 811059) (lf 811059))) (node (node (lf 33537319477275) (lf 918829990421299246) (lf 33537319477275) (lf 33537319477275)) (node (lf 1531963) (lf 9298122878036193493036) (lf 1531963) (lf 1531963)) (node (lf 14899970202) (lf 990869989521752078) (lf 14899970202) (lf 14899970202)) (node (lf 14093884496544365527102) (lf 118759604551736) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486285992611741450374) (lf 12080021532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 103366442483872) (lf 9298167918430513791028) (lf 103366442483872) (lf 103366442483872)) (node (lf 811043) (lf 7969714098252183502870) (lf 811043) (lf 811043)) (lf 3506477))))) (node (node (node (node (node (lf 548871) (lf 3457327) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 14362001436) (lf 2751782949) (lf 2751782949)) (node (lf 13356277955) (lf 1116994970222805046) (lf 13356277955) (lf 13356277955)) (node (lf 15839592644) (lf 6936723451720333836310) (lf 15839592644) (lf 15839592644))) (node (node (lf 1006739467) (lf 3457383) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 112161729380396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140421) (lf 5534662810227242549260) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 91270202834976) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812111379) (lf 138547525812252) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 138552290541646) (lf 3691421747) (lf 3691421747)) (node (lf 14765555860) (lf 8191237151226128269324) (lf 14765555860) (lf 14765555860)) (node (lf 8121131061) (lf 846767994779959334) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025421) (lf 1116988374025961518) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178115550791936065562) (lf 9372080991117006307372) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725987057741) (lf 122055320911886) (lf 68725987057741) (lf 68725987057741)) (node (lf 140204243271902) (lf 7305766440476973973564) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1335435) (lf 3440955) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 810743593928343580) (lf 15637749925) (lf 15637749925)) (node (lf 47834058006599) (lf 7600977394952135344186) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365787996358) (lf 7305757412386998288406) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 13624369291) (lf 3391859) (lf 13624369291) (lf 13624369291)) (node (lf 91277957880799342247591950) (lf 126455514972206) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062962225558880396) (lf 8191020978444014092300) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211047) (lf 103364830920736) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147957909) (lf 12483354682) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337364) (lf 139653412798566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653084887) (lf 6124985643284297842702) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783975) (lf 7231952435987167510576) (lf 17114783975) (lf 17114783975))) (node (node (lf 53328528777241) (lf 117656804573238) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064504349) (lf 1144009971319881774) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690001999) (lf 720657309608706068) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326217) (lf 8117540273311982485564) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 102258474139676) (lf 11745452171) (lf 11745452171)) (node (lf 8486466157489704943750) (lf 9150512914241415659596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404873) (lf 6493974574551758274586) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 12482723894) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131406606491791) (lf 8559982881516640485388) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040911023) (lf 8191345248612301635616) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893719) (lf 16107233392) (lf 5972893719) (lf 5972893719)) (node (lf 846776247694688404) (lf 7600869300864496861228) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 66526963769431) (lf 87970459942926) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708339384) (lf 8191210149419573297200) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 12013838499) (lf 1080976069815566412) (lf 12013838499) (lf 12013838499)) (node (lf 1135011022429913260) (lf 8486430111093989425198) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690051161) (lf 6936804515414115024916) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227925) (lf 999906875724660804) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187975) (lf 3277145) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 1080977167783411740) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012101) (lf 9298239990318203011150) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 846761397710192666) (lf 909411) (lf 909411))) (node (node (lf 5435957263) (lf 94566925828124) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526761) (lf 136351925076026) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843418129) (lf 7010555458514021908492) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919587504) (lf 104464611000356) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14564139161) (lf 963864887183458348) (lf 14564139161) (lf 14564139161)) (node (lf 11511025036863824265240) (lf 9371783753541599313964) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272217) (lf 7010609502809062080526) (lf 15101272217) (lf 15101272217)) (node (lf 16980476124) (lf 846777890384609336) (lf 16980476124) (lf 16980476124))) (node (node (lf 12148121765) (lf 1135030259721961479) (lf 12148121765) (lf 12148121765)) (node (lf 12819308705) (lf 8855274923874838855732) (lf 12819308705) (lf 12819308705)) (node (lf 123710025212065) (lf 118757188632596) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178789) (lf 14764703824) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 16643981340) (lf 3288670245) (lf 3288670245)) (node (lf 1613893) (lf 1144026463994478646) (lf 1613893) (lf 1613893)) (node (lf 15839297700) (lf 91269531746326) (lf 15839297700) (lf 15839297700))) (node (node (lf 1812062219) (lf 3211625) (lf 1812062219) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 126455380754476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458639373) (lf 7010402336126691033100) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315497005) (lf 8191147090228696973344) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 11678031918) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 131955757547606) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587159) (lf 7969885229540465754124) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147495) (lf 855775194034716710) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477269) (lf 918833288956182580) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559963) (lf 7600869301964008489006) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567305453124812828) (lf 82473304375316) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 1148553160883421374) (lf 8191210156016643063868) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597603) (lf 3162431) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 927837185984806940) (lf 1400875) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 9371864826031473524794) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720617126) (lf 103364159832086) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524510351) (lf 139649654702126) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523139599) (lf 6051207673089068548108) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735143) (lf 104464342564896) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256632912558071889926) (lf 14362001413) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973740197) (lf 138555109113976) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 6051207674188580175886) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 8191183127821809025072) (lf 2039929) (lf 2039929))) (node (node (lf 1297089471455658008) (lf 131950455947318) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 68723570860061) (lf 8486340039101441851438) (lf 68723570860061) (lf 68723570860061)) (node (lf 1576312652513853518) (lf 87970862596116) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3244301) (lf 122058407919676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3408207) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 138546787041308) (lf 1417261) (lf 1417261)) (node (lf 5973286983) (lf 9298167931624653324364) (lf 5973286983) (lf 5973286983)) (node (lf 16712081641) (lf 90170288537626) (lf 16712081641) (lf 16712081641))) (node (node (lf 9961593105863934074886) (lf 3383707) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8781505959783715618958) (lf 15033172022) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978770998050958) (lf 720652911562194956) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9372026984762097385646) (lf 6936723459416915230756) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825475609) (lf 16912449543) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930775) (lf 9297969755648862617644) (lf 34638441930775) (lf 34638441930775)) (node (lf 103972048137830297584074776) (lf 8117315068041846112270) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1024123) (lf 8560172052492199690288) (lf 1024123) (lf 1024123))) (node (node (lf 1351717) (lf 1144026464464650316) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 8855446057362144362542) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018337) (lf 8191183112428646236180) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162391) (lf 990900775847329862) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1187973) (lf 3162463) (lf 1187973) (lf 1187973)) (node (lf 95119232770189) (lf 1080987063388209180) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175202411205714526218) (lf 9372081019704308629600) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 811051) (lf 990876586591518746) (lf 811051) (lf 811051))) (node (node (lf 3288604689) (lf 95666571690012) (lf 3288604689) (lf 3288604689)) (node (lf 11879702697) (lf 117661435084876) (lf 11879702697) (lf 11879702697)) (node (lf 101553901350691461298454544) (lf 96766418878476) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974965) (lf 6789194543922755797030) (lf 974965) (lf 974965))) (node (node (lf 1270030489893355530) (lf 1116987274514333740) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 12416622761) (lf 8855355984270085161004) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930329) (lf 103363622961166) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104060407996) (lf 104465953177656) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 56628540203047) (lf 1135039056419192944) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685025441) (lf 8265060178308352278580) (lf 12685025441) (lf 12685025441)) (node (lf 1013431976714764448) (lf 127553281785876) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309861) (lf 120960775323736) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 94561624227868) (lf 7046832169) (lf 7046832169)) (node (lf 13758931139) (lf 1135030259721961526) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 6936804516513626652694) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9597722763) (lf 3457387) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 139649520484396) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 5903624713299868942348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177901) (lf 7969822190140798730272) (lf 16175177901) (lf 16175177901))) (node (node (lf 801725406134829203) (lf 12080701492) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 837768498751226002) (lf 126458870415456) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 999876089399083020) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 108862791794726) (lf 8523800663) (lf 8523800663))) (node (node (lf 51131384602653) (lf 1116991672560844852) (lf 51131384602653) (lf 51131384602653)) (node (lf 105015911211163) (lf 9297969756748374245422) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810637) (lf 6936669407425293664276) (lf 1810637) (lf 1810637)) (node (lf 3514795) (lf 7969885255928744820796) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (node (lf 3959775267) (lf 837768490630152220) (lf 3959775267) (lf 3959775267)) (node (lf 118211393151171) (lf 8855446063959214129210) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755017) (lf 108861718052886) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112709673787531) (lf 3449251) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015240155279) (lf 113261777895476) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232104501263) (lf 7969669056758351577100) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735087) (lf 891800692518862880) (lf 8523735087) (lf 8523735087))) (node (node (lf 83573018345606) (lf 15033171973) (lf 83573018345606) (lf 83573018345606)) (node (lf 99517816152213) (lf 6862972516317008347180) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 82472901722126) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164280) (lf 846773492338098224) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15100813465) (lf 918836587625283642) (lf 15100813465) (lf 15100813465)) (node (lf 68723570745373) (lf 7896125293534955274286) (lf 68723570745373) (lf 68723570745373)) (node (lf 17114603743) (lf 7010510426915794632724) (lf 17114603743) (lf 17114603743)) (node (lf 3162383) (lf 999903577189777470) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204807) (lf 3178833) (lf 204807) (lf 204807)) (node (lf 33538393350157) (lf 1135009369000722460) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028805) (lf 9298239989218691383372) (lf 7047028805) (lf 7047028805)) (node (lf 16712016041) (lf 7010555466210603302938) (lf 16712016041) (lf 16712016041))) (node (node (lf 783705509597364358) (lf 3506559) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688721) (lf 16912449590) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843434573) (lf 7231862344203410636812) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 96768029491236) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805780631) (lf 17046683655) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855638) (lf 1135001672419295276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885015) (lf 7010555459613533536270) (lf 16711885015) (lf 16711885015)) (node (lf 68727329235005) (lf 1044931877553176624) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10773096719422698307588) (lf 1144027563976278094) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 17114325179) (lf 9372026949020989390894) (lf 17114325179) (lf 17114325179)) (node (lf 53332555735073) (lf 8117414150532183326740) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293463) (lf 118760544075846) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253521) (lf 3375457) (lf 1253521) (lf 1253521)) (node (lf 130304007577765) (lf 1135039055815114780) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 91267720151078) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 122056126218266) (lf 1941707) (lf 1941707))) (node (node (lf 10805715087) (lf 8925921308) (lf 10805715087) (lf 10805715087)) (node (lf 11879686313) (lf 136353133035596) (lf 11879686313) (lf 11879686313)) (node (lf 14832836805) (lf 101164465455116) (lf 14832836805) (lf 14832836805)) (node (lf 974947) (lf 8560081975002093977638) (lf 974947) (lf 974947))) (node (node (lf 102264984453258) (lf 95666571755566) (lf 102264984453258) (lf 102264984453258)) (node (lf 16711622825) (lf 8265069181109560524844) (lf 16711622825) (lf 16711622825)) (node (lf 14832722075) (lf 107761669537806) (lf 14832722075) (lf 14832722075)) (node (lf 14093884496544902529118) (lf 990893079265935416) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005338443943) (lf 1144052852743716988) (lf 127005338443943) (lf 127005338443943)) (node (lf 104466222612640) (lf 9298086853637220974644) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709823844512) (lf 6125039690877872898070) (lf 123709823844512) (lf 123709823844512)) (node (lf 3375405) (lf 127558113624156) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 1008900880973791260) (lf 12416524455) (lf 12416524455)) (node (lf 13758963909) (lf 1135039055815114806) (lf 13758963909) (lf 13758963909)) (node (lf 135805324288199) (lf 8117396137233185439766) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403045515) (lf 3441009) (lf 10403045515) (lf 10403045515)) (node (lf 25841409253391) (lf 112161863598126) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 6789068428839538032652) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 846764696245076000) (lf 16980484301) (lf 16980484301))) (node (node (lf 10182728842672787832836) (lf 1105974) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538930286613) (lf 139653010145376) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641372183) (lf 120955675049996) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 8191345251910836518950) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569869) (lf 112159112134710) (lf 51131384569869) (lf 51131384569869)) (node (lf 846779546229620890) (lf 1008901980485500974) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16980386013) (lf 84672327663636) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 972880879511273532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3293509) (lf 1220741) (lf 1220741)) (node (lf 12550774955) (lf 1008905279020367900) (lf 12550774955) (lf 12550774955)) (node (lf 7896134315035445444742) (lf 9372026955618059157562) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175145191) (lf 8191345243114743496726) (lf 16175145191) (lf 16175145191))) (node (node (lf 918813498284261508) (lf 3375485) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105904783) (lf 131953475846196) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439695047) (lf 6789095450437302304780) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175194319) (lf 990879885126402080) (lf 16175194319) (lf 16175194319))) (node (node (lf 1253401) (lf 15436128358) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 8855220876281263800364) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270018969750) (lf 6493974567954688507918) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905775456441) (lf 7231979457584931782704) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2617548835) (lf 1135009369605242938) (lf 2617548835) (lf 2617548835)) (node (lf 103916399665325) (lf 9298077843139431333934) (lf 103916399665325) (lf 103916399665325)) (node (lf 17114587343) (lf 792714903646765076) (lf 17114587343) (lf 17114587343)) (node (lf 3293455) (lf 120959030493246) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598033) (lf 3424599) (lf 598033) (lf 598033)) (node (lf 90673421184014633310388236) (lf 1035940071326973980) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13490512069) (lf 9298167932724164952142) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 6936804518712649908250) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 136348368306183) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 117660227125306) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53331750395977) (lf 6494001588452941152268) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192074417) (lf 101166076067876) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416393365) (lf 810742499852582956) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136309) (lf 8264979109117012951084) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043081) (lf 8191147080333092323342) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020088513050675216444) (lf 122057602613296) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11611185315) (lf 1135024762902249558) (lf 11611185315) (lf 11611185315)) (node (lf 12819341497) (lf 1035926877187260468) (lf 12819341497) (lf 12819341497)) (node (lf 12986944728738600517664) (lf 107762072190996) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178785) (lf 127556637229126) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646745) (lf 3514795) (lf 1646745) (lf 1646745)) (node (lf 103915460010125) (lf 95669054717996) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663171) (lf 12617277500) (lf 1663171) (lf 1663171)) (node (lf 1663147) (lf 6789149504627947126816) (lf 1663147) (lf 1663147))) (node (node (lf 11879587985) (lf 112159246352412) (lf 11879587985) (lf 11879587985)) (node (lf 16174686377) (lf 123159127523406) (lf 16174686377) (lf 16174686377)) (node (lf 14765719748) (lf 103363488743436) (lf 14765719748) (lf 14765719748)) (node (lf 111830139851395718072385586) (lf 8117396146029278461990) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129505521691) (lf 963865986695086126) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638710399003) (lf 9298167914032467279916) (lf 34638710399003) (lf 34638710399003)) (node (lf 122060556288154) (lf 9530114062) (lf 122060556288154) (lf 122060556288154)) (node (lf 115457101795695841518534718) (lf 8191345261806441168952) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1035920284480454790) (lf 442396) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1597507) (lf 8855473082258443518004) (lf 1597507) (lf 1597507)) (node (lf 15906709701) (lf 87970996813846) (lf 15906709701) (lf 15906709701)) (lf 3522861))))))
set_option maxRecDepth 524288 in
private def p37784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45dc0ea518982b2020a2a7c1b32312153a8cdc8610f9f22ec3e748a79186229c37f5199835a461e8c387d2a32f218c3e2c8bd0f8946565a883a916cd464e3f181b4a3230b8c06587bf901e21d43df518f820a04c2858c81d10191eb685887ac902b22dc40a48a9916e22a437f518d8f7621964578864a31722ec3db518990ca461e45787e2a30b1c54357853f0a7a1694212877f21da18528c1c887105146061e58c24a2ff22f43d6517d82ca03fc0414ba5879a0f3c5d2495f875a0ea44af517b8f5a22f43e8517980ca075c8bbc7e90f3d204e80b8812a2eb15443d1c0650f46219a8b9c865115e21623f5c7bb115e1faa8b8c167010545be18082ff010545b636082cca2d7101c27f51698d9643ea8b3c7270d861e2289ec753079a21f242fd13d0f11213e45b885e8ce71aac26b8673109e12e242ac87f10a920b641b882ca2cb0ba4164516385d20b328b0c817110f228c443515f8b6e15ea864c753079a4322466c8cd10461de63a887790df20e028aed047117d456e4618878a19717e486551598e2a1abc3bb515781f203628aac42d0c29454e189841909fd45463498768a29f162434780b1207d45362338082a29711d42cb8580a1ef45141cf8581062643da3ecc8bb0fb145263f291478f4601928a2c67f0b01450e3f1881d915e207244ac2270cb9213e44a88c3109d208643a8820a283154c29e513f87b61e323cdc79b0fed44f63808398a2771aa43bb513982c60dea89bc6c10dd1225e44b8672a26b1af43c350c38b2a430c899c6770ed944c634b912f88f6441a896c7290f0d44ae2168fdca1e30c4c18a90f10b0544a623a857a8f2b1e54460512789ae1b72892c79b117e1d72891c24507aa0e72890c2450d01447e21184a2a23b09141ed86cb0732446e380878ea233150c281511782ea12042c1477d8ea21df288ac24b02ea0e7a889c07b00fe06ea888c6b50ef9443e35e878ca1331afc84c487d8e321dea3cbc79710f94436088813ca2171aa438c8776a1fb1a3487e8776a2131adc3a8871907a21de2883c6bf0d01441623e84790061440e3a8875b101244063a887150d5e1de230cc5f90c3143fe362843d0e5618ba87ec8090ec143ee1ed8788a1f3088410d860891271e6c4498672900719cc15288951186200a426c7630ce622fc46788928ffb213443f87fca1ef0c5487ac48121e143ce053817321e311fc018447388ee11cc01850ef8b2215f2876d0d111a543ae38b85ad0eed212e451884a8b43168434f876ca1d31a2426b846d0162125a873c6d921cb2304461889ca1c7400444d48018d12433436c8801119e226a870c6a32131437e35490dd8ea21de286dceaf1bba063468150d98396080a86bc2450599435634e9098a1a70b5436e4809a17a23323ccc7991011434645b8884a19f08d415250cd84620b541525007a00e19ca865c42d0c3143261858380a18f08d41858388a18b056c09b50c38b2a15ea860c5990ecd1dde3a88776a17f167c3b350bd919e22fa403c8a3100d42ee0fd86c703fd42e602881fb0d8e418285bc36b00ca207c3d1c8990f4542d62038440856b014430e82b503f90ac6028821d056207ea05ec03d04f202f2859c7c5216322f43f050af81d206aa856c10f0e0542ae1868398a1531b0406280bd0d2a02741238680a14f1c0429c4eb98a4e1c0a75bceb71d72113475e4eb7889e116475b50a5807e057c04150a38c46118c83f50a183860d0c0f4509f80a6102c238843e897f12fc205843ea13b3ffc84d8443080e128a84dc45f09453ffe25f8ffea13308fc34050978d8a42562388680a0f708ec83d507f80a241fa849c051043e020a848c10d0251423e10a8366a11b05dc1cb908b8af21a02844c10d02be04a2843d065017e421611d86a3210711d4340508180f601e4033907f83fe00bc221507d8a621c0a83dc6c7059541e60298463010541de76686d51d8541d601e906ca0e70f9474850718e4e1c0a837c27f20c941b6086833d025141ae83280bf20d31a8c1445067871e05da832c03d0179418e1f383f11e911fa645e87e8a0bb014482e5061843601440e181fea0bf0ac482d505d83fe0064041505b80a2087410050598e42415e36583d90f11415634c8768a0a70ddc1bc80828cc319843b188bf0f36208c45283810cde1bfa330c6610cca1bfc1c088a9116e209a828c5910aca17c2827c591209b16d4810504b84c619c424c5049a012160c23f8440a08f233c41150458ea20c2c38c838920321de2821d0290bb541062cd9014a07f135481ec46d092d40ee33f8582a07310dc018503789aa178281ac0b11a0540ce11f83bb0739098e3478262870b1d441e786b7046a1df480c8384a0631a841e28768a05f0c341a3502d8fa622bc3dd502b86e60d0a814d00110ed409e350876888331064018502583c6020a811c5bb204311ec2bd501f8b76402280ec1e72037108c307501588ea1602808c7090d1a0ecc3ae48258ea240543cd88bf202220943ca88d10ef61df4377865f0eb940461c186f52021406646890179186209280ac751104623341c186f90ef5098e0588262a0270c241c05011870a19943ae500f88ce1972806c28907ca0d02805c7b71176215a804c47b0b05401e4618894a00b1c14345875ca0070c2c1c35001919e23327ffc40b088d3ff62cc857a9ff7169c236842d0971) (ReplayFast.packedGroup 6 0x57c0945251848a0e62927c317004e05da926c09f01b9492e8568128a4933b3476287331d35491e3cf880f05c549160f38340a48738d428b8fbca483165c21184fea47f04cc3e78792a47b1c942b08748a4771674211855309fd447e238869b0b3a447a91cc69b223d48de04f80d8a46b04440bb523388e21322918c6cb245f1c843c3522d8aca1d32914c71b11aa48a4469522b85e20bbc0415229910e213c45185210c62150c3a6522788ea165c2bd52258d9644b2911c3d90d961e32910c587243f1a2c3ad51918d36464290ec72920ad22de26a88b6a4370ef482a52198d3242fa90bc69f0ed14856364912ca4271a7c2d18766a42314942b8520f8f2e176a906c5930af547fe2c8857a909b1d3c11a83af109947d60d283faa3b30bec17b8082a37314f48cec111026d46462118606a31f1e7c40782e4a30b1a2c2c39102a2ab16cc2bd51538a8e1cd287ec23507114336115865ca18f1c843648786a15303e406d50a1846221ba265c67b099542762038442a10f401c441496b8d9216fc3c3495b92b625aa839c751230941b618a9152a0d703948c8467388da19ca833c74f21f919863a78660a09301348ff480185aa2002822c03d2151404e02090a0a00700f48434ffb807a41aa467c71b22a9230e029909c917b014c82448bb879a411245bc6b11ff522d62fc91f4915f06448ec48ad831e46e2455c75320252296023918e914717e48ce48a18d5a433244cc3cb218d21f63a8887c912f057c836489187ce41ca440c09920cd047601b811c8c2b17e430a41d78072075a0ecc03903b1075601c81d4882300ec20844138076104a059c035016502d601a80b48267011c0994131808e04c209ac047026904be023812e824300dc09040cb808a032a067c045019d07ce02481f283eb01240fa41f1809207c2091c0370245105601d8414823f00dc08f487f8ea6400a218c04b086110be025842e8ef71d443bd46178bf2185a3fcc8c30ff11e9646787a490eb233c440483d913220f23fac8990fe91fb644c87ec8f6322643d8485b913222423dec8990f79211644c885a907722644224837915e20ea3f9c8af0fe51f4e45787d28f8f22bc3e34819906e20623ffc8370ffd025643f80948fbb21fc3ee486f9146225a436c8a3114120d645b88b4902322dc408446f906a11ba434c83510d9210641a884090bb20d44344849906a2172423c835108d20ce43a8832901f21d440747ef90ea1fba009c8bd002520e645e88388f2322ec3c8482f917621ba3f8c8bb105d1ea645d87f08dff22b437f47a791561bfa3d2c8a50dfd11be424846e812b1ea404a40658f4e01923cfc7a500c91e763cf80648f271e7403240138f26004a888c75122210e063a9838087131d4c1c443838ea60e0a1c3c753070d1d6e3a7875a8ec71d3c3b147618e9e1d82802c74f20091dfe3a8877ea3e701348f950c5809e43128abc04d22ad482e34a91bca41316fc810513f8d9644fa86cc05121b10ad610e82b4a173086c85c50bb80a242ea05ec0fd017942d602990b4a21b013c88650eb8d6a43aa7ffc0531ffd12fe02984bea11300fc84450a38442428a848c03f212141d60af9074a40f026483741fb80a207ea0fec05103f907fe02881fe84070144101444380a6110a223c053088d11060298440887f014c21f444580a61112100c0510401030e01e80c2817f00f405f4129807e04a206ec04d01b904e60278138827b013c09e413b809e04ea06dc04d01b5035e02680d681b3013406c40c1807a0302062c03d018904de027813683d301040f450118e9e40428d3c691234d337612b825319b948162b285f6a40711ec34047918f22004a900c7210e8d47fe06b80a123fb028c34051fb9e4a1b5478d51f99ec23d6c3998f32a3ef3a9c7d285d91f5547d63578616a3e7028c06c51f1809a014416551ef960e16b458951ed8c9e1d128f5c0530a7547a623684d50975479e2b5874898d735d414d8f1498bb31ac2d585a918b931ae62f85ad18d5479672e817b19dd478e6e881791cc5478639285570e91477e35b86af17a54776392853ca3b71184232840ca3b305e40c68cc4a3af056c0ac8748a3ab1afc23884ce9bd337a40c88195194d37a66f4818d1a39474e2b48744a3930dcc1a451b385e644da892c74f2249256e4b0895b0796258a8adc5f90d661c748e4496b92d625844ad89630bf21acc38e81ef046a46ca460d15b118147468d8828aa39f161441151c983de185a466c74f119942de0a590b6904700fc02191c88f371e6c411475d8e9e1d728e6c72123591fee45187faa3973b946ec83211ed147262b28500a38f1afc268475f8e9e1d7a809c235202547166d7818119a9470e3228723235509a61348680a3830b4c15251bf9b5e33540c08e4ca37b1afc37451bb8c8a42f635d86e4919b1d7485e88cc90a7228c4294e49a37233340c08e48a37305e40c68cc0a24b449441151a5807e01048d251b7862e1c0a8dac753046a0f2c1c051b38c2e460c1c051b18cfa1ba28d7c807105146b635e8788a3571aec31451a9807e010c28285070a8616142ed48858d820bcc3724851910a22dc42851a78c9e181a8d2c3730689468e2ab85388f6f159428240cd808a22ec3db80cca3430114066519f8fca06ca8cec6af0c2913be27781b310b622643f247a1915e1e84032517780ca)) (q (ReplayFast.packedGroup 6 0x2ea45c58b37203b1a8c80e4bc38b4a16a42d59021178528ae51593f1204a28b29f4c6850d52162c2c393e927da4fc651583ad14294fbe59c83ad17514fb651693ed075228aa9f6ca2b204b1aa48a5816b074615a42b59025045e22ec51450258d4623bc4768a2723b20a3414480bb20494fa63ae86ef0dea4374468901727d228aa9f5c4230a0d4fa61c1816b229628b297fc69d25fd4f9e445881906b549f6326927d0c5d4f9639e8702a7c706249c741d5864207529f0c443087e427c9a853df82b21d049eec13927b7044c3815323812e03d483280bf2706035c423c4710d9a4c8a3e0c8470f814f6612181f927af1b1c16453d582ee4bcc06b539b82b64e6a255c10502411296255867709494f4e250849d0d014f461898249073d4f3e34e8608a79b056410f837aa79703a401a8047020a1e743e2818d023d4f2641c8414a12b041c0bc811e89a3118c311869b212a1102265c4cb09a145e6361878e85bf1e7c40782de8fcf17647f841f3809206fc8bc81f30f521f9c0eb53c7882221043da53c58cba4f0e03e8570a78301dc2b853bf825e003c0f853bd88c611129ddc6750cf612a2991c6a326454ee642087cca76f05942b853b58daa3fe28bcc0390c6a45e29d9c7430cb9033604780cca763044486250e78d0a439a9d7c6770cfe0a229d6c36f07e54eae1088039008e05148a353a98ae21c8c38153a785a20c0a3d3c8870f4d4e9608a8702a747041408f53a1823e4d4c452539f866e04a23d9c21b03f5017e030805f00c607543f787cb0f664e7608e800901654e6e2968138a7331d0c1bd5397a68a047a9cac1070302047a9c9c7bd10e54e4604c80bea71f021c8d080b5271b45fc3dc538b823a4d4c09853898e521e229c3caa5154216ac557538582de1f643d55383812e03d406c4779a002411c3bc53818dee1bf49bfd0dd26fb40641c050e7a1ce1d6a9bdd10526a14de60a1937502121eec3e98130a29b010c8a64f9f906a1cda750cfa91f3e1744750537781ca038c7445375811e46829b9c0f101ce34fa7a6c45908a63d329b8c715220243b4451509d88be42729b7c23d0d014db641a88d2a6d706fc0ea53698efa4d9e81485e0a6cb0edc9b1c68d0ec14d8611f839ca6bf20243b0535d862a0e7a9adc0fb01894d660ab813aa6af03dc06d5355823a4d4e3e287d0a6a31b14340534f81ea03129a6c6b70efd4d2e408832687b70f6c12291690e020e829a4c7050ebd4d1e1cd839d0e0219f43c453458f621f2296cc3db25b14d0e3458760a683044409c4c33860e0d5a615cc3309aa30aa99fc67d07414cf60e7840f0c1d4cee3869318a6731b14395843d0c4d4cde18388a8a66b0ea445553338d6e1df2998c3bb25754cbe38788a8a65b03fc0dd532b87861da2994c3af07522902993c23b05194c9611d82cca64708ec3404bf583ce0d1a5f8cbf109aa2fd2990c3910e054c7e8828680a63b203440e836ca6371c2491053198eb620243bd53178aba4c3296dc78b0f1a1c0496d52fb8e561c0a931c7090d1a4bea92dd1e10aae498c92d53158e421e2a964c6cb25914c4e346875aa6230f5c1dc878d0cfa42aa987c72326094bce1ea92f2a61b1c9498252758e1249d2806c1e7201a0e62985c3070e124be2984c1e706914c1e390930586e61d22981c67d25554c060aa8136a5ff079c30452fda1da456a8b0c71d03de456c8b08354a5f70ecc3b152f98bf21c7445452f7861a0e6a931c07524c5428635c90a0a5eb092c1ce52f3848a4aaa978c3b50e121d7a977c13d221a044c1cd47a58f4a22fa976c0f1229345240d552eb880e1412974c70524414b9e33f828ca5cb0c2c1c152e382b604ea5f3cbe718020e9c61e4be7876a0ebc5f352e1843e080296fc07900fa06ea96ec6310c114b6e33e8398a5b31b2c122885e969b2d341da83b117052d3660083b716994b5e0b192d5837601e41bd52d3872e1a02968c41709fd4b3e1868342a59b0a0434052cb82ae04da964c3d90f1d4b1e3e2879ca58b079c961c69d0c1d4b061eb92b2a57f1b3434052bda052177a836d14b0b2e05d483652bb847e0e6295cc30d0e054ade46887950eb54ad605080dca56708fc95552b181364192957c1dd0511483623a920ca5331c8c94c52ad91921f740d052ab877242aa954c64123214a9e7fe867721814a9639386c30f0d49461ea9250a5470dcc3a3487990f221dc3ca900125431d6c32f8776a53f18c43a2529d8e4610f48f0855724f14a6e31884250c4d4a66320928ca52f11d491c528d8c4e18b433a86c721f24a340fd52958c624a4e2a18734a52320243ae528f838e07a2946c1c30c114a2e203843ea513165c9209191084611a42b881610a0d4a1e2c3922109aa483e90788c8a50b1d748ae8382a5071b0c393846108d2189a068c24701a20b32940cec31d7612cc6a3527f844207ea93ec1cb03f549ee8568331025149e6381853f0226497293bc425099149d61da8762a4e7104442080648ecf1a643b35271a0921332937c8cf0e6a49b643a88b0a4d710742cb84fea4d33b1475d85171bfd498e392855f010201fc03d91d320f2119c9315267813e035a932c5690e91498e282853f021604da930c79511652136236884ca4bf044492ec159026d496e39291dd02b204dc29c802d08814966116865ca4af0b34167824303fd4956407879ea4a7) (q (ReplayFast.packedGroup 6 0x1246a9804b1af600142a781cb0a5a01f40ab81ff00aa351a002c0491aa6012c6bd8005086a05640ad907f1aca360431187331b11001618c800500ae10d409394411a5a218c3e28120886b10d40248d53009651346bd544180ae016c0ab815b1a8e3604a20855091bf012c6bd805700b61424296854d1b0110d621a804b1af6118422f8504886b01fc0258d7b021610d46b2833111bd10d60258d7b08c2020403f807b0869513609c802d27b61894221544b88f6133a21ac0491aa6012c6bd843503fe00ac0e588df8a9e04e221acd810092354c0258d7b009e188c31294431b124f6c399813911be10d4041454f8a6e1c0a02ac04b1af614dc9ed85091b0251040248d530c46362402a873324ba359202ac05500ae016c2a754498fc606ca83fc07f00fa41faa23c21f03fd511608581550271510e31186250e8951062ec8d7ea87f070c0f44ce181fa4192659cce106a632caa1ec31304920e62a1dc62f24fe189aa1cc60f044e181a5dac4e309b22ed2a1ad14b0b2e50d2767c6a3051d38067708ecf06a63802a1bc17525e950d600d830d20da105c283943382c242429f9c72127e550c634a80fb095150be07b9266a85b2a842d58aa4a8570f5c88754298dd60fc43a654278e324372a12c72b2571508e2ab930ca8431aec32286e2a83f0ef48a8541d8f7a1f6aa0dc6bd27e5506694887768adf1d342b6856f0ddb45bc375c6ed0cea1baaa0bc6b5145d233e2fc88cea82b1a4c860541382ae04e2a08c75b24c3498439a540f8e521e2aa06c6150e6a10942a18538a81700ac0fd41f3842607caa04c72707ae45e2937c6ab0bf218cc937540782b204eaa02c875117d500e463886d0dad50061eb9314a1e3160c24090f0a7ff10f43958538a3271e848c953fd8d3a0a329fdc6770af54fe604c839ca7ef16643b753f58d924fce1eb8788a7e3234c41a8734a7df20b446c90dca7db16cc2be53e9a1ba19ac1c053178e6e20d444f52298e56189a814c63f0d761b8a812c6bd2259403644987f69f3f4db486e47878b6e1e1a5e1c6410e952ef621690eb0b5a235442984b897771c844b54bb78d521a1c27186d6975f08cc1c04bab846628525d4c63105a61b625cec423234d2e360f3897b85120a3c17d80be8de719fc2bd452192f6148434286f307460edc1da83af17162eb459b81e70d3a183c2118ba90b1a1d6c3828bb10aca0dcc9828b3d8e020d02379c5210d0a1d843ae85850b1a1bcc3828709167a4a5c5dc8bbd209e15941b98bb5262e4c3c5db8bbb21d610b42d6922892f71a144bd83a30ec21d742c2858d0e120ee459e497b92f616142c69297153d2cf694b8b8c92f7148434287610eb64bc41db870512f62a6259cc6030a0925ee186897b16722cf42b2837306821d343018b9b8b2213fa59cc30d16712e5631886d917230b4c5a0c1e70d3a0a2259cc1e714570dcc1a0497b861a28ac5a045218d0a14844fd858b109e1d843ad83a3076e1c144bd8b4117620c34515c23f0d3a4032514cf9f11a525ee38287091729148629092210d0a161c3b083a30e1227ec42783b7145225e44bd8b8b166e0dcc0f3869d0692183c1a08127024a106c210830f00624764120828894532a641d1830d06e60d041db81e714fd148e3f181aa8a43148c290868524822ea4516884f8b160ebc3b045238a421a14291884f0eb61c249208b8c909f1484427497590da1b62291c5210d0a148c3b0884f8b16490451645238a420e8c4fd83b7061a0dcc1a0924103ce2ce2290c5210aae150c34286a912ea28ac5c88b9d0de61bbc29183cd109e1d842c58a28909f1bcc3778523075e27ea291c543175616a495491910eee2ebc31888d511a6221c42788b50a460d4c5cd4b9d8d0a1d6c2c589fa97232ea41e68b9c96771c241d4875c94571a142c392210ec21bbc9f686a9167525d62b585210792155c2a18685145625d45c8830d1786161c3b083a3215619e41b993e5068613ec3034bc397861d842c58a2c97870f241d189fb21560edc11f8b3897231aa45c88b8d0e2e16a459dcb3b20521dda4bac521079215ac51585570d0a1aa44fd858b0ec21d6c1d186ef0b2e2f0c3bb88d510da2a644ba93e89463438c3bb4a2b8d0a0c6438490110eb648842c2858b145a40948a5850702ea05cc021841711de28540188313266114862ab85430d5228c45e1877d11ae1e5c59d85210b1628b4518856b14560c649f59025a122452a515c6a90aae28c45e1877d11aa21b4515868527d625d627d803f23221a6c318873d27ca183c36b90ad061a071c26c8975171e441425145218a86155c5188bc30d521df446b87971676234c4278a2b0b8a1a143b0875b07461bcc37787090a424fac27d869b08ea128a290c543176e14845c6830d0ad215ac81293a927ca13ec5dd860d1fee184c8308f209677138c2c385da946328ac2ab85430d0a1aa42c284f709f21d843ad83a30dde1c2486e88d511ae21b43cb8a31076e165c81284e30dae176c31885a917222cec0f3860ca7d30c348154a31874613e42c285431462138c8128a27061a4f948c85025971a0c343818741068528c62ed85a9146128ae2ab85430d0a1aa49f487610eb61bbc38490dd11ae1e5c51584f7204a138c2ed93ed8b522eac1d78a30a04b165c9f792c5171928ae35490dd11ae1e5c2a18bc30bb6138c51583af076e) (ReplayFast.packedGroup 6 0x51ae0a4946aa937117ca7d548b8896526a93ec70124f949be38d926e8ce71a1c33953ef8e324fba1b5c15306d5466608491988b63023c2d8546d8e1a54029f1c5cb28d94f2e047948aa78b03849f1530182864f2a085c10b26012ef635a8bbca70311a49e246678cce4e02809c59d252d200635688008437086c809555d86165572aadc6c32ab5509e3549426a9d3039ca74548d81ce5232a6fc22129bd51f60a3947caa1311fca8452558d2e49529c7c0e1271d075610881d4a76708b49d9553f88c654faa7fc47729fd4e661169398a9b70884a6d536b840e4daa467c6b1119d40a63489028a6ef039c9bb537381e64dca45ac715116922960a088a491471c5445148998ea6226244bc03f112d513607282e3289a202aaa2c0f52a89521604b9484800b011400251798e4e45e2945c45f251542e60e190b8a16b117c85a53ef879a4fbc864555d84660f341c0555b8e4e50ea95bd2b7284d54a61889528aab34a44a13532785da4c9aaabc82d11961d7aaaac7212269554e8238380aaa30f5c42f554f8b7a4092aa6c65f0cca4dfa8b8c22922e1552e11181e8aa9311640798792911f20e44475547a2de1972aa2c09727061b3406b436b8e660daaaa1c72b0c59550602381470f410b1612382c523f954fe3118440aa7b1afc373953b8cee133aa9cc6cd099954de083814d030a047aa9ac6970dcd001e0038410aa6703f4a82553181f2499a15ac027056a524aa97c67d0cfe134aa96c6750cfa0a22a95c0a7014a1a02a94c30f00611ece0e187b2aa4f160ca92c1730061204e185835b10260e028d6c7292359548e34a847123aa5486157951f81f24122a8ec46d0921546e87286dcaa3349d418387a4a893038ca2454e3a6ea0424a7153c1a3161f3c8d08009025d0b3e03d93c0858f0b3c33e82c685531ab415455178bf21a9c449476f8d321dba972c8d1202e4b92a8ac30d077240aaa7ed4fd094529461d68a50aa27101c3818313006154460ab919caa1f03dc91b550d8b7a15eaa85c2f322d95426014802d02ee1602a83c0fb2a0b026483255038d0a2ceaa80c705283153fe05c8241015122ee11a88baa9fb1a8c83284a4a8c30414a3053a382824e8aa7dd07d251553e62998138a9ef1a4430454f5891a066ca79c08729e5406e34d901aa9e7038405a54f184de1a02a77c5c90b5d53b601d8453228d1eb63d680b4a9d7118404154e9811e5232a73c4c52705539624184ec85231f940d64287850e19e414854e3a05a04baa70c1652905537e30e81fd0d821972a6ecb392733059c9cc54db8c4607faa6cc1812991535e2318442a9ab10d40f454d3893e02faa20d4410355534607d80bea99f0474a66d0b303554e4e07d90648b63039c25a85c923424e4c2d854cb81da122405a54c9811202d2a36c14928d9531e24388428b831ca42e0878ea333050c8cc8130a98b051410c812f29870daca37c8210fad51860a0946f28c1530604380e1234152fe32794bd8d221b92a5dc461087d52e63f081b4a8db0414a3654b7890e1042a5ac7e1036552ce04b80f5017d52c61139078a95f13b442c8857106e462c208800d234152b68169374a95725644aa8082a9531b243c654a78a3e4e82a52c0991ff5528e00b801f0105071e0e38316a943005400e8082865f0cbc38148a7914e220c30c549f801202d2a4ec7250e46110aa4dc04b080249caa4cc6c50c51525e19d9252a12b052484a549586764222a49c09b013a1a02a48c529290d350607880e71a81523e15180caa87f086ca1f548d89664682a45c29b0195517e01b945ea91300dc0a6845928bd167e2cf876aa90f056c9a0548581ea4192a41c03d01f6020aa40c7db0f6202d2421c44b080210bc208883910851e3e364878ea8ff1c143ae52158b824852157c2af05721a02a3ec517026151ee017843903f9099603e807f0c46197212dc25b0cca0992a3cc5e7037551de3cf947590420d9a8cbc14d023e465c2a55473898a48daa38c5570a094e860a08105030a4e82a37d353023d237e07788dea8db0644a35c1ad2166047aa34c45f098a4a2a64ac08f019522b64568c9502fa32829bcc0e326f1519e35484d71779519618f814b0239518e0a09461820a04baa2fd1470f92047aa2ec0f5012e035aa2dc041007a0a3aa2cd1470e66207c1b65177837e45da9cec7a10f3a1ebc3e2939ca8af007403380bea8ab1f54098545390de20a41c354518262466c2a5544f81c2451a02ac15500a951368c580ca8f5b1eb40d654418fbe1f3c09753df804a02fa835c049053641aa9e6c143026123b647688ef0105495617c822d0dc921060328841082941fe0ff82c891bf1e84a24485ba4aa0b723d1c5ad15fd016e354870d21b9001602380051a6d01663d1854a80af19d433c82cc800b012c0248d7b1aa6015c3118625000a1d143a3852d27bd00160248d53009635ec02b862527b600149cd8d80800b00140248d53279a35940258d7b00ae18949ed86231b12184402d80590e6618f442d886711be510409c49998642153e0948d2c8a6f50fc21ac69d0c0d015e0248d53009635ec02b81ff0056072c2a7907f0271015e0248d5320c235240258d7b010201f402b8d810a5a110c016813880af01246a9821f1aca08846c4807d000a150c399874d13320c846968055821604a2002c04b1af6001429b93db026e)))) (q (q (ReplayFast.packedGroup 6 0x55963978a772b3a5592b4ac07900ee0deab49c79b2b495a461d58a1084ef1a548d9426784ce09dc340568f830e3352b46c6b517915a2e34b91b2ad1302c41d58cfead0f0f741fa42b187fa0ac41fb47a78bf21e9c8ad56858d521ad45814a43879a59645d78a4291771adc45d568395ba4ce457153fd847e4ff2b40c3b12cff08c416a95a498670d7c6194bfb97f657d2b3ed54d252159ee45f866b208e4322400c63303de2002b3cc2fd168159de11a966ea4531b1c91456758d761cac31f8626aa471afca9156738b7e4022b38c113027959be1c0915d0ec51b9e35d86e6acdb1a843b654fb8d5253eaad5c6c30e4e56aa8b1c6cb22c559ae342875aa4db0d7c93656699f7e39041a98f20accf01dc181566586e245bc3745663886e1032b30c31502e60e6ab2fc16303754d2e9a588c4acbb0f44b02564785d2591ab2dc35f2b35224e449805aacb30eacaae53ff879a0c2c2bd85810b4a05ac9ff877aacaf08cc9f75255844a54b492a565583de209c40a8354aca700ac0bb56518c661c4c86888352b960d3439b529b88da1b5c94d84b8836316ec21e901e835f06bc02e81b0abc7487c40490ea8487090caf1564f8c66460e44c918322b5593644282c70442495ab25c3b325211b9e34886e6a56f1aa495b5649a0c20b22b23c23b168159162de95c6ac871d4c11995a388da568a9ffd019071110f6395843d27fe59069d88540ac7f19ac1c4563d84420802b1dc1ef2b9558e63198614ac6f1c3489d563585fa482ab19c09929a158c6184832aac5f05e46f3537f879e1adc11a937eac5b54ac0bb562b85aa1b62a86c84509d94e2633f82cca30f4e2433d950c9127234480b8bae8d731ae42368892826b461c09a56298cfa0a32b13c6910c0d55c6ab795710af5589634b828cac471abc30c5621879e5812b0fc4752a19555e1d495568f4b0c243d28b3aa8a717e4a29561d81ee03625f9c21d06052fbe5f98beeac37543433d95f4ac333eac7d887331ed1516e33f847f0902516c0184bfb8cf6583a5f9cbfb09ae2fcab0bc0c32afa02742c056158e521c0aaddc7290b7a54342be84812b75584e1998702ac23169498c560f8b7a160ab06c041007e0d1a3c7c5bf0f1d582e35b9290900717e435981ef1005582631f9338ac0f07bc30c46678ea2199ab02c6b721b91e8e3d18b0aac071aa43429290ac031b0484246ff904e5802333c6670dfe22a4416960191a64fa2333c66f0ccd57fe06382aaabfb1aa4a365557aaae22aa890c6c1224155863609560aa47548c90555fbaa5656eaafcc7290b7a1e2aafbcec91bd6063468f55f58b7a44b2af9c3930d011b9e31f86e6abe311c42535355820a05049aa4cbb833232eaaf7c6c30c4d57b602180410c1d4cbe23a84a890b317e499747c78f8e2162af5d493018557a638190f5861e43d2af3d5290e055796aea8afa8a27144c45455e383f22ea2af0c24507420e7418983152b1619ec240847f2b12014401855df88b61e82aeec6cd099d576e20794d4abb31c8c31355d78e021d2aaeac69b0c11213634586b91099574e02880530c5d574633f828a8feb07c43fa87d4ab331a9cacc55cf884a1862ae6c1ef1141572e35386330e1e185aae4c16b0341571e3948538ab8b139c07486dd2b8719a424b47ad811203a40bd87aca6ab4d5409755c18c661c3c39b55bf805a00bc8db55bd89ae5472addd3a502ed56e645c8887119d56de35d9534ab6b17e4358886eab631aacad852038d9a480aad9c6cd099120ce41987d6ab63135c36b55af8d861c9c31455ad808200f414355ab83d618a2ad4c029005a05da841c69521054cde3899336ab4f1cac8d555a581621a3c1304dbd81fa0302673cdbd1cae06046734dd79bae33ec0c68ea2ab471a3c43755a18332066c751559f847e0c341df839eab3b29dc53d863314e9449e3559126ab3707bc93655998c661b62acbc245073940ee81d90f1073d56565928ad703de2ab2ac9c1cf06515646a4980be851f25ec04c828e9c8f03f40624dc18cea19ec2514da19b8236840c88e46ab1f1ab436c558d8e4618a220cc69b0c0e10643044e8d80ca21242764e479b4206147234da19b2605fc6d04e5b8c62073c3044dc19d1a37040bc8e5a8877014c21d8030a4e319ec2c14fd3885a3f4a43ac875113548de16482c70d9a48da7bdc67d0cfe49c27b8cf7b1c3a147c7b8558b87221602ac4c2c922ae0b42862d0a7218a1502ac3d4390cba181a87cd0f903f949b638786a70c66185c9368736ab0b43e4ac1c609201e183aac0d03b21e20e8220cc1e1083155fe307943903d155f604c80c2aaf7224c44d557985fa55de34b86e8902f08d418581ef06aa0a944038816a55f3b9c12c8d02847b08f49574ba98d8e0b245d48628aaeb18c436c5573a80e04ec0aa8342a1eb0c4487a8582aae31204018556f88fe15eaab6c47521c155ae35f85b5099d55a634b9567847e0a22ab2ca2900b5514e11a86b30ea6514aab1c7210f11554e45f866b2aa5558611d86970d01557e231843ea1331a5c23d9098a01b0b54118900d04c14c5e98b86d8a7f3009c11e897a8137030c04d93f8a6db0f44aa3936d00b51ffe3ff88caa5234a4486e55599676457499a4baf86120e945d7554786be1c4c39b55018456551a453c5f9114d537611694dca0e717e483952b78d0a4adaa7dc6852ab1) (q (ReplayFast.packedGroup 6 0x221c47949e58b0a4c643f785ab08f628124bdca390d164c643f785ab08f628ea476ca610d164c643f785ab08f6299a449c59707111fbe98c875b0b4a22fc2c19001208e224a1c4c705037e0f34389830b0fde1a2c2c39221263222fc2d29001208e437433596a307111fbe47682e12d5a0ebc415871312f6298417e81e716824ebc3f7497ba03a23b2479d15b14bd23b617096ad11da4ca2478d3ff0af61994b0848edad5a0ebc1d48a3908ea1c4c9ff82352c02289a475d191084618c494984fe912743740b5963e90d71afc98f47ef845e4ffa170c713079a06fc38292b700b6234c41a88d510da161c2c286850d525ab41d483af10561fbc51c8237a4824a548c841bfad760f34389830b0ea60b8402d88d311a2204440a88350f2a0d6c11b886b06be1c1c449954706ae0d5439c86310c7618e40a381bf2a062dfc34e91910c12313c0e78329020a517c8cb84e70a1e321499b486b846e0f34170805b11a2405cb5d886b11d62dfcb2c8a7091d721ac1708237079a1c14a7d96c7075e287a435d6bb046e2c7411b8713079a0b8402d88d510da1aa4415870529f61a1495b83af0b0a28fc3f7c4f5045e19fc9ff4791828e514226ec4dd09710d6e024804706b513d65ca92fe847313fc281841d2d6108de17087ef11d61c141e692b70b0a53ec1d7868500b623443ca8b3b105608dc0b5914b0b0219dc33f848112f6079c4fe423785c21fbc4758705079a4adca7d83af0d0a016c46887951676405c46a886d11a61aa4415871306161d4c45d8389045e19bc11c8237115213d480e904f2c8e28b45178b91224d13d682788f111e628ec51382e911da163c51c886b247628f427a84f30f2123b6338822f10da212c34e8289051a077c0f280ab11d923ae38283cd29f60ebcb6389f88fdf23ac17087ef105627940b58a42971b52cc2674a438b22452c2c086770cfe12045c649e591d60b843f7830b079a016c46890170712199411788bb11aa21b4b5d882b209e591c5e4901d16822efc169912691d70b84b5d8a11079a016c46890172d76596454a47efad7623ac4f28707079a016c469830b0e260d7c41a88112a8e1ce431885430b22199e34e85030c120464ac941bf91a620d439c8811074e0c943338327037e143c3f749e5ad762b0a476c4d70dae125431895da91d70f3402d88d1202e290c54a42e185c22794b5683af14191d6611d86c127060b2c830863f2a690b864f282e12d5a0ebc50442e1ad5a0ebcb6382e12d1627e2170d6ad075e5b1c382882b079a1dc4389830b06fa5a4c17e86972d0e46f41ae92550b220f747df8c811e920fe43ac81b70372036c6ba80e5282e235446996c9102a20d447588ed05c20d541ab8739089220341049540a82f4374b2e9416ad270f343b8837d142a164411a965d27fe235423a8a1b0d160f7464096c893cb2794b5d8b2a93cb5aec4f28b1d10561dc4397837d0b225a9417e86e72b925a4c0ef81e722aa16043968703274a0c5ab52d6bb15292796b5d87132d4a29c41d589e4ad4b5a9411996bb079a0c2cb6588d1202e59641c48a6302d6452ab52d6bb2d96235446890172cb2413cb528a68ad975aec1e6871321ba1ad48278b06ad9308d4b62846b27fd5b1e1d696acad8b1d4c35b823510dd5b0e3839546ad7f1aa41e6830b0d0e138c36b86310c0e103c24d84910ce24fbc0c3838898bb234480b965911a6205440883cd0e260c2c1af8707074e5afc193835506ae3174192466984822d0224cc2332cb20eac34780b127de20a4334884b0ff6126499ed33d04c55b063a982330d1221bab5fc3cd0e260c2c1af8707074e1ce441a86fe97db138c5f656bd8b564442b5dc82b20a95ae6ab083dcad6b119428356b1824e020ab52c6b52c8617e48148a74ad2719ecabc55c985fa317ea96957893cf08ec144482b9056279c1d196ad2d4e5ac24f3c3a3079a0c2c38989e70dfe20d440a881106be1c1caa38327064a0d5c1aa8739041a31762a381bf0fdf1f5c45241bf837e1fba4e9c5470bb520ae1be96a713ce0e8c389830b079a5534b56823327de19a435786b52aba20a4425882b0fba20b446c913d13a616a42d289d588f6160c589843d1649274e2d2824f0b8a0e8c63289d313aa31749138c4914d20f1c2c480b125f6125c87a85d12b91279eb5383a30e265a94b5696b517fa0e8c1e08b7f14e22796aae882d11b244f42d2823327de1ad462f882b0fba20a43fd884b0d5219a44f389e506160f34aa6937f2d5211ec91385850b06313c0b596930162098c0d181a1092e1264107814901de114c92356b5a09e1c4c1d196a72d4a5ab42c896b52d615ade11d86c105da0b22b58d6b115855ad6119955d27de4ffc41686af0d6a120423f88d918ca2fdc4e989d52a5244f497d91eea07b02c4347903cad6714f439590b4ad630f0454a56afa16a1412b56c7132d594b1e9638120ad5b1c14b3d56a58e0e5a92b55c633119d5aa623d93fe8fdf1fbc0eb51198e72046488c56a78b321d9ab52c3a30e260f3418586670dfe20d440a881106be551c193873906ae04140a0845d0a1e5142b51c16b0af95a862d584d90bb55a5e1199696ad3f1ad42d6877ead2708ccb499658ad1b1adcb46567b86160f34aa6875d2cf659f2b4ec5ad14095a6eb4a83fcad3308ec16556978d524fbaacec6770cf61b925cbc3a7172d) (ReplayFast.packedGroup 6 0x312638e8c488dfb57fc26946fb85aa1bfa378c8bf0ec11986892838689371bec37886f70dfa1982249c49b0cc6124a9bed6c7117d233646696ed0dea4df2b76d0dd0dde2332b75c3ad2ab95ba61e69426adcf166c2c056e58d0a1d729f4c71927d146be31786290816557a152c3cb105607bc8d782a4adc71a14aac516584764592b70c22d06f55b7e189824907415b76a4980bca55b16ec9135263a55a498ab6dc41b0a0d432e35890caadb311fc20655518d7a5542b3ec58d0d1649d28b2c6cb22c959b6b3986c90b7e0e3c3c6560d878a59b2aa9d54d2cfa554c3ae4397861a58341cb4fb58ba23ed2b6bd15d0e7541a611f83bf20d15b560249176ada71b0cafa56d18b0a48221cbc3972b3d454e3889152ad9f1aeca1d53278d2e4c9a0e2c1c504995036387940cad9b1a54784c4751e110e5e1cb92b2ad97201c86756c99d8a064c68d56c7a0024422b62c6bf09915afeb5f85e101de03a413056bf81e603b413056bb8162347a277c15101e213bab58c3d113fd5ab656e92f315415aa621b84c8ad4b04340bb556b88f655aa5abc3ab16ad5a7e0df8a4ead2706fc56b44a38d46128a79ccae925e62ab23bec8090ef93c262c984a297633ce46b5829b1e112e8e5d183cd17615a1e17986ea89cf03f49c842d785ae139c36e567b8d521df2154c2d50551597654992c115cd21362c6884ca99f0524a675655887250eab23c7192cf54b4e3609082872f0e5c969828f03ba43ca370c6e10d0158fe02580491b59588e35e8786ac231b2c3c455f18e1e1a143199410a80b1a14ae594050eb557be0a29476abb72ab416a8a9494531c345149636ab9315943a455c585fa570e32786eaab4f1af4a8c55a38d92132291ac09f24695686264959388c2110aab2c10d013e05daaa3c2fd2c49550e9238215042e1cdaa8cc6910c9e1b8aa89d345274551462d494358e2e44ea460c4d90d0a176c460875aa82f1c343bb51ed8e4a155c8f653ff8aae14f29dfc21d03920ab40fd5177840e45da3f9c7d30fe64efa9fdc08701954f2e13c9532a76704ec09b872527b517be2c8857d0bde4ebe0ae9090a7170c541d052c7829a041c96353378f9204826d0c0c3018a55f4723935b004a01dc0948da0a65741843045329a44e40dc75c9240a63f030cabe824b073d4afe012929580ee04a2949c547250d4a2612292bea4ab570c36b51b5901e0b7289ec5d10341048e8598122a24f1a543745119820a517a869c6312d85429e0c695a086d708641b5507b81ca4f2a011c023286940de80992889d8f0f04b234de98e2e5a7a6d6c7152c45320623493b298cf1a4c9954c658e12546262fc0532a25279e17489e698bb1a543724c558c7e4642627cde91d8e36b40cd8cd298930c2cb2a882a97ab16dc9fd4bcb8cf615ea5d5c23517552e6639395ee972b521484e95f0972316dc9064b81874a2e1a5a0c4b715f929d60e4820294db1c9c4b54a698d7a55e2531c22307f9297e07795c49487524c17e8ce0947b0f2c55446998d3257b251dc1e718bd28e626a951c944f0ebc94249e5a2ba20aa4efc6ab09b21b5a4eac6a70dad25ee1e58b9891e71a6499548f18e521c0c2a090a711db056c45dd3db026d224e5928633165520ae18591b48eb304149c5473b846a0e0237fc687224d126635f84cc87131364869435789b21b72170c4e30d0e1b720dfc6ff227a169491396bb05c20d5c1e686ff00b6440438990dd0d6a06fc89e85a90e7616941c48a1113aa31242c4869109311cee5c18b8116f258245be46ffad76234480b835705c22a54b2c8a108cd31aa436b45498d0e2dca26ec6b52b450e2602d8b2a86b71b1c84243578d3a0e241ad835711ae1e5c468901711a620d446a886d10960b840df96bb10561c4caf68ac325fe079c962901d0c62103c20d85490de219a437f823511765aa40b584fd203e2fd41a4835d06e21cec26e854713bd1bfe34e8a33177e1624b5f95c917a919a6318886d110e212c1e6830b0cd24dfc45d915b0dfe062c0be8759189231542d5863f0bc2136462b4759ad7e1d643f7c5ab206d1d66632863f18cd1bfe5318a6914ea11b431f96c50d0e29da334ca33177e2f242c485ab09aa11b4a8e84930bc2064caa64549a58a106c97f863103ce1a74af687370e6a0d742a18547248a0d2459e812709ba013c029853f13bd137696292ff08ce54a48ec866886b70b840df96bb079a1c4c02d90dd227a59745ea968d23be16a431f933917950d5e383835f05c206fcb5d83cd0e260c2c46a88d310a6204440a883506b60d5c1aa95470e72051c0f5820d0c6215242a38c5d14da28cc8c886b7117607bc3048a6302d6042453a81cf203e550cad3832914d2109453b945f0b5611b426e43899056591c17096bb15861a7411d920305c25aec1e6871306160e2446986ff21ba0e9c35a8a6887131c1c1af882b04760ba414481cf051a0b84b5d83cd0e260c2c408881507120c941aa8597074e07aca59907b0eb255921c4c811106a446419442e1837e0f34389830b0e0a5ab4b6383af05c20e2450d868b0b0e4c643f785ab08f628721c4c7050e2611d444985970711224e38287130b0a489c2d2913d11a6197e41a88ea87130f3447842e1ad5a0ea41d78705037e20ac1e6871306160b841c48585112623b44bd89e50cbe1a2c86e92ff2c8e2354318863f145a))) (q (ReplayFast.packedGroup 6 0x473c36b86d905a60b241ea89b5131a138c8d2837313721c04ae451cf8086094401f9471113a226c3ca90010ec2473c49857b992aa1a34127804300820c6480883b30e12231ca7d886d07925eec30689550d5218c436c82d32f715eee00c80430cf255fabdcc019008655fc128801900e619d4164864103fd5ede34c894caf6b05ec0bc8caa927f26ec4f792f320222652498c955127e24e4498493f92aa456449f49398b5224e2bd9d4512f5a26a2bd8c6a90d0a5062bd7c5910b01094612897ad8b225e52abdc35f060e0c9291fc047247d2716bd3880925d10946bcf97a312aa1d4401e80410086271458d89c90c1e5e64341869d165209444b749c592722554386979f2f4600f402080430d32183cbcc97950d061a742c2957b139a25944e2870526261aa487388c5117e0b4c41a90012e421cd42e69636aaf71d4401e804100865eb4bd089ef04a31aa42718d191dd23f2464286d7090a0944abd57a18e1a00fc021870525d2231441a97a0af5b25c44b692e90d525eae2719402af53010c020860caf4f16aca0b57a58b561ad4a0c57a3807a010c2cb84a4af435cd439a579f8082010cbc557998082010cbcbc6910c1d25564aa97992f2d5e7634195ecaf371a143b05799807e010c91197950bca1412bcbd05900e200fc021807520ae1ca42b88504af2b00fc0218506af2732846d2817b1b2d37360a78dcc9fa7169c7e957918e5214f2bc7c9b313360d7c4f9578d87b217029c6c08701c24e349fd496792ce25cc2d48968af1718c43065789807e010c2a9850085a30144026867f0cf60b425f9c0f917e5380e12a8e02a89f00d4022944eaf0f42ec99281faa883050ca20578584d64ac2bc1c5bd244d1e9e38e87a6af0316442db8bcb0f0d5dfe2c885f0aefb007c094577b86a25312bbcc1652eef17ac0dd57758b3a06eabb9c5152eb95dc60ae9478aedf100421747f58fea04babb6d0950f8a1f840d7576b820e51aaa5cc14929724e8abb4c44d228d5d9e2289146a9731f14a5c5765a05a518aba3c0f92e8d46660bd9198aec705eca6457618a2e152a8b9c45909da45cc2a5575f869e5182baec1090f215d6e11690a4aeb30eec928575781f65d4a3acc1410eb144663d880b290af050488c40cd89da033442b57558b8a06ea9a0c15726815d4e0b281baaea303ec0dd574f821614faba6c15d03754e369c680b292ef0d4c4bb544d853a5132ba5c0f703755d2604480eb01655d1e15b9266ae8b03c40d65743809208343ce57418c621d1ab9ec6d921ca5b928cac22103fd296652c83b5074e311252cca7d075229625c0d195188a2e046014a25ae7a28929efd2530b3a4f7a4bdc97b17d5302e6128be30752302ab9fd73d170e28941d78b66ae7b5cf462283b714b15cf61d683ab14f95ceea509064a32b46541d983ad17d55ce611081fcae6f1a2c2c38760ae6b150c28257338e36185ab98c6790cfa1b92b96d72d2e5f39340c48cd4ae5b05fc0ca8cc8ae535ca46d7819519555ca60c897289b5b14f429f85a5084a36b2776ceed1ebe09546904dada2b243b46d6572b9cfa335412a8e90ae53066c66a57278d1a51fab92cec91fce17447fa57239d923fbc2ec8fe6ae433d6477482551a3154ee33a953aae3f3a9c0ca8cfeae3b1a743208608a697175c2ea8fe08ec74d2c3b1571b8aae1d12b8cc8b710a2233ab8bc68b0e0a18cca01921e8cb7196432d80829fb305dc01395709b073f8c6c184b31fb15c562168fdaae2735fc25b8fd0abe31c14af857119fd63f742598d8689a711ec269570f8e5240e2b86c6bf00a60134b85c47109992ef62368bbcae07346473881811bc9505e35a9416853f0a7c80355d38d861c9cae956f18c8a5762b07c3b52dc952c602094b0a73711849cd852d03b300b421f400f82960db440d87c50fd2048400781d8887b583c572843d2de22cb459585a52e0e5c061de90c2ade32cb4b7885a52e0211ec7fe8b2aae032c642d58b02a7f31a740ef93f8887b2b94b0797032de210f281cc04f00a6150221ecb2d0b4a2c642d58b03203e40e421e8b20a0732cb438a8947163216ac581901f02ea25140b98a0d204616140b585a515a640e4b848b290e0a5c0455f970b11a21e5490f931315ea4074548570ba2124bcc554570196521c1458c85a5076a4bc4183835f118a232440888350fba0c94b618739244e073c31885cf15ea182434e970103415c263928702a0730c4c81c90c4ae07583c59697032e0f2c3c2d48b18ae07583c596904f2dff2c3c2d68b02ade3413cb7850c58e024312b78c5a50b22154c2f7850309fe0c3497d810b2de117be2c885530bde140ab20c2e9051517be2a985eeac1f5bfc57251b98e524a94896867b2c1e56a4b20844100fe11848dc56ff87ae5bfa754c5cd1d515bfeafc96ff2e06169458c9705a3fe19ec3c657038b4e2c3ab80c0b115215bfe58185a529515bf62a185e2adf7144428b8e42adf302fc0628697292553ae19892fa9f1b014ca754ddb95aa0f445554d019f1a34040cc8ddaac831ca4b209644adef13542c38fe6adeb05649a056f38786167ab78d0b50a754f9e9f38618854b1acc15256ef8d6e2332b25c68d2c955bb61da9418904b0ebc41252f581ae499c97a44d38d92134ab63c5ab160957fe37a875ca1971c6c86555e78902579aaf4c5bd0e5257a2892c7150efd) (q (ReplayFast.packedGroup 6 0xec244845324e500563cd801504a201bc01e80190082010c039803f12f2183cbd1860d258a1a440fd899d136a258c18189bb05aa1bd44de864111f62b8c05881ef19bd1bd63cd8251007e25e40218015258a258c020860f0d2226ec16a86ad0c1a18c4bdb87051046439a01fc01500864b1402080430c1e00fcbdb86f52f4625844b287f912de226c1d788e6913720ac8ae90048ff32584185804100861834318879b2f6e1d3c128895f0c82256a37ad79d007e08d4bdb8015075a226c8d283050dea1ab416a88dd113a405c3ca87f910560e1c3b08261031223da46ec015234a1c041b997410db11bd6bdb83ad0dea00fa44dd7b7075a00fc44d889d11ba1bd648483cb105620b446586f50eb9242634889ac91bb1ab416a897c91375edc80b879510561d7438289b090471614bca48178b0a1d8237ac04100861834318860f0d225edc37a87050e762ca44148641110e26b48ad89ea8f37255400a46998ff6094e463876080eb08c41d595a50f3620aa038c6991b110056bd4801500e2459cbcc8019008601cc03a865d04a6558c33a957e8d333f0c1518f2480e31a644a6801507ae248c40b8685007e246c4a28914807f094448740338e120ea4b3b401b8cba182a00bc687053a0a8437f86b91135005600a89152f321a640198251131627dc4f889d70d5a1c24342801713d2136400d89cf2442231c43686dd05aa094c4b9401b8d3200cc4fb868504a2262c356803d0082010c25285852cd6231c43686dd05a60b544b986a31271005e48a8017118a20d434c803313ee1c242c88033007e010c41197890a0227d44f085432f3e1c4439a401780665e644f8869913ee2454384960f12110056019807104a2243c40b801500360b4c16a890b007a010446e4015802e00540bb9672928b0f2caac4817af32251200dc9152f32094440b801b130e26141eb89ad13760ea41528a6d13d5261e5dd88170d0a006c48a8251130e243c34283c90e1255643568251003201cc1eb81fb133a0d7c389959b262e2b8c31895ae930f0f2412889872ab20f5c4de401b8f1e01d4393801b0b82110c36485bf08f6132240bc8170d322eecbc748178d325e644f785bf0d3209444c486ad0d921e341e483d7136626fc40b92a513d9205e38e8816930313642168fd080e301c4037807300ea52aa4b8c35f1ed125a679e8cef04b23b5a4b3c18d02f232f2152c235054912160f790ca80671a64019979913de259c01f8043090a0b4c16a89712b5a0e8c1dd83c1137e266c4b4896d13e61c5ca3889dc92ff060472e4485806612141298970890b00ccbcc89ef12ce1adc3a8825100de00f40218073049e08c434483031ea233bc63c897d2f4622744e68485200d25f602080432bda1834341957492db0c249bf49698e1a0e8c4b3803326fe0c241e0899a92cf09440198699131124e6ae884a692030f3c4c648dd87760a1a019c25111ba00cc45f90012f4625f4884899e80672374bca858500661a1435480412cd61c2448088d510da406c1288041008625f44c7860d258a18c4b1589649203010c01f88dd00665e542c2966b0e0a2404a3886ef22761694913893928a22702480c0412036272246ed7950b0a00cc342803d0082010c48084e311ba3ba468c8967118e4ba4910876112da0964962896e92cf00cc48084e300860104354868512cd237648080330d5225a4a288251007e010ca3888dc92d3138c3428041008623544b3c86d2f161b5a480d7950b0a5eb40198685007e010c4b38b1b28e2240449c88d10f2a59f43b08993076e4b144b44939af5a276438b8033127244ea4b3d7ad04a22604bca858500661c14b3588bf200244244d449298b0e138c7f348dd92fe44244d24033af3200cc4ca870912525eb44f19221117e400446e49058e2e259a46ec251130a44244d64033af5a5e640198b291252010402189e32f165e82019c31904a25e644c288dd12521a2c01f803d00660064020804300e651c40fd89ad13b6442446888d70f2a1e5cbd685070a0a278c48285850a8616a42ef87612352063c0c981a9034e0edc26f8c9922ee326a4cbc6bb2de1263611a96ee919b0eb44664929af4624a24b6c7050e12265a4b3c5a90eed257e01f8041074647244af4955807e01041dc902e927f44ec498c8092cd51ede35486d884a7010402192c284a3094434c825284a30944021803f28e2255402089a50c1a406c8d38631133e26b4bce86a92f66235443697ad0dae138c4d4425380e2005c0218251007e51c409c895500de006c020807300ea1edc30691a70c1e18c432089ef0cea19e4341869d20ba110c354897104a626fc1ea82c905a626e2129c6a92dd2595c46a83ab10da094c36c47b78f6e24fc4aa8251008600fca3887710082183480d860f0c821a744b297ad1262259c4b488d709c61e5c8d4493f84a2010402191a70c1e1a744b647b7931a24fc468804304a200fca3880410f6e24c4320860c995f1914375493f84a2255402190170f2a5bac8d3893e931b1a3403880170086094401f94710272255400d804100ea1aa4bdc898d076e183432086310886094c4dcc6d911364004bd6893084a700fc01e804100860b6416d825304ae335c6578c9919b2112c42bc04710ad26364aa86a90d1a0944038806f0082010c03980752cae183480d86410c1e18c482e86750cf2) (ReplayFast.packedGroup 6 0x54061af87130e71522e0fd821f04421d1a409c8130a3e1862a39c227045a0d1217ac2f501a6269437449d58d0e138c4ea4033879600caa32c0d305d65a62498c93128a1516e31881eb1169515631f9626a8835ad42815405867207a24bdc97b079a0f445c54c6581d205ec63253fb84520894143499386820c3c0fd45239326148a9e3c10528c94df601a80eb228d4dee07b9472a6db051c2279760a6d703b4a6c47f58cee19ec24e949329a11fcea658489278d05be084816e819700dc0a480ef0f25002610487f30f76032c004800b0fe94d7e25a80cea6ab1c0499491910e7a49025c6c47b0b762e329a6c3cf26994cf61fa822306814c6e12283d505994c5e39186410e8d44963579124a607054ca3b46938d261ba294dd02d2981498ea4980c0a457188483046998d160edc2c6869904c5412e058884b0ff64cf4249468f8d1e1fec42580b12095476616a958ea39f106c0928030a39304a48d7c02b03d146a61a88c64a34b0f5c98193f2a3471a149af9450877f1c241df519b8aca46263908748a2fb193c97f51779972346c28b8d10a2e302640bb49638aca258c828449588da1a1c26b8494a1db233c87690eaa2df03f41814d1387a2344a8b2c74307f90efe01c8037075258c2147c69d047e0efcacf81e7203a0a3a847c145069e3434a37908e8cb70d449aa4015802a196a8b1c0152bd1457600a95e69f1b00547c65105802a56027ecc0151fb11bb600a86ec8473005411c486b802a21aa81dc015207543de00a9664a1eb0054ab850f3802a578221dc0150875106600a8418a1e3005487a50bd802a54a2849c0152a4d423600a950098bf005462f456f802a15ba83cc01521e141b600a937aa0bb00548365053802a48aa81cc01523b1403600a917ca01700548b75007802a43da7bdc01522093c9600a90f288e700542394de9802a424a6b8c01520f100c600a8030810700540414d5da09e24b2689c1ef1a252d7610482151df928765ae8b79075e28726a7c64f0e9909061468241047e05da603ccff04aa3b925d1cba307a20f3c6034d13a19643b46f44d0f84024b84110874c8abb15742f6477d8efa5b92686c145025d337e0a38517096645ca66cc4b50b9213b480594c099370ed493144ef88b213ba52fc68714bd277635689dc937f04344df49bb809626ea021c459008531e64ce87b293270d4c4c9498782ca261a632c109288100ce18480328bdf16cc2f74c4980725b524cfc0a5133d26160bc89849273135c49c4c3182ae06ea5f9c15728f129ce33d91ae948b1c24b0749f78e0a50124fac3cb189104760a0811c932b041c4ca49f388965dba47bc30d11ed1e6e23e879a93e30acc5f949ef8b7a5e424f6c0e31929134e2df84d293d70f648b249e981c24fea4e1c3d91385278e2de970e93c30bf41dd956893bb1a2480649db8e9e31924ecd52b2119275e33c8f7a939f1c1c9b644dd8ea213724e6c7092aad272e33b945a939300eca4549c78d0e56f24e1c23b22c5270600a8469045645f246fc21511bd0476082811c937f057484892f302ed26f613a9532937703c4bb449b98282041428f800d28a9010e2e68042936f0edc1d98a4492b34df490f48ff91fe25644db893d126a014c026847b099a1afc4a3945111aa23443ca86a52a72244c43689b9247224aa4dcc4e30d0e1b7436b82d50c62243481892ff12a24c6c48b49b7a04623fa4dac5570a05269633a8677099923fe47f8958932301a403381ba91ff24b44da89bb127a26442c5929711fd26464dd893d0b5626dc4da804d134a170c4dc89bd252e26424dec4d90b56014c94b89c72cea270c8ac88d10f2a4bc447f49bb927a26d40268587137526de49e89b5136e5bdc49649bb89aa26e64dd8d7c936f24b449e85ab1372014c02689b70b865c424dbd297136e26840df89ad139526ee0298fe709663f6a4dcc9b9125624b44da893d0b0e26e4034806709aa06eca2b83b91d7e34547d0819311c926e6033801d0d364cbc80e9064936b1d9c4a849b3837e249a4d8c58d243d26b6029804f0aae1c9429f49a982a2053c39c49a580a601346c1499f802a0924a92499d8d8254624cdc26d0502131c2608680932b060ca324993853208243f9498f8a524b8a4c6c159026e04ec29a93da9317262c689844f1a19262e22684591a1d192632490bc9313095c0c3974885bf005482941f38412011c0a3845d03e60b7a4c3d1130ae12616071976a885f33dc69187331a3500363de883b23420034217497d82960c841b349798802112c2094973806a03b43cf4833825e20cc1e9496f822222024b2c7252345214603d80790cb912e630a88510971258e8778961a75e140a4afc0e92ec5256e01b8035192d2556355886d10a6135c94d494d906a2054389835f2d860d5431895aa927311b435584b892470a7414d8f10923735746a782991ae1245648a8c6f0b1229f248ac5870b1a29ca487c7252e35242e1749325058e42e4a9649098d1208c416a825c91f737640c68cfe91ef0efc1a048e788aa10423f5d36b0fd641ea46ec0150e0240e4b31803091372c7c56783cd15c1208e91d93908ff3051c098479b848e035405446f589c6135c6184251848a0b22039c015010645c4115874680df1a4432786088087053428a854b23362292020c015009e462201fc34f28c500f632386e28033))))) (q (q (q (ReplayFast.packedGroup 6 0x35660778d58afbb1b2c92b57cb869a37da76ecedd1ab136360a48d8c826b050c09a81aa9dbb03ccbe54d09842e083c10a85371db9341668486d51a093d3e6d384f91d7d3d2e7a78f4a9dab14dc76a577b82125dea29bc2050a6e3bba7a7c45308b63d3a76ac21104323b5222bc03908ae2102704c04b00923822698c049008a34c2b65c051043a020a65ec6ad2d953016a60937519791f9e60287e6afb71224a6587af106e1052a2cc21928b13736b3b8dccafb33b0c0918de4a6e703c49b947f388a61fcabe9c14b029205046fc54d98f921ec4a6c4f5781e23d627a5cf5708ae3d2a8a1d14306d92e9eada8ba69fbf078c1b7834886d30d441b444519fbe3fb42288fd09fbf116c2268fde9a87088c114834899d71f0c3e4918b0f62530426b94f29997332c07480f119d5332e66580ed1d1134febe98d3f01c2332a644cc911912350ab07c4e309b22bb2644c0ed01ce32226a1cccf01c2350a648c0e901e2038c6485377af32583a6c6c14f028636329b9c0e31afd35669bb93731ab1048e0a4812303555f5e256928aafab084c8ba57d381d2038c64657d188d215c2b9ec5d71eb158c634287052e79529e7a98dc51eba397470a94a71ebd119e7488f5d1eb2175c2334985ac621dfa233cd611d2237144c28e5c880f119c2038641088110262c0840922b95f3e0698100a4c7498ca498067217902ce6e88e2319ee02cc6b257cd828a363a98ec24723fa0b2a5dad31d05b929be3688bb514de2ee2be5c0e51a853f562268fd4af93014c22f8082af8f3fb42eb8ff6af8b05240d545238286148a69ac0451a695f0e07280eb19115f060828132af7f4a2c28340b3810e02cabb3c04b2ecd001e01d836d1036207c41c8007228d5ef671d83511e35516622e94589a4f0a6414e8d26af7714cc09e508f8212423aa66c14902f2533484a57b98ae214249a9c8a526a64e8abdbc4610a5a056c2b85273807649ca99ec36f26795ece22984010fe553a619a87029e0312cca7487c113e53bde07687930f42462c3d794c109aa02d219bc3370e0536f613a8dbc9ddf3bdc777821704123c02777cef71dde08347984ef78416086410a8ef6a7733c0c1048f329db30c7c1918ed892f34ee44bc57ad9c8e419434d9492abbf0864aef57a9843a07ea01fc141069e00fca37d46f06cd5e8e18a90c4af272b241e88a9eaa27283c0588a92915b36e40c988ac988f2ca427184d9188d3f36395853e9f930d7c0f78b6a9c93060c0c38c969b733924bc94d2bac26183a004c29b001126e622684b1137102cea8980b2857312dc15c47eb9b7236fc6da8ca31a56366412a87ea9a173f247e68d1f090e342a7e6c489091a3f327e4cfc91a32123c7f357a19ac212cc7a9579fae2212d42588d7aaf3b324c2598d10af3334b42598de096db3d6468c8d7f1f725c0c5b64cdd8422085476b4c07891a12cc9e2496992d23374603560f9ba234b46cf8d8f1b760514b07497f92fe33babcac1bf14f15e462078492af1f0dccae45789882e00c2bb7c1ef13ed5dae44f89deaed31c0495144dd8b561ad434583ad0466419c3b086f709ba231abb1c597252d5d86ba4976114260f344ff5761ae925d841e487012c215d864fd83cb13fd5d261868a00ae830cc4844571b9d92067c66a570f9d9206146d755ff875a08cc34695ff070146163849184adef08ecb78c69d0d01233611988cca7d3411c800830b079a4fa2b77c59924114fbe11983ad27dd4bf697e9108a2bf19fc8af56d58aaa141215cc0e113710ade85485c305720adc3c456b5828a041418f8120acf71164bae54b7880252dab3bc14d02a2054c6d1539d806e4e72b3ad507021a057484892b322e1504e9ed94128f4b1d3c3d2566795a60d7c5944b4380fa599a18bc027062d2cde5a18b36accb072c0ff4e839a863a0c14d8e889c87390c1a98f22acc709545484f859c860d3c7c24e039c06384a860c599218219dc2c05647805604a2b18c7190e2a1c5c6094c0f8bb239c25bbc4e316ed2d9e1e583cf181d2cde59b8b66ac5711642a8560f86a2538a66dce9b1efa17647bc400f84220c840074ca7994e33cc1908cdaac0f03dc07c83faabdb1b142664317804a0c5aaf4c0510442020a3d3c3070f4d237e0a788deabcf138cac7d0432cf54ffe35686ab0d4e2f1a5e7c2d500e91f9e3f38fea94df2f3c26b8bc494cb138c26a8a6694bb29bc52e84d714c92dde26b8b7699af01ec040830298571c949ff4c278dea30ac61b46f58dea30a426c8c269877397473886d51cf1306626c8fea980b17442e78fe097a32ac41e88a98966f2cdc1e88b529687563c5a14bad807600e401a8cd6973f2e7c61d8c1907962f425cfcb9f175a0f446024b9f879e0f345cf55e1ab5a2b1aadeca9d2b6b0f3455755ad879e0f2c56c4b6d853a4e325b5c71906a92da65b48b6d119e2daaad5c2352b6956963d18b09163e169c58a47a38f4616ac2d48afcab3700a4017824c96b300b4017831696872d641e58b42ab1f0f3c1e68b34ab030f241fc55758d7e512a9b3c4e326cd55c638483a92c8d3b867708f630642374aaabc3cf139954b623f8481006150a60dc81b7285200542b686eca85306e40db8015285154a606e80db004e01e40fd552788fe4572972d2e52dd1216638890d1106a216430a850d0e69549635996069843308460784e31831) (ReplayFast.packedGroup 6 0x43042044a2f9bde1b546f246db8db61e22516cdcb1bc910262db80a30a860b3c2df8581130e120405f84091fd1285605f82852925259e57c8ab515b6556454f40a3814605843908efe915f3f9c7ae86d51fed1fae07e945700e51bd613c8e468db719ec2c044679cc2089c8d74409ae523292051d67301461c841f087890cea19ec2c084f71a563a22051c7210aca1c0c18292e308124e0c23390c10a920e8c82b80db01ba037c07b8029004e028ca5d85810b0a22bcbb483b906e618c4a94955b2c0e0f2436d8ca30fd51b6e53786f50e7620a4443886d23b21b6a457c7212182415c1e383d707f61d0c83b8c3b12ce27ec4fc82d51b9637123f5cb6d1d851b6e5bb8b6888131c8423385652182415c8db854907461c0c1829211078e5da41b99613061e18c41fd948b07921e1420485850fd6030c01494bb24fa4ffc457974914b62eac3a983811052221c4368a0b0db617e44378a1505aa28bc2368a2c942b285c8ad8a14915f39247b547eb878e0c642b28c890fd6296cbec47eb9c92328a204c3190e42159438185812a12102433b926311ca392465188af0fd548469f983d70cea19ec1fd85810e8613dc30351b788ce159439092df07c61c0c3c486750cf6160427b860f1a564a3a8d4cdc50daa37ba5b6ce3b1ce23c6c8d48f7896bb4c5c8304467ace6119a019ca030d0e00ca233cb6d25c61c841ef83e307c21e149f983c520ae0f042b295bf29762d7452d8703062e037423385070ae63a5684a92c2806727ec50089ff142200cc4fe44678e8e159427b87030c06160418b927d0cae3cbc05f966501be119c5018a091422161c71c4b5d96ba0374741c3170e052d762b28747049e39245ae85070b0a15cc6518e59850a36fe138868096bb36fc52e856b0ad21cbc27b87030c0649f432b96651cb2037c5ae8e39032205fc6cc4b5d96ba3a54741921117693dae7618de502f239c27a2d7891d2132966528ec8881310242834b6d8e421e2436486cb0e060f041dd8b6d062e03725b6c5650e421e2433d85810b0a13dc36491670ad615a45b68e491e8a40e413c8ca311c93d1636883fb190210d2798cc3b20ee05e46f24b6d8e421e24364824f037603fc07d8e4916d93bce5648acb15a22b3cb8c8acc9d133dac3074e598106528c01091b69247193404148af915e3cc248dc92312363bcc7a24dbf9cb236fc0bc8e88af1337140bc8e5ca0ef41dc7484d978322065c0bf8d96a0934ae483f4f778d9238c482480d70cee00a4ac995a29e3311c491c4e399c723ddc78c8d7d1cd305146dc40c181320302662c30d263d33066628cc119f605ec7344cc582fa065c6624d9da3e6160a64ed0612cca0d124b3c96719461b5464e4d938692331e301850699534f0c6c84c9d9952331c6ce49679b26259c0bd8c9c998f063466356298c5e556c0e590709fd3333c5048a070b4e28127a7ca8305aa2a6a667ca11141228145078a030e0a4a1a651cccf1e9e328c0bd8d989e9f05e40c68cc2999f392c66781811e9d11ce23997891dc53bce1518ef288cb11947844f31830a392a769d0bd0685304e38887130e1e304a724d60f1fd2135c57f4db986a200226cdc18d14b534d60238d349a130c3c1a24ce9807600d4674426984f609a2682cd051a123b4c1098f30994b22bc6cd817b194936460b3837a997728044fe83a9142122b64568db91c9232ec6c84d9392ce364aae8ccbf031a3652a7ed5bf087d53c61d383b518114f0e04093c2995305e40bd8ca8998306540bf8cc0a5cf4b9c381539f8d3a561a973c33520fd33160c98cc49247248c48d52cd9406138c50448c18e122302856cdab050d429e7058ab09dff53a49254e6789f636ac3074dd784d609f43404dab82c242b49cf87029b4b00740bb4d8d9dfe28226c5ca0b0c66283a668d4fd017d33366ea81791ccd328633b92e6992f19d4b144a65994229946668c97033e36aa650cca10326063c0cb8ca49943375c0c88195194133360ce90a719a1299666690a71b4929766c68d8a94b71b4452e8a6509b2296a859c4610889425613692cca0ff05849254f81a2f21b2cb2444a98d4612a27bac10129413bee01380a120fd301e18a80308b6316c436a8c069823305c26c8c109cc3071c3814d639c2e3d8c1a98efa99eb0a0ca784c079eea3e046b18e61180e33d2797c6772ba13cb654283a91529311e6238b1a8b633cbc72a8d550b623cb2771c40d0061372ebe290b3212936d66da8dcb1baa0c8477152119cf6369a7f9c14b28bd36d66e5831f063a36d22a4c6850d1215227b3c68528063b6a73dce95064239ea76dc7092dc9372e76d8dcb06463d9a7b5c22304e64a3c381489588d222526d1c21f2cc9332e6658f6a9a6b012c69a4d8bafa6362c0a28da29fd3583c5784bed8da22fbc26c8bec9fcb08141008eee9dab110cad14d059a123b52674cd0519d1012602480471bed332e0778cca9ed7332c07980eb199d326601b8039006a326277fceff1fd2172c7f24eff8ba2175c7f94e3189961184bef4e1b88c24842705ce0b1ed638c41a88f0e9c173bfc70d834d1c153bfe1a783531df939fe1a783531dfd13a61a783531cfd138627484e115e15f9621f8b98a9db335c5a18570852303c4023814329da0a42bf1c435287d34c60238d30afc3072c01857df8d92133c23cc4cb08f2110a704c0471c11)) (q (ReplayFast.packedGroup 6 0x15fa6c9d79f2e265c420e3c1c71e6236ba0e3c191038d356607380f31ac10ade76882b6999f03bc6e542b985721526007922688fb5ca4afb42b9a5c6003c9528ccf24460ae423e85b1059e3dda23ec6c91c6203dc06b802908fa568215ccccf0572152444ac5910da2003c91192a5270253b427b84348a93152436882b9001e488c66785f329da58342f992108a930ae40b280ff2eee003c15c83e917950ae600792a5199e1b442a482b9270216c62c885f28573152400792a52166488c2d8927d249a164415c45b18a92003c95290b3244649f42f9924d0571152600792a52166488c66786d1130e17ac2d8889519021d9c5e583d707c6364c14385491ab116c691193571a6a4a943b88b77145e22bc0cd8bcb07ae0f9c2d88bd523fe1824240906102ee3bbc0818ff28b6328bc5bb88af033616c25e5cbcb0f1949f68db8a2f20ee332c6e58c3aa4e32c1c58295f116010ae672482b89fe72ddc51784511fe6493e07580ed1eb13fce42b8ff31c4546fe927878a8b632ddca5380eb08a228bc61d8107000a0ae42d882151fe523ee47d8ea6a36f46dc83b4a2da37e5ed45168d9ea49f1e34380933e8573114471d8d191bca3f447f582b91afd34fe65c818d1b1d34ae6958d3ea463064c0c78caa9afb12dc6be51afaba205ec0bc8c9e9de739d46f581811a3d333e00792270aca003c95290c724621c842049487199e1c0c187948b06e65da43188ef2999f003c2048721274a4c543818395249d195e5e5922e8813003c938922e806715f4007c033001e058408684090252195c2db84fb013213e4167857919a1195e39092b922e1102600784f91b2e00cc32b928f0b7e003c32b85b702c25f4427d860d001e058432b85b70ae24a0c01984fb09f252448309091067a342c2048ef28caf00cc66787430c62159439094910c82195c38196650b7e3bce7248ef31da338ec78d83511ef1333e390874706e6003ca198032801f1b44019800f235e333c9dd8ed122ce1b0c39393a52786026493e9064a7871a8c4ec53bb801e00cc667928fa72249f62db82cea4c71e0438151af8b6e46440078033059e4e44667cccf001e40da667c5b7199e474c0194ccf806615d400791af0b4a150c66752119b365ca449451d38aea1d9a8dbcb77031a28ba667c5bf199d46be2f48986999f366cb948cce801f16dc0074f31832e37620e3c19d1d4d003e39081c700664e940078f3123531c0c1ca91709e6315acba887430fd71fac1fb4c8d81da03cc0738c8c801f071c019800f0aea1c849d287850a0e17fc4ec400f838e1d0c39080331e6215d428385bf0e5e180c7248de51dd2003c7bc5165831a33ba004ce911a8e3b746ff80091d0d375618980308fd74f2c1fd41c7a3221c840e380331baa1fac1eb8fe9a74a45c23f5c7210ad6474c38193a522ba1fac1fc41c78e4200cc3a383730e064e947f48f31038d3fa61eb924e838f1c840198dd5274a1c0c3a383732d4e1e2433a8fe9038e18227f4c5790aea562c7f4515d81320e440bb4fe994ca24a27aacec31dff34640c68de49b373b2468f8fe71b3637aa6eac72100660594ba88dd51dfe3cc63c4857527753bfe39083e70e8d375601987210aea1d1c1f888af0b7e5a9cb1983ed16ee24a4724819b033e375276ece9b1bfe0d447434ed188d21974113901a9983459cbee4bab99822eac6f5817f1b3d3afe0e481fa9d1305e40c78e6a9b7f1a8c6df4e6f8282052c7114e6795862a041d68ab29cc341dc61d8f3102f246a271cccdd277136d635386ad154d365e27d84a49ab325a45418a7f152a2a144a28a808067452c0194d2b81de5f0a652cbab1b2e329268ac96913f133065d58179032239d25d5d70f1c99129e27b84a696db06040c18cfe851b1a8c1464a2d831a33224b3c143029e388a43bce451c2a1b5471d45dd8daa3f0a25fcd591db90ade7ac8f1b1ef238ec15b8d7e88cf3b446dd8f151e06383c190803e856f03940a28008852f0d4c1a88f6e814738d4707834d1c4500ceb3980a308ce179401984f90a8643045b440a388ce17944c3803388ce179427c85850146169439085690ad616fc14b85dd14b600cc15b84bf19121b6e7618a2d1ce100ce82a905907fa0fe41b983d70065177645687eb07fa1d0c5b64297a0aa41642a181a5037603fc07d80f70db6296c5048a05140628444fd85dd0d0e1d3c43b8d7f190a3d6414b86b88db73924b8144678b6e119a25fd4572072391a233c46701461dac2a182cf0b7e16044c38cc088cf028c3b58565125215ac2b487210146119c25f8a650b0219dc73344bf8fd645946614467a0b215ac2b485650e42028c3b585bf0b021c0c36d81bb25be19dc33f867b08fe12fc97183c907d20f5c1f3935700ce037c07d828d0e8e45742a4927d2496119c1008e4912ce2eac6da85890b1a2ff2661d077187605fc4574cc18cee19ecac88fe919825c6c7534ca59f5a05f473a4bab9c723d52494ca11140624a45044b6da0ee30ec0be81791bb1102657b863315e5028e2db8409014605842b8911309f22db42a186f52ce643047248fe9175632947378195198532960bd817f1a292eaeb978ebe96db16dc5b64b7799de348c36a8d1896db102405193c302c24b9c4c3878307f60cec1bd4409a1821022517ca2f1b89102620480a30bca150c2df898716d339247b58fe88813) (q (ReplayFast.packedGroup 6 0x57d4ad483c728e64f0c04f82cb07291b6e297853708d21cac0d88a5b013e33a41168221117625ba297c0b30a5e3fcca5984bf09f2407c7248f6b0db514be80f8ff30a5e1564059853708d2155c27c85850a12438c724895f1946333a297c52f0aae5edc29488eca1c739346d78dff238a5ee24afce151cba33bc6e2895f1eb110c6200844b0861330e66181aa9eeb063467b4f4ba2ca37126f0c1cb2915330e3ef87e10f9e45fc6f094f3198634da6f0ccab114a32e26dcd37702f237d47318d3d1b72394a674ca5b0132296c04f8f7494b74e94990817691db4f6c86287028a6f14dc43bc52f11d914de05984f909ee3fcc29b975720ee296c21a957c8a6f02cc2ab8ff310ee13e427b85590aaa14245bb8ce9008e28bc0a08de12ea6037c07b83ed07c622943e887d50f9e1f143de84ab063214dc3c98f4b09c235fc4f4829d1f713fce2cb80b29fa3060461d4de1945e46dcbdc489391262cba6cdc8a5001a1f52688cde1031a3442661c7df0fc21f3c8bf949f0261296e7308a2f14b603bc7ab4a5b90ee14249c4495fa3322294271895e928304249e6489588e2568a30ec9572c7e25020dacacb0b562b62059c6d10aae02cc0da83ed112a5d4c07b88510e564b9c9908507274a408cbb185ff19c205dc294952b0c3a25ba44ac57d0a4e02cc0da87672eae0f8cba9806725ce5b6c28386030b021c0c7978481180d06d605985570da222540da8a5b22ba44a49c892fb10a1296e2be81b58a4e22549f185270ece4b9c5d581b492df392415b4895912a15644b7919d0af925be2ab80b3112a332c3689023225215ec33b952908fa366c52d928f1d852256293876725ce408c9f59210836b405449440b381665d5c0da8529016655642be957d022225bc8ae933122e106d605981b5115e41dc7f98191198628bc440d495021a22041fd41b58166149c29293e3198623847e840b3816606d40858c42836b155c05997b70a5206d4ba980f70996364c50241b5816614a47f940b3836a0fb42ac85550aae22540598c432122043497383b90a4e3382059c1b507c60fb4ba980f701be02cc89492a7125102ce43b85090a4e14949738451145e215c9d187c30f9e528c9da82d9042a02ca44ac89521c613ec2528d0b140506d64578b7720ee06540da8ff3a0ee22bc7f985cb141106d65bb8ccb0a4a149c4579077032a114443b814325ce28bc98093a30f8a1f840da85d71fda085cb9e4fd1a0ee21dc0a184511fa254b2aacc529225154b66618a08a1c7438c457552989f64b9c3958b68a9db283c5098a01037e27fa3bec6a90ef913be2ec84ee9eef4b847bb4dcd829237328ccc0e9233153661e595b4a6bf039c9af42f58d820bd28ecc68923b1529e34289de92fb08444be44ab828212aa8aec11522b9528e0a097c09fbf0f047ef540582ba5d42919c6bf2465458e112940493c7278c8b141f3807207caa4cc23b2c8149563439254a58f00dc96350f78d2a43da25cc6b10971006607680188ec71c243b154918d4e5c5a460ca13140a28242d588c098c3318426b8c509c9f332412a8e4ea7ff0e3c1fd48c1940a284450488c113f917762ee8fb8a7c71c0c9d2915ca787020c85e94729b7f524c6df4fd1915e175cb9e97c71fa203bc10b804b229145ee34f8680a1c728bc87197b91c75288e5118a19037e285a4afd17b12bd4eee07280cf0f7e0b7294dcd1f1bd63614720929b11494ed67a48e15069e3cca682c461088114de29b8d04a71322943e787df2f894cfe7488d4701ca0022947cfeb1bca4f8c71d416f811e05ba706c34f069a3832941c29b19c549f66a3938f19a9333e7618de5199e39c2938c5d72e8946a6877904f2a1d438e5178c3b16ee39bc9ca848d216f03b4a6c4dbf9b7e41927f9cfeb276a3d7a621cc43115d3f8e6f28fb91ef25d7c71d4fcb8b8611ec2c04d1d8d9a4e24a9c4c43945e066c5bb4c239bda066c6904bd988b618f2247c48f1fc634742448fca97472e8c5ec8c430796308a5eccba317b13f1e86f8d07a1c61eda321c6432139123e2478d07090e345a247c48d091e3f1a175c6750cf20b220f2c1e5279d0b9e17582e701053f665088a13141e3f3e34295fc9eef1ecc101830f06810e561ca83dc9e632a74ada8a9a9da354b42c04c07a17a0f1cb6f8c069c6300dc85b4dcb80a6526421c97e0946328c436e4dbd875e36961d58a949b1b009c0e48ffa9b1740cc958839c9afb16242c58bbf16ce30b2019d72d1d92347c0bd8e74801f003c01984f902c215f40869091262233866d28fd896d311a4ac34895915e2ddc0c48c3a8caf35f47e745a3950e2b2454f8af315b62be42a4c3ad054910261b983fc818340e467040338066165c06042b988d24332060c40900662254007922f0cf60ae420480fd2722160a019c549001e102432b82b901fa372c95286d10be64e040198099018236f49e744098572003c9528409264638c2204cd8b08120ae49c18b69001e4a9485985850a86168c7684b698572372c2048d8d0a860b3c9c880c520622da2768cd9324e136362c88d8b8812372c00792a50da217cc9c09077145e22bc0c88d8b1b19102600782b90e424c5420493a52351195e00786569b97372c768800f130e17ac8944dcb801e3b4415c80fb272202fc4c3809d1b953b4600782b9262a0f9c39080fb02ca57240dd4dcb8bd6) (ReplayFast.packedGroup 6 0x399a67dcfb90ba63efa63ecf3b1ada0a6c7854c658532082442d4c518e7e1c0a61ccecb0b9a3b0a605c0e117fb05bca0e937496ff38f46328d1a90cf0d3c686476f8d7e0bcc180926728950e5e79683a507662ba2048c091072e37b4810876e872f219c8038091072e3fd25a5d2d100610e5e1cb8091244d0e5e43380911bda0e5c6284a3f97fa2d2c51f43978af619ec33b957d27220e5c9e04b7b847e551a5afc2e914f7328464b96f690cf219c048857c94d7118c26549dd820a1e42433c091104b140c0868ce08edf1e8c58f40918ede441c8868ded104a024453d85c3098a12b4a4289dd1f4e3a8c7158fa119f63e6422c80f10a2e4db45358b7b10ce02c4a8649dd94124f3458e40918b8612b44128a7b1bda2c7c58e8a09151a1d441db8fa71d4631f46b5815101c606cc3ef918b1f42530406791a109de02444ee4b4b97fa0ed41db8b4a943f287c5bf83b7075e2d7a5bfcb7f075630e2412c825264615e46f68c0b1412299486a92b32e8e0a1c44b83fca1ab027c9e090d505d2035a605cc0b141120968868ded14f61694412828f0b864264256948b1f4e31f4715929b163e2c745048b0b15762c6438c850f0d0a276aa45cb1d14120ed455d482582d637b444d8b1f163a28244128ae0a5373e9c75181511d4638ac6b580e3253606ca177c3af05dd29ee7e58a7b1bda314650493772e3d30a60ca8ea6981b2c742c68af094e316346148c51037e3032528cb4307e5287e5388a51143d435664b90d4a8b30f5417553e3875e240253dca7b27c54f361db8a8c94f74f341478a7a922b245462853eb847202fa51fca3f0766287a5fecb7f14e20ec45fe53e3a48255f29e6c0992782490405f53c180ee42442814a7b94f645c2745cae1163a0ea455d4e858e120c243304d5b828e054c6fc4d459ab63a2c6a28e971bfa39a47424e1d829e050c70e539faec20d0a9c4cfef1c82145c7ed51338dce427253bd1330b01294e8a596169443294c53b83ad14414ddeb8d8193032e347a99dc1c71d92063c6f54c3593f65ac45094a1994320f3450b4c0ba646027cb528a6497d74cec5964bdd874e30d25c4cc0b29e22f741e78b8894b329645f583af18052f76a788bdc98b31b34b7b4a4197ce290453b83a914a524a64948c58a6971c8c539533b95a60f3457252bd89c6382a953c4e32f254066af095ad072a2baa046d0191659022e046808b10dd4a6e9e087de9ab74a6c07780e31ab54a6e74580e51a892e9e5d38a9ca4232f444bd8be2a057054ca2c4bb3848a0f54a854b45a60a1c0481541c58d02524c0e24a7d876e2d12511c3ad144529ee086850294af295c53e8a7a974b2e945744b978e0a4cea519ca33172e2eca622cc45165d31b64948c6c9bdb37b4b9145c78b8e4842947d0170f2a57fa941c68b28d949f600a8744a4233b247f785cf1fe946063d18b150b4e2c22883cfcb0af939de086962c9bdb4d2c76285d31d85171e2e38ecb0baa3fc22e3c5c70b963b126e1cb09229e2a5a6dbc697220d34ee33b867b0dd13116b498ae897b72f6c8c08c449a735214061809d099d292e5258b289a5316ac95e97a69a4f37b4690818d1d9533b66e1818d19d9292e52997951495323e5698aa915ca2afc59583cb1399322e73b8d21030237b253ed69f14f930de39596ce982b31b461b81bf182931a60df8ace98b3316426a8c68985f30bc6478299053a322a647d283191d30be5e08181185e0a6414e8d38985f34ec14d8e509783349c6db829b1a512d9e5e08b67185d47ce34d957ea38b1af4abb4e459c6e39143098e0e9e473f747fc86131e4546de360964c98df1a348cc4c1796fe31bcb468c392cae305a8ccc2330cc1459607780e919d9455e23486eaa253013402984ca8e771cec1c0823314fd438e35f970aa0332b941e78aa89fe7162c9784fe387ae57e27bad019269934fe0588492999f009cb294c6b95ea13545814c619a7e37fa059c0b30ece16640594c4b9eea3742157d1f3055d25fe21b8030925325fc63084d9189523066678efe85df1a144804123869e3742059c0b307d60f8409185550ab20bbc81185570da213dc0d885bb28960ae433a860685df0134b03905324ce407a09ad3cb1755048e05983e107d6048cb03915721520bbc7f14123816631ac37a83e107de0fac28481230a52149c09a92e71c923d52091cc89281e39247618d19024624a40ca8fe68247150c2c284f91bca3bfc091831911813f8e2aa8559294104d67248f791d863ee471d9373069e04d2674cd851fb63f9c259929a98d715540598c6b009a42a42ac9052999f17446f6818d1a41330eb928ca31d86172c7f54ca38b92175c7654c6ba44e1494294848301660fbc1f5850922964f2c2ba8c89094a13ec52e847d18d6330c93e4c6b99124a046618eff2f320634bce4a5b8d0a546cbcd45378d521a9c5934395a9b20f4454e40b394b602cc2ab83950a6e1b441f68ff32ea603dc428872b0aea06c49d885410c4625ba5b4c3211dad296e05984f90aae0e540b285370da20fb41f197532eae21442cb901f14b63924b818fe294b71cac45d497f89c631824afcc6b05320a746a948ed9e6638546e2803f1e911b6e6ee8d03030239b2297c97f1b890e56059852f0a6e11a42ab84f90da2156427b8ff30b321b6c64088510cba2da49cf83fb2bd201ac33a8679071e)))) (q (q (ReplayFast.packedGroup 6 0x3c847c18f5d1cd23612703cdf502f632e26fcc44f08aa3f126e7c17b1a35002625f8a5d1e8a00247b54d95a42658c265fc0fd1b9d327e64f81870332365264fcc9f030632fa6e9cd63069e0d347034dcfad6256426e6c6232e71115e10984569b93149c83f4dc78336374a6becd7d173d36ce73f8e0d1c3d36c693f95b7040536a610f97869b330d3c39994c499e712248b948bd8a7614f439588bc971333cc6e7497b974625ec5c44d8d858e5adca42497b86be25ea6a2c15f2dc12fbe7508bef1d49349693f87b31b19069e61f81a71a89000601b8039000236c46d9944d1a492f960228be497ef14ec29e872b08812f9614e924697bb2f945ee8bf6818303041f94117862a045a4bfd12912fe132a53ec23b14fa0a2a6bcc34f247d356e29587028caf195c25884b51af10996132862310a133366cc8ccc96cb2d9475e84551d612d9622c84531d6529f699290b9058d248e6e69677124519363268b6514f930fe0a88d5a92db25b45f64c219b8e3e2c7b187331f212d9e5b38b9f1842138c61f83cb17ad248e74b814b029e36a22b0c7b32172435a2afc5610abe020a325c64b124533366668e9e97435f2c6fc496d988e24a4613870d074e25b40df8a6f174136e6035806906f50c7676c8db3063a37226d3c5d92cf531b616380fb27264ac46dc4929925231b26cccda702fa063c6cc4da79c96060c6d34e99ad5e571a679ce99031a33ca716c45900b12fbe2e785cd1d3d2fb65f68bee97ef2f945fb4bf19f52145c7164bed8b8a2fb45f856b181fa5e149e956a59ba2398c0c08cf68a27144c7354c1f82ba492a289cb6d1bb1142e28585129823304460f4663a1a2198cbb553678b524d9ca28569f9fde3fc46f38d1b0aea0604739568d8b4e5a32b49c17b1ce55a3626c89d2aa03151ca8055b98c6659ac87294a69f4718c4adc91529d4b3e8c2ec8ea48fdf1fbc0c9903ead0318c4a53566582d611ac2c1565b85aa296a1c4c6ab0711594e2c58f9aac2f18c48a955fda16657f2a78c631232128ce1da8a41074e28cca788c412c2e2b8ab26c7b320b64b84143963307e5590638395009d8b1c34382893e94fb0ebc53e4be99ce658bc7624b8b8d6e419a5c3ca33076a0ebc5c54b7da6b658c45d54b4996922df2326cb650c9a2fa25b2c3b1074e0ed45b24b51af22181a4dbcb87136e0ed45a84e298a22147c7144b6996d23ccab1fc655084210d2419c34f106558c606192bf018921663198858a3ab1afca4291d51a71585e383965aac2700bc22155fda2d6111a850c6910dd133e6382966a96930ed41db8b4899671a348504c03996633e25fcd36326924d0c5b84b8798060ec45c34b7997ee0ec45bc4b7d97f20ec45be55f78d8e0b32af0c7fb2cfd576634482d5046209825aacb71037e2d523fed6810ffa43a2a0ed41d1f7d57467538cff02f639aaae7cd1f1f5a06646f54b4f9a063efc0cd8ddc8c9b0e9c1d58b4e88671b14219864b2bb107de0fb864d2b1956d63828734ab470f0481c8408ab4305649ee558b83d6573aac3c70512b13e6ea0b8f9790124d2224dc3af0b1a126a713cf9b1f2e1454713555983ce5c72aa3c7232f1d24061d7868521be2404a9ec8d10f2a14828dac631086920fe8da883eaa5b0e9c4554be5876a0ebc5f2550b90ea56624a6c30712992166b1d887523b10d2eae0834b10b117ee34d950a89e717ec27988a8aa5321d436b551b8d8a5632a86c7010e91542e211957e819b039c06642d1890211fc1688030a4673eac71785151f5d25563438954897310b425c4bf5a58a13f45fa4b958d2a47545ca9232914718c445154f38c6658c2a71cc151635528620789c6a93f18c497e47a58e121e925e1c7231785522e3658250909b484c37a449b89362132930c70524c24d22a40c1611c3550767578f9302fe06440ca8e6d1bba340ca4a87eaa79b376475381791cd53dd652980329b73009c85d82cc91570f3c7ba88aa801336e400451e5a3ca3a425dac215176930a667f8c291f594cee3a083fa9d8320b4465979a9bc75c34a2b4ced99da3a3a68bcd171bc6063476041c7838e4cec7d653c19cd63a9c744817f1bb213e47d65077987641dc0bd8b76a6db092418981cca68b15ac2b49052a5a3489c9c880bf013a160a253d4310d2a129a810cd031e9203ac8104e6981ca39a277ac29d05463bd294dd0bb01a144de33b867b0dc543561a187010e8d39967328dd3030233e2810cf491c6a35d47b78e691e293f4602b913694ef166453b4e5f9f4e16026e3ce651ec638947c8977b1e0933c66788dc70302397a6dfcf93007f3ec46ec8f691c5e472c10c803e8bbb17747a44a159b7e28540624dbf894236fa673ca2f1fa22dda626c58d189930be6178ce69f4f19dc33d8fa188ea56427ccd157276d3cee07094e296ff38f47628e731f7a3df41a78b7e9e5b082c10a8ef8931326247bc4ea3992203846a34e6785fa54d2605c08f01ce302c0b784d52901099623182652bd102a612580a883cb0794be44d6d844a07a2635d60f18d51f9e3f38d6c981f303c7264c3999aa176468c49899a323d646f28fa5131239c23f3c7e7187135b63f38ec48ca735b473946518ca619440414e2b8112023c6494d6d9eb63eac7be8d1b1312379a535c08f289926264ca9345131111e623c8a6b2a7911e635f84cf2a7a191423c4d6b872e) (q (ReplayFast.packedGroup 6 0x1164923494185ba14ba0efd41503bd09b601381e883bf09b40ef88bb0092355a136c1df04da0fd2160c3cf174a0ed4559426da64e0f720efc8bb101a01242d283a307c60f1c34b8a6b0b0a15cc4a08ba304da425489886bb0b864d5c28486eb0c06077c87c85050a5214941604ba38d2e4742535cd3b0b0122ee40688bb22e20454994963293371a5499748bb917615d40248f2a917722ec4c5d415078d22ee02485750d2e34bc3758cc705152036406898b0aea012423e480d931615d440685bb009222eca8282cf0a05262e0248a2d11760ff44b9d0c1078d22ee40683fd07f609c4142920307b92036024880d0aea11f4406804922e215d42e185030a4e4e92406c97307f601241e4914b218220347b545358a6a22ea4b9c3fb07fa43041e38697190d25be0598bea92db3ae428149418d2e1b04b5b944d293122ae3e296b4901f0d3454d479388b611647ea436595362b1c55888ab15b104be2ac816880932e8cb6d8049275e50cc2bc8575021a05dc05283fd07f61d9c0978ded078e13fc34e828b0c062c6458e8af10b1a22ba0f9c96f163104bea0a96b9078d01265d1805500924b7c889815d2e9a430409480df01ee1e4c25685bb08f64edc2c084fd025e13f423d85bb02ba04a4015802d00aa0a4c36695390886307c30f862529aa0b1cb4c83e30c9a3ec477289691c5e3cf478681f31f5504be002810328160f7415b82dd1e664ed47a6891915622b547968365025d202e0ae8129005a1bb424c8c1f0c3e535a3c9c0492e9a03dc86096db17461e4c405880f07ea29f41e3480f87920f8c794880d92522fb46138c470e1a1c1c1d381bf0612554c608480b82ba04a4015974d01ee4b7c02a81fb12d91e4e2e1850900920574094810f00565d3407b90c125be2e8c02a85a51a7616042c284fd25f641f40ff869123661ba4abf8c9707460b0616082dd87ba257c798902085830f745354049a1820ff41e3824f07f65b6c5d180550f263d0c01984f909fa479410a83dd0526202c160880d098a332c70482dd101e01244b3899b175a216c4c58df92d2520367a191e5042a170c665850905ba203440787d310ca01244b38e07128239cc7388459181e152a024cb651d86012466a8dff028a25ca405d1e51a560b74918880b13da462c25680cf1a8e301669e817b19251e4e1fe83c70d2e4842097c7a10f261eec3e78c05025e34cab85d7310c3e1262b6dd14b2866490294ac02700564a5405f535188f64d42816ce4916312e8eb57940500aa5b6c5d194b32d9e0ff4142827107f60f741499231240627b62e18e490a1239c47618e3b1afe250481689ecadb75abcb67940507fa0a14908c3fb190f46cc1ee4ba3ad5e452a535ca6b190e2e8c908835f15b22b5c7cd8acaad9f452cb1856af821a45c201fccf1214e00fab47c0b3001d59ee07f974c9d9b348c766817b1cf1365613c8d95078d59dea899177162101d65708a8d15e201d45674c3f987e3c8461c8c0f1a8e3b7479d8dfeaccf4b5c51655d186ba511c56989eb2c5d3d8e7b195d0ac8f2d9c0465513aa262bdab17caa9164227d45724eb396523acc55455cf99ce571e8f196a4ab6f2a1454b8a83037e2a4aa71cce717d5426e84d8440a98b257c4764c659a6223b415b8467191e356463285dca95b03ecb2f4eeb9c9a351ca568eeaa8e311642ec893b11bd3e861428fa11cb15136b7b943ea14f3a2c5ee8a3309b2429a678cbe71ac62b4a64fcc9f19e14af69188a9f154a4af454d49839306491a992cafb15ee4a9e56d81bf15910afe15f83dca47f02cc918cb2915a62cb40df8ae4a363494c01291b096cf226c9538b66a3c7599c55f51b1ad2a02fa86bcc2b121e25942318040a0d715047c6853c9f3f1c347cf87389f8b51c420389649d6f1f9ca714d9b9d6e36bc6a38dff2502366c75d4fbf9f4a3cf436a8fb09f5339bcbe64ddf806e00ec6ef4f9186a63c0a7b1cf632d1e39327b1c17d032633227a1ce9b1cc605ec67b4dd18dd61ba423186bb0881312e6e88dd318964f2c7b44f419d363da40cb8f829e7f4ebc795d5cf1e563c160cf819d195537ae7828deb031606746cf4f2b99fe066c6ec4f059cd637640c28fac9c4b180c3754c4b98963a6a6e8ce9b031e37426e9d1e31d35358e6e98d631c4a0d447824e89874e47da6d0ce89030639323b6cf2b11f51a7eb06876d0d3e3682795d23119aa06646d74f299f4a34640c38e709e4f2c6c74596189e4330e40bd8c0e9d6b3a6c6ff8e4d1d5e2d947618eb519aa3a1c084803b01da082c6bc4f0182fa367a775cdff114a36ba76cc4230a093af626c8bdc9b77394c6dd818119c937ae6f58e7503063eb24b6c96d056d35e60a28d789d67257c8fc4a7d80ae29f2758c5d92c5e39ca752c201040601f4b234ea19b8a3a440c88f5c9d3f37144528e149d2f351c8358e869cff39a478e4e5792be3d2477c82a31ac139562ba847c9c970a5c78a4e1f80ee4b426abc64d0a25308636f8f932c322e8a01fc03f184135568d98e1e966b3efc7908f831eba347c775834d0532095459a46498c9207ea697c679236132b635f953b0dd129ae5358f2a990f3d047a18e571aae3c0479f4a6b9e5239546aa8f011e4d02b653580ad04aa51346974a6b990e29ac6564b699eb629ac6c048ed91da2da46e24e1f8dd21bac35d963c8c9319241014e0d9c82) (ReplayFast.packedGroup 6 0xfbc1f883e925be444c13a82e90d3e16fc8b3865d040240c401f469fa06200041b2826b04ea166c02480ff18621a4c991975307de0fc41f492df222637ac3fa8bdd1b7e29ac52c459b8092000407f869306ca5d4c1f783f107d20bcc17e8e472562485c326859b0d7a420a2cdce470d2a397c6108cbe86cb1a4c024800107de0d948608d5686cb1a7c000804907e20fbc34980ff2ea630c41f492df22260ba41b285bf22ce1974100851320aa429c5d143658d3e0d9400082e90d2601241f883e90d42166c36d970316ce571a350c00100920fbc17483f10d26327c1f486db12f6144a34fc00100920fbc34982fd22a2355a349c049000203fcba98c3107de0fc41f492df22260b4c2ba8ccf0d4254cc04c869f05d20bf406b884d0b7e459c32e81ff19e23c9c3c98b870d2628cc0388fe11c163de43998be0909b0004350953305d2012407f809901ae0bf413583ef05a615d434f85792ea630c41f883e925be444c5ee8f2711da0b043c9cfad1f56174c7d246a18aea0d96000804907de3caa024c04906ca0f169e68da11e0236ba1b2c04904e315d40e34049800201241e3884d0081012613c80419caa28b2000c001009252b40209089229646c2020c04900020f14b4a804122960312020c001008216f402485bf2706270c6549695078a09c41fc8785238a1a846668ca50b0a0d9474593cc86cb47dc3498c8e84e3000402080490b7e4e0c4e187652d2a0f141ae83a307be459c13892591cc20a16b178ad284e31af47d04041878a01041fc8ca507ba15cc8138ccd2ac24f345f38c590d25010600087652d2a0f1402483df04e20a145d581790ae62fac730822d273201049918bdc850b0124142800107be0e8cb4a83c50b4a55dc6aa91b32a8a452c05f83170e061c2c1b28f4502f2257cade476580fe02041bd46939d7a3a2a0bcceaf1bba05e473644ef9d720b3a228cea10847257c55243c5809202642ba857900025a549c8842319a103ce7c484ef1d39012600083c502be4b5402480f300020f14844925300564304228916707f20e8c1e38d4520ee5742228d08907be3d8a1e2c0012cce000496b8e548093000496b8048858329641608b86809303cc0248001145a351483b923081e7000496b800101e607ce6a286ea81e728b4024c001211215d4024809d87da3caa024c00121123952000c69303e650143c980010b7a444c9db80490b7e03cc9c9935b0052009c04e843f078a0fd4b7383c6878b444c96f83e307b2485caad865d182103ce34981f301f606ec09f8c31000216fc9c1940522261e4c2de93b725be012412789c30eca0fd48b383c504fe19742228fe5040203cc5178c3b006e06142288c648d43410435095908ecb00043c2869303e603ec024869d229656420f9c04903e630540f980010d2601241f1878314ee1d920f9c1f30ae600042df869322261e4c2de93b725be0124818898922ce19746438781183e573a643d11322ce4b7c32e83f5212a4f3a4c4c3e30f0a0f643c182870f66321c60f8988990f1974a7e862e9313339c5d141f3809207cc4c48c1592e60fd24c4c0010b7a1a4c88993b70f06307c28141f3ac1a00042df86930f2616f402485a51312459c2c0935909023cbcb0e9061202a07cc60a960f056d2626349804907c632842c047658c9a307c289469387f600041fe87850d2626242b987650b3639641e3476580020ff43c28693131215cc72c83c701861d94a494c1596522afc58c8b2b15ea2c3c5818707252526263498573009200041fe83fb0f0a28b44b983fd09fa3a524c1c0dd257e036a349c0490d2600042df85bd07f60f6401993830b0211d47d3807900ee0b3c09d8ded17564a540fd81f28d2700041fe86bd238a1a4c1e3480d84423afa3c9c0010c931af48504049800216f402493af049b15d40ef40f39dde34d45698e0b0f264ed40798983231e00dc5e041dfa2264edc281404987fa333c2bc8001009202641fd878507b239641e380c3049a45ea024c5750ece15d41e3800107f61e1423e810d0d3a58b2000c64903be29dc0ef86490002203488992df00920fd46f58573131203ec61897532646304432e8bed0c36305495893d326b5305632e8bed0c365bdc1ee4c11974628bc61d81831f7d2f7632e8bed0c365bc24c4d1130a26355c14389891d162f9c67384d90c062f742dd93b70a09077e32490c103bd2fb67e695ed0b85077e024880d000219241f1911325be0f1c0ef80fb04fe09c41428c3126463e9c72c914b017e009c9e7958329be57dc71c94c52579077e324914b078e203432483e30092000436d96a52e06077c2d285030b0a5a7c5ed869d0a0a180ca4c964697b7339c59487331a4639e40c08dee83bf444c9db9753016616ec07d97032296077a5d1cb2917ce5862324c80d0c925d8cb194b6992de177444d858b174a2f6a4b7cb2917d63054476ccfb1f79192640680490002192245dc767078d19262ba8f2b07c615d42818b4f222625bc9db41df98d62c62000c80d009222ec0ef800111da4d6c34a864891db22ec0ef880d009200044764a6b988a28561da83af156523b634b8649990e0fd2000c0fb037604fc61893232ea61b441f18d3b0b02285433a8d5500020f142cd935a80030f1c13f80011c7239cc5b48fbc800334c471c82b7298a23b46ac800114d507260e4864894d7))) (q (ReplayFast.packedGroup 6 0xeec1eb82d10ca61cc42cd84a1093e459cb6f83db07f635b43b292590c150f6e000811701820eec1eb82d10ca61cc42cd849f07b65b7c07e954b060608ac30640c181820b448a540c1822e1bd41d182d100024c8c2d283bb26b658c406280c300f201dc0138025026e194cb4a8a5d07aa07ec0608f6b267e00243498e1b1d61030608b80c3004e031403c81fb2d2a58c49ad82d1264601dc012813700521a448de8dd1001102de03d806700ee02dc07d96950181166e2cd82d1202925ce819809a8b37045c168859b0002515c80347eb8d7a1ba2398c6bd0d2a5b743744653a6b60314723969507f5166e000811707760b4480a8b7c85a315d416881172ea205944b042d1822e000416887eb21125a54a8283bb04e10b46000838f0aea071c84494331e8237b432941a7a3ca3d0c51981a7267d045e08b859b00022624819873125be0b4489192d712e50b46398859b00022624b6f903305a205740948315074219e48a284fd2afd0b4608b8001077a1cc41f683ef0746166c4c496df20664b7c2d286db2d4a14bc8f18a3f048a0f6c1d08a59062a4b2c168858514a20d3c65c8df50302363a528cad915062b5c354906685a30b442c04a3f83f63d3c1a68dba8e63166c00089892066045c3989123115a0e6c38083152496494c52849b7936e0d3c1a68cb11be205ec6fb49b794d60d446718e8102f63942398c11700020ef41d1859b13125b7c81985a5145a00ccb96805509f226dc1f5954b1e862dfc8f18653147e2d0c66b87310252459c27e801f211a183251fca2d00aa00cc27c8b7f1e860df4149883382a63c846ff827b1d5e0424419473194b20e344bd835f0e622b1449f8ac2936f00042cd8989006628b4b6f903307f6458c6a284fd0c1926262cd800113124b7c1f183e707d24f449fe81e912d22a0c5408a9306be33dc73181871ed1262600081170b3616947b183d714b20f541e483a307760ef41ef83e11e864794b9691e3071a25ecaed835f0d0a2e5c562424ba226092c9db497387ea245607f8302822f045c35e859b00020f5c9a3891507de428248ac001022e166c1ed83d728361c041d086790e4e4d1c39486bd131224541f58d450dc9245602a859b00025b7c10180331e8613e45bf86531016028c1a78e4a90172b542a38acc8ca72b3c58d835f1575092eba9852509ee019c77141f38d2255fa08bc1f30b3600045bc81172cf6057409483151a5e0e7a08bc80b0002166c0f993d116f2045c1cd839d122a1c0418a824b060230c4ba981bb0a7e01a49758030822f00042cd83e90a26486c08b451382ae34bc9ae8136822f166c000912316f60fa49e892df03d207ec36885a5022e2d241e48c9925ae327c0d2901f147e4d5c2898d311e0a26dc4b98f2d12d214bc3298fa90d6a4da46468459231d2d26ba980671da213dcbcb480b96f2444c2e1847b16925d3403380f710152d260f9859b00022de488993b716f6448c2d28deb0b0a2e2c8a88a3f0a265a7c36d8b49136e151c6ed4b8b8b862de41f4880e947f28fc2894b798b3607cc7b14b47828a054c6fe4a77a25e170a535cdfb196a05ec6f94a5994b21c4c38c8b3094b32b543868ad893172c542a38b1e88cf5c2c396438d95362b6456b8b8b15050e2e399897a83e7166c00083bb07165b7c0f992df07de0fb40f48a5913161b6cb52852f19ba119c07b9753101e4d5cb0e85c30d8209141648efb071a1baa407c6bf2141119eb6f8bb303f6119c4af880e931705740948315131529660ab8d2f271604da1c6d4db1f9907ce2cd838d07d607cc516498b9a5e0e824c1c5c30b4a1c2c298897b130630fc790928093072c7458f8f9b15fd25ee5558b3115262e2c597438d87160fec2cd80012dbe0eec4bd954b145a13f4bcb438b80021b442cd83d507160e341ef83e307c225ec4c480551e86479410a898b0b86260c381872b1d4a28cc7268e2b1d2d28ce7038c051cd2394c0bd8ce4931715cc35f86910d0126262cd8a2c92f700cc2cdc5750b3525ce5bc83b5076e2d1a4b6c3b5076e2a0248ad2df22720fd22cdc59b1e7e166c476d3771851166e2ba859a91771ccc7fb459b8b364ebc00083910a06444c75c93b6909b131c85047f592da170a350cc0d0b12162c57c459b800205d42ba859b071e0e4c1dd85a51caa4244844943300fa01dc1fd83031bda2c6c1de83a30d2659b48b386cb2b1207ac58c8b1d15762c5c567870524d91a7e6f6902d1fcd1a4e58d8b19163a3f3c58f459b8af23954000859b0d7a1a44af9459b80020ef41c7857521120fec4cd82f3286637b45528b1b07760e8c2d2859b122a1adc57892831639166e57896bb15190d962dd82ce84d309a4749427b981e39ca134c3511d01029678a82971c6900fe75892691b35000601f827b014a09a4b6780012cf63d8a13dc269014a00fc9d796af0aea1d9c3268c2884d300fc00082fb04f609a413e8275229602fca2b9295004a3b4427e860e84f700fc052800105f65d347b18269807e000417d974d014a50ccb5785750ece37b47458c28814b02944b98001007e36541f780a5006613f413d82730c1d02962ba88bb000200fc1b2810d02ee0294a19909100fa01fc2bc956500aa09cc134859b0f023a0a2cdcbdd279d0d9617e898a807f00043498365007e01268a58e46807f166c024800101fe30c434983652ea6) (q (ReplayFast.packedGroup 6 0x347201fc7052b710026004803f229500ce8b6849c801300fc0008009067e0cd419d824b07720f0c0b883a302f20f8437a8001021600cc2c284f90e06049c27e827b22ce16f403a860d045621446b8830305263d0c5bf96770ca626dc0f589f102da2c7458b89f7163101d616982f320b6194c4db8cdb00e909ee38585730b0a169419c8f4316fe1a4c1b2829302da27c41de416d975a09ec61c8f2110663224a898eaf1bfe2d9473e816d0a8e08446bc43658b4a1a4c5bf870b19ae25ec79085471d6a49244f881a72d950ce62c285a505e60b0c7a18b7f07163b32161c6df0dc105e601f800100120cfc19a833b07720f0c0b883a307f60e140bc42659d7215c20bcc10b1eea13e42b9870309fa5e5c0bc9323175a3d0c8f2826504f656dcb90972b28e2373a132c5a50d2505e61fd85a50d2605e4062860d034f13bc4284179834e0f749188293058641dc4f682650999045e051834f1f2102162c48084807f002400083b92aca0cfc19a833b04960f0c0b883192d5e15d466795a902161c0c01f81170b7a16fc83887830f02111c1fd8d3502f21a546cb8365191237b458d804124922c2c0ca917682f305e419c86a10d3d0d961158851232a4e9a19cc4fb270218320bcc3fb05a65abc179807502f213ec6f641799a16168a03ac075154904d66228b32807f000401f8009066a1c0c293857507860e8c2d2817900020ee400483350e06149c086857506760e8c09a83e11bda226ca0e41358e06149c2ba83fb07ba1b044ec87db09fd00fe0048001077255941e183a3007e15d42d2813502f337b434941358b8613ec0b094812fa2269430340419a3e3e0c7f784e11fed00fe2e18001077200240868177003a333c125869110d500260b88041007e04d400486f501fa5ac439884a1093e1b2ca1c83028013000409a8041007e092c004817927a61e041fd832d0e0505e60048001077204d42ba804102e200fca4280c50b7e01e43248cc102f23dac72482be8013000409a8575008205c401f948504960f7c3c283d927a6031406185bd0b7e01ec03b8029004e009409c8973087e002209ac041026a2eac01f804102e2521412580010772333ca82917122ba01e49d281170b7a1e0c02b82cf03f637b4228403f808200fc9e5914b0de900fe0b88041049600041dc83c3074624a419c83df065a0d9401f84a10b3500fea4284bf0aea03140618025131a56dc0bc8f45113600fc4eb854505b248c201fcf6b20fa3ae401f43658fea50745d5889b2a0a0d946f6492992520fea4c4cadd037e2c22494c171008200041dc83c3074626242ba914b290a12fc2ba85850b4a03140618025147a3d146e98f6b042a151480f8c27188e24a40df870d14a22b4a2a2cf6b000a01dc00083190b4a170c1678139095a1a4c13d8eb117d236bc7758545258d28f61ee8a338d2246ca4ebca77059e19d44c14989975655f48ae932892e707ec4b9820301025f924c1c5730d021f6c28249738f66342493f47db8bfe1baa3b2c3010cfa19e432886e289c300d4815424b8cfa19e400083b902e2092caf584e1067e5abc8a2859b893e183a277c61f17d913860b8824b0cfa19e4af5914b02e2092c958857522ba13bc281424b8cfa00041dc824b00820cec08584e10a26166c9df87890e5200cc27c8653136e3d0a329cacf10162dfa2cdc0010082138419d83fa8a2719f433c8e7689c3092c0008041066a0e163c1870285a32ca42a38b0e857f2b4c51e8ae4839319e40e4424b8cfe19f433c800105a20cec15f824b2a420fea125c2bf0002092c168833509f20f0c381833b077205c41d1838485c7085417190b106cd12761c683db872a53645754385821615d438585850b4a0fec5bf8f43070a4efc1dec9b714a248c21c2c10b1e860fec38585850002169417982ff060225ec3998ecd070a407c9df8982870b170c4eb81271ae10afe000824b05a20cec1dc83e1057e15d408591e509f20f7415d8f43070a28cc99f4385829e2d1a168c24b0aea28b2125c03300020ee433e86792a5605dc086847c82e30f040004117816e4e943c0908a816f498cb1640858b1630b462d8385177d000608b80010036021490b8170810b40c400d400180360ef4000401b80360b4408b8001010a0f5c8198d8b016e026a042c01b05a200042cd8117010a5b3ca02823f073e0c5427e925307fa09d4961408580360b4400093d10b36045c042849f23e6166c08b80850942127424f800105a2006c9e89323206608fca7f80bb073e0c541ed83c522264b7c12583e918622f74a6a956687b7006c1688001010a166c11f8117093a128453b850922464f4417e8db10da20e7c18a80bb264653fc127849f078a52b41258513037634c409f82b707b6356422c8ddf09c2182e79693b889c3451c8c787d51d3d0f6e7d58de7030639ca042c01b022e02140b8d35b018a391cb4d40c187622b0a042c59b0ae6000408b82d1003625cc89193d126460df411f80c1000a0f1488992df295a03eca6883e918625d4c0dd8bdd03f6021415b813f1dde35641ed8c3b145e13840838037228e1f6c0b843db9652478c55491f91aca0a6c78140c18036000408b89e105fa03041fe80fb2ea62ce437540c1a9ba1baa00dc2d1000203041eb96df022e166c1dd91670ca6127c250873107b6444c96f81e900350f6e00081170182) (ReplayFast.packedGroup 6 0x85c42d44cd88f65772263cac516620d7c56c44c1a966030c06282c7004e4a6a25fcae7079a2b52250c70d0e2e2c4224fcafb09ae2c2224ec70921cd11ce23d911706262372233d79b14c1114613e8e4688472c1c5898aad15ae344c59243f3a1ae47821dec3a91d090936183824c83fb12340fe438dace255ca0e4d3bf03910e2e0558ea286d30eec5af4171828a05c21b2c0ef0a450cce1dd8b7a861f054470e41f78d8e07da17cc0451ded0b7638f8812857f114cbed42659df6495a126c3d11f9107f60768cd883f3039c66f41df8e02372a0e2c58709b9069e34688cc82e3082c1b440f38b22258a06dc48709e10356034977c816f13e447640ad844e0d02046c27f22c5021667a81c4808304448b84033808200cc35e808501fa5be434a8a42810b19240194075960a26245654033810a0104004800100660c34acf914b263d00ce019808500820bf4024403380120fe4000803300120104046808507ba01d41ee904500f24c8c360914b0186009c12382cb03fe0ff4a7583c480eb15ccab04033801200048a88041264602342c280850da216942e18573229612b435f96f9059e12648998505016e0fcc52c83310e06119c3968075226256dc0508033015a3e2a05bd6f900f64c8c1ee9561018600a412384430596188c375408d810a010404682fd14a50236004800122a202147e58ca5024a010499180b707ba0fcc9d694eb0402023480a86a0816f23fc5298697047a272cab04085800202dc1868041010a3ae42ba809911fe0354a9980fd05f24faa06ac041016e0354086857501320004042830d1d7213fc47f942520fa00249798f7701b641d4ab4957d082e11cc4cf81cc81b700241fe408581aa15e42ba932300020c3400485c31bc6021404840d58aea00240e340b78082026400480010aea05dcad496af003e0c4405b8ed2811b363404640b78a0651040b38264815b03cc4bd838d072a262a050c3ab076e2ba2020c00900823d8a046c91b15362a7455781bf1555021675c94810932170a020c57511da0026004817100020ee41f183ef07da010404280f7290a4b7c61897532e9a023406d80f72e9a5d4c61892df2226000418c80ad01aa02dc050865c81b716eca8740d5849a0e2a050d0ff27ae0284b0e40b7a4ce036c06a90ff0cb902b607b974d2ea630c496f8001063232742dd950f1f9a0e2cb52862317b50236046884d26ae0bac8d9408d8dd632743118fcc810b01042de8009008202dc004808500020f8c02083ef011a015c16380ad034e4184ac241a7858e1cacafb81f9048e3f343818311087502b600483ef00020f8c1f6804102e24b7c0468c6d058e015c1dc83191d7202cc29392e7061e0c4419980ad217658b2046c00925be021400083c307c60fb402083ef077205c41d185a5011a077ca028335067e07f40d3858505ba29649da838c834f069c96f91131c1a25bc97d865d0bba2e7c59b85d32e4107f697d820083bf4b7c00081df0f6634240fd408d810a000400483e307da01041f783b902e20c64ba98eb90166149c97380fb066602340568575169d0216020800907c646b40208009010a02de0ab8534810b0104000817100120f0c1dc83e307de0fb42dd80b725be07f410083a3057e34ec0ef9405067e5e5c04284fd0b0102162d2816b0aea266c59a8085163629c460b41df8a0615d40ef8940857f0104000800907860ee41f183ef016e07f428497531d72149429392e700ce03ec18783110666549c2538b490aea33a46be8b4e816f0104004800107c60fbc39586bb0e060c3c19a80b70dd634bc37485ff130613fa05bc5251fa230da020c00907de0f8c0209167016e4b7c2df93572c3a1b2c77d41fd80ae46da05bc00907c601048b383ed07de00041dc81710632444c96f8987198202dc9ac81fd280a1924100865d07160d9440590211d66028c9da835323f507f696f8cc12226459c324865d01aa077e8a5935a81ab339c15f86da816f002402083e307de4b7c66089872226459c1f6800107720f0c2ba9341199e07f40ef8335021a02dc27f87db0cba383406a81a706ca174ca788fec86cb2c6c21191f8834f38f46c08f7d1cfe3d6a06ac6a11c19010600483ef000205c42d28041034e03dca4285c3130e5d347e583bd2e063b641dc83e3290a03dcba683c30db62fac2c2804d07da0fbc5b383650a0a03541a2841b180d0ef607b84c72e9a34bc4c1438599ba51da0d3c04100120fb41f783e300020f0c0b883a3063216942e1898708f63f2c2c28385280a0cd4a2297710e061c2c40781a70d260e2c1688b77077a452ca8943bd9316151c3548b1320ce2a2a1c5ce731c7a3ef47be908f1eb50e16004800107860f8c1f783ed00823f2c2c283b902e20e8c1c287010666504c8a585a526b60e2c368852f2e06296434995b709c61b4c57c906715f50e2e0008319015b5a9436d852f2b6e3374727908f01590e162c28987000216941a28365a29614149ad86030dd65a7c126cbdb2d4901060048001077215d44c380412aca140a020c0010012261c2ba8041066a140a020c001077200242bc8987268215d40b8950707da0fbc1f183c306321c0c126833f2e9a037c27f8365034e0014020860900ae2da21b2c7db0a2629da19cc10b145909ee260824b8d7e548437441799f7217647de416d98d640b203ac2c70c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c5c44f8b1c895f4a9400790b31b262c0a039c72123ce49940399306874b4a941698b4319ae0e34b539307001e2aa45908a910a922caa1c6d2a50ae221ac3f38b19154a2a344008b1684cf03e495281f3010a0f841ec83d705a60f2417e955522a2264c4f0869f1b4903e6133954f07b20f841f2838d0562099c8a8878316c62d7c17e86e307ae0fa407c83a5006640dc48d43a587d2191c528438d87c2099c3c18b6307ca07cc04283d907ae0f2416982fd16be45446b5902913250c3e1858753161a2c8c5478abd0e3e0d7c3838baf074a385c63d8f65104e147445442678f061e14371808503e62d8c1f283e107b20fa41e4838d16ce099c55482d30f0e0c3c82a9265165640e454883ad054a112698b8b20861f2ca458185a5163241541688b2b0e0a4a1c81b8af484cf04ec854830b001e1d24257844919ae093c813878714e60c64158952724d63b741338dd702da0c3c7748c9118923c6a539c00114e6284239dcd5306a234da257c00f20721e1c8549055095e12a4b488a94895f1cec8fb8fa51ade31fc4148b1d154a2a3457f84af169d2d9e3c295f489530ebc1d689f8871b1e14afa83e107b22d0c813878307ca479c3c286e3010a07cc1f484a9001e0e343c3800114e62c745978ac306be336a539c68513f625144fe44a9a04e1e1c5958b290e0a2c0c2d28b1905a24a1c57a84750b2e375c25449e193f20eb4508499386161cec41688cb13260a945918b252e4e2a3a4c9caab155a5c9c53f4803954a0a9458b46e38dc616fc40148dd8b0a23724c1c67b0ae648ba4b8c5532efd21ae5948b1b001e1f9a401c6c928951b8e1ec97472ce642a2323c5670ac6402a0f9c3e50c8e07cc390955515a61d24161d1e1001d07ce32383e903e616c456741f38c8e0f941f083e903e61b24b3982b988f6260c26741f38c8e0fa43f381f30c8e0f941f083e90572003c56991350e020d0c27c8cc28573191c952954f2bea23c415c8675216a181a0f9c647254a0b0c1f083d707d21f9c0f9954f2c362b4c2c28ad50dc32b2c01f8ad083e7003c56986bd05fa171416786e12fa2058466184f713fe21ac66781f28dc31a44371464785860f942d287830b6e16f42df864715a6003c3a48acf15aa202c5658705250e40dc56446478f062d8c1f28b5f0b6e0fa401989fe8c6f5a9c56b42c387c2415456b408587ae2b1c1f283d7010a0b0c57291e10e42003c3a442c396c602141f2872116bd03e639386bd2b5e18bc5398647087e566c161408587ae2b9c0428ae301f20bf45b3875507ca0f841ec8637056218fcad74637956635ac4b8408581f20bf435e8b670e9e0f941f083d907ae0fa416983c90c22417c5738a9d124224943708a8503de1acc5a3868d1e1a3a1c781880510061a7c0a7836121a211ac8ad86310c6e1a44a7b91492a3e021464840f996ce0f941f083d907ae0fa41e480f8913f1a145b440f985a62b9c54e8ae50e0a1a145b48ae301f2227c44e894d0f2a2accb72875b0b0a0ac44c981c71401264e0858edd032e2802158c21d13c103e61698a9d0d0a2da457187270d864a9407c86ad124a248436c86dd0c6218ec31c8b992b5e087415887b3132600ac55997bb06be388c7b48e9b1a82050c50a914896d3542cb1d4451997e5ac422840f9a15203e406b84c5004e50ea5b3c3e107ae41545744b6387ae249c1f08b6316ce0ebc4724b67a0aa25425b1c3d905a6247c5b1891296cb38bc1a88f0c96c7574c152894296bf479c932900a96ab475c9ee4b4f8e9e32ca5a4c3bb2acd1ffe34689d90ffe09725a3c3f707fa0f248e04b39809e47aa428d3db10a22cde92e95d68a1b14742868e3c8a1f3f5c2878e36827b4f6c09e4b35801e4c1a538c6872b6129ae35394f294a316442fb4a438e0a1c34b014a3f87a21c64b0540dda56a47f406e46f1aa9a4fa43784a3da2b22c824f8d00b0dd10cd63928557136a1c0c29f833500a927b62db90ef0b222092419c59124091a4e419869293c31ecc4c949d98d1a1d724ebc0e7096600324e5c5170a2a3dca4dbc70528210b2e69782ca934b1afc267499ba896132c36295929317087c91b498387ee5d1c1fe497b974e56b45754973875a2a5a4b7cf7b2d5200c24b6c6312b61258e3898c3292831ab4b2d492996aa2d6a48dca11141628045038a05140627fc4fd874f0bf21ac411a868b08da421c24248dd9422282c4ff8a0d141e5dbc4fd48cd9c4e38a45f848ad87ae46fa25cc71b09711fd6ad487f490d7160c7d388ac822304448ce925d2479216e9ff83fc87e7243c8f0822d07e521460858fc4871b0e340b442a795960c1c55b41f583ea0a9a426caa922122b4a233d34308cd19e633c867d0dc520ce1d783b716c5204e56f81bf159920261e88acc818325b40608a94893f127c59647f588fe160a3edc2fd1c4a27823c0c47b2b651cc630183448deb0ee4967469f876e1a7a370c23504622a1236fd0eb14091b4e40489b08d3f0ebc542469398820eac5c2442388462cca329c985224a1adc5534625876e2a5a0b4c12702d1168e56683d115450d2e382966b118a20d43a786a70c660d2c4fb459b8e1e14d22bcd1b5152d057e0af927b18a115168b489fa855f42a407c82ae8a6b1a9cb1c4523813e4f52277cb1121d62c12270d6e92ca22b8a21dc72b048610ec91444c1818a391c03c84c089bb) (ReplayFast.packedGroup 6 0x11643c8403b8b8a09747ae805d1eb617b403e8dc500763d6422c975d1cb901860c480b480773d6472e85090a2e3d4c01d8cef249e0624044848d016a1eac8c58291057e3d4201dc5171ea614240ae8e5d01f6539c6b08d590076120c24380c503ca3d4201dc5171ea6142422c814702ba011c06684ad25163d440308d711ec2115c76b803b043208347998ef9067a5f8a01dc047028e00ec22c8840810300a42058cd080c30204102843f07fe49ca02ec07d1b8a05747ae825d1cba04247ac85c50bd23d7c0d58cef01f605bc7a9806100ba142404781312965023e72e812b1ac235640478bfc8263118484f809709f63342030cf59096a1eb202ec10929de21c443987d3108a1ef4098806100ba4dd42768d61090652ca0b7c109089a12c428f94ef10e221cc3e9884513ae04c46b0805d29ca52ca03ec25d1cba3d740c2814102123d642e2811f0f861f248c587b102de3d6c2f68459232e142428b8f5305223d44243936b19de03eca738d5900fa1052148d469251635846ac84ad26e905be0a0825d1cba04240c2811f0f9a21a43e187d91eb217140b285e91ebe4e842c781ab02de142428f8483090e33bc6b08f53269e3d4407d81e5af92190c0f2425d9eb204ac1488d6107063d7412e8dc5028204141308cef2c6601f42ae920c84bb413c1c18f5d0522358412e8f511eb2171427d8f5b0bda128c677848d03f23d4c2d9928a870709747a88f590b8a179c2f584fd1ebe3d6c6e2851508b22772148cf590b8a4c8ca17950f013e33bc25689bf249e37140a0810505223d4c22683831eba179c3c04383891a066c27687c7023d0a46a8784c5235109860cd939729e90976207825d1ebe179c2f484fe84bb3d6410984530b8a16948d48d611ab212d4a57421389061224b198cee835f3a440ca816b1d22050c7ae817f1eb249c43ef87d90b8a39740748cef0be605bc6b085b5270506ae9278189011212349c280b4832b397406dcf5d2e7a036a0a7c105299d036e0a781ab032a0d740bf8f5d034a282412e925f1c2a09846e29495112e5d0427d87031e7a1dac2b28ed71ea228445078757035e1f944228f571eb217cc148845301b616943c182131452284a0d7c17f035d09860a7817f032a497c70a88271eba04743e287e124e23d6212ec82704c252546e2825d2dea385408e87c50fc206b67ab81ac84c306941fc425d8a121d6492f8e1483573d747ad85d502fe06942fb8a08832b053c0bf8f5d063242246e28149032a3d6c2ea81af0fc21f8c3e2886527463854b7a85090a9611647ac41959eae0654284814f063242246e28149006e05fc0d587df0fca1f3c4528e150a5a3d4c2ab825d040a08b4bb38f6084bb36440a74195829e5bd470a814f063242247ab8dc5029205fc0d587e10f8a4e8a0a7c1a510b606940bf91f5029e0ff41d183c902d628041848383105a232c46c876714222cec76d8683141a1b9c50591010fd6284a0a7d1f507923ccc0b5817f034a216c1fe83a3029e27f450089ff07820f0c185838313f22844414868d046619843fd870504c209748578211228505fe7ae81a51d42065c0bf81951e7a39744408cee913f15d47af486b8a4a4a2a42bc10b26463d2a41ec107232d209e0a181491c2a20060858dc48f5b4c8c6b0407d9eb201f42e2815702ca05740b1813f01f63d6c6e284591ab200dc7998e15000a1e1c76b826d0f861f243e687cf228e2174b15836128c509b625596b506323cf4837827f04d91e1e08293ab06424cda2aecd610946371401b9633090603ec70a8d59000a3d740dd85c50bd23d6c22c81f91ea610542ae819d1e663cf490383e31dae33749da8321260510560a0810510ae047c10287c92f9220f420a8f50894758cca8386a30132128c9d7810d280a0f042f4823d11ca2d2a251c15d01f6042c99181bb1c2a35842e28787011e4ebca8396332d5e120c23a9227209e0c342f48f5909463d6ca4d81f91ea5023e7ae8d611c2a06ec72e818b0212023c79e83ed07c63ccc9da8f4910ce1f5c3ea88210f7a15f42f48f591eb63564a46845906d64eac7a98f6129623b5a3c3c15d01f616440dd46e38b2e58ca2aecf5d033a0fb479e4559845a35c22a4cd851aee35fc22994b68a3b272c7b843a59a420e9466a44af9a420e962e78d1a871b1ab431995292c750c3e56a81ef1555099e0dc81b7010507ce2d985910ab903a624687ac808b021c02280e9006a0be48c940f98d9a1b1c85a408586a65d94a47407383e602141f283e107b20f5c1f482d307921b8c07c92a520be01cc13383a5061e4784896867527ee0e321d2d2a505a655548a8838d9ad6264a187d2a505a62d0c66b813b088a0e348cd859f2efe0c3c6b5800f054a2aa21c6ccd716864a941c687212d4e1d246b5800f16ca58ba133c0f907b21b8c85481f316c60f941f083e905a60bf48138267074a12bc8c4851c874b5dfc2b385632071099e17b82fb00e603e495286e307ae1ca4adf88f1088242d403f96d5021641aa039c0f9254a1b8c1ec83d704ce01cc394870311e20c441d282fb05ee152409b906a8a9315640938e98874b335c3fa844080e7099c07c92a50dc607cc0428b6307ca0f841ec83e905a60f24039859f2efe003c2b3856315522c845959039054a0eb45484073a1520b4c1d282fb204e01cc257851da54a21ac3f38b19154a)) (q (ReplayFast.packedGroup 6 0x3564256826f1d1a00e46a4403b87d259d2008c0111d22023c70a80411eb6051c023803b00ba37140ae94052e9a33bc06f80f71eb200d46b0845900863cf41f683e31e663d249da8077275e04a472e802d02063cec6868d99095a5e843ea8f612a7e182ca27407786320cfc1c2404380223a4401d805d1b8a5d3407b8d611eb2037ca028cef011e38540208f5b028e0e8c03b819f030e3d7472e84fd1ea2084c0218f5f0b9a145425a9172808700ec0088e9100ba3714a028cef074601dc0cf8f5d030e010a03bc03b00223a4402e8dc5280a33bcba680f71ac2021c0208f5b1eb2116401a808f1c2a051c50480e305f2174c7ae8077067a3ccc305821903863d8406d87b922fe01f203bc0111d2200ecba680f71ac23d64a028cef011e38549d78c0b1cb901760088e91007601047ad808f1c2a017479e807719de066450480e3027e0c6418f8f332cbe418c1f380df01ee358404380851df2070c6d4943e827f04644fe8759168a151c507407780ba3cf401b80111d2200ec0208f5b011e385402394ad26463ccc18f80771ec240ac6ac8f5880ef0044748803b295a3ccc0478e1500ba3cf403b83511df20c7c1fa80fb023204fc6928349057627f4a5281831cb904fe0088e91007652b4799808f1c2a010402e8f3d00ee0d4477c83f50f6642e491583d507b20aec3a494ed033a060c7ae8e5d27a658ca03bc1051a1a22ac3e8405d80223a440478e15020a00dc01d92df00823d6c1f683e31e663d249da8d9910ce247c7b087d70fa21f5441087c512fa3b5c02e807704da33bc7ac80111d220fb404783e3276a3ccc70a81051e92219c3eb882112fa3b5c3ea87bd0fa21f140208f5b1b323d8401b8147008e116407691470c16070c06d8d61272a3974a87942f057a180490140db810e52344f48f530526373202ec7bd00223a4401d911325be023c70a80411eb6051c02381bb29063d6406f80f719de11646b09147010e52344f4860b1ea60a4c0e18dcc80830044748808f1c2a00ec0b280411eba017479981bb1eb203dc07d8d6119de13e46e2810501b606642978f3d07c63d2443387d50f7a530425a889e81b70044748805d011e385406d83e3276a518206dc0111d22023c70a81650076444cbdc81bb01f633bc07b8d611eb201747998f3d01c60c7c9e3865b19d63be463c8a0c80bb00ec0088e9100823d7427c8dc502ca023c70a81bb222652b483183e707da037c07b8cef1e7a35840cc808701c65ee404283732d4e3be42b08cba8083010406d801107da3a42020c0db00223a4401d8f3d00ba067c020405d80ba3d642e48f5f01b616140088e9102ca00ec0dd94ad01ee33bc09f8d6081b701742c280111d22059401d80db1e7a06ec7ac80f701f617246b08cef1ebe067c09fc48d271e280c25697a110d6129206dc0111d2200ec88980db00ba0044748808f07c64ed448f94e119de3d6424689ff1592162c9098ad681b70044748803b25bd01767ac858500223a440b2803b0376282407d8cef091a066c5788d971b890106a568cee802304fc72e80db002204fc72e803b1eb228242e8889e802304fc72e80111eb6209c01d817f09f237147a5818f00824c8c79e8f5f1eb2358425a85d115fe32b42658b1901665a3ca43805d163e38541c784cd1e922a94a2483d10fa6518a09fcf57007604fc0bf8a09027e5cf47ae413f80223d6c27c94cd1b89038e1438d14808715d472e40118076004450485d91eb1004600881a502fe010c2ba91e4808705fc008882700764c8c6b080e300823974bc4817d02163cf470a80091eb217646d389370a12145c7a985431eb211643979323000a04fc016802b021e010c7b0874d011a5f5476b404388c6010a09fc573292e1d34a86813f02b639648a580c282b7186c26193bc827f118c0148043a93a1c0a020c57502fd00460d28f5f0022142428a8e15288a010c7a28f4b2dea216c02040439ebe173c01d8a0880233d7c2e7803b14123d7c2e7882702fe04fc70a804309fa3d4422a854b0f22218c00888390825010e6e280431eb104fe42b8d611eb2173c0a884590a962194a24413b8f8a1f84be2413988c6373431196128263070ca6d40e9a986219a05ad18d0a95023e7ac8157007606ec0858dc5016a0fb4799814b2a22397401b8157007601ec07b80fb011e35847158cef0a5e4e3c5048a050912138c26f8f51141a0be48de860519b902d6027810b016a055c6e281a511223ccc79e95111cba04dc01680251da60c7c0c189fc816b3cf4a888e5d02ae04dc089839b1e920dfc0858dc503062802047cd61095a12d4bd08f5f29f214cc0ec403b8b2202d49f6808f027e00ec09d8e14816b023c09f803b233a3852047c591011e3a440ca8591011e3a4405a8f5b1eba00ec70a85c51eb217cc074852919de04c4256815b02724e0c01694bb2f4104c62c8808f1d2205fc7ae8f5924e21f7c8c585c501d233bc07893750f59023e05a8f5b0076385404793b11cb9023e047859102d64fb205ac03b1c2a20042c88f5d016a54dc72e81310076544470a41318b22150c2fb40b5823216442e287c50fc202d47488ea1035902d601d8e1502ae17143e6885d1eb211642a585090275023e01d93591c2901f6a6584fd1ea10176ad4899b297500ee01d8591035d00ee2e28f5904ba3974084803b0bce17ac7af8f5b0a2a) (q (ReplayFast.packedGroup 6 0x489c57880b121d22bfc3668d3918e644140b58c9b0346052452f81b30fbe1fc441783d30b5e0c1c2859640810b12d46b74077851e2aea021c077163e2c645048043010a2b840438aa520b2002491140858d7a4fcca1583b90001010e58c8077163e2b3c5048085151a010c35e893d01722a940438ae107ae4fcca15885f268e46b497780010066072488995071ac643dc60180b115e102e61798648810f2c6403b8b1f159e28240428a8d00860a4c043863101720b4c0399167100502e603b8b1f16321af4a5e4087963201dc58f8acf141202145468043105620a4443915b162e459c03986e6810b2c6403b8a69163d01de58c8077010a1a5c8f68b0b010e426457f82fd23762b3c58b968b1a262a92043cae114125a9c58e83af23da1a5c17e91bb2d162a941e78235162e1abc5858acf105607bc414882d110e236416e8652810b01dc58c8b1b010a31a45704085963628241478abb00021c1ca0f8b1d00fa0ed43af88c7117e221c80080d5010d01de58c808500ed02365468a09076e1c1404689d880ef2a3450480b9163a0edc58d870513b222fc8008077010f021c5524077951a282405c8b1d076e2c6c38289d9118e221c03b8ae101ab1a44360824507aa0bcc16488850dce07ac31888b5162d02e603b941f15c10216b538b19151a2c743468a09076e021403e82531412469c0378b9d081e073c3478af0815f13ec3a6408f87720c34515408d917e4004043d109159d02162d28a8d1412010c037899d039e2b3c552871904620f4435b877f11aa1fec1318b9d15e101de04285a500ee282454683ab04660df43b8806f039e2b3c44d955d105220b43fd88d904c6449457892a9162d021654696a7163a28241d58acf2aba20b4465936300fb489c350407798d22c6a02ecacf113653ec58f404387620edc55d8c67163901060ab803b821604dc1888342805b25e408f4003800635940278d37003e00b401d8d6f0086351c0a1818f1a5a494c9b980408087000c6b280511aa6013c69b83f107ce00446ba82c712be25da01dc02d000635941f6803b1a8d00b60018d65005a35bc1f680431a8d00b6034806d00d6019c016973b003a02fc35180031aca014c6bd80511aa6013c69b801f0746017409488f51a5a0c6c3b48907075223f46dc88f925320d4c4818d750c2645841ea89fa80bb000c6b280511aa6013c69b831911f20d4c6ba83e507ce00446a380ef028601040a78d2c80830c64034806d00d6019c016973b049e000c6b280531af601446a9833d008231246a4403b80a2354c010802d000635940468d49040e013c69b801f292e34b40a0806900da01ac033973b04f2004400e80bf0906014c6bd80ef03223614a6989c91aed00b60168d471926000c6b280511aa6013c69b8069003e0084035803b025234b40c688f5008635bc1918d4903d2415448383a911fa4ff447c83e506a635d2021c0031aca01446a9804f1a6e0f7c1f58d7506ca004201dcc93005a0e2c6a380031aca013c69b831900760cec6968105031a533a01dc0031aca013c69b802d1a8e324c0288d531ade064c47c83531aea0f94008825711d200e60f38286805b324c0018d6500a2007c0168d2d24a60cf419d8d491ade09641f883e700220b1c143895f12b900b60018d6500a20fb41f883e71ade0044163819912be23ba001c039000634b40278d370076014439d94a3028a354c105946e8007010c01d8051009e1cec6a9820b1a6e05140298d7b00ce007400280bf008201743eb813300061e7c01693731a8d017601c8051009e1cec6a9820b1a6e0514a3a404380720144027873b1aa6082c69b80531af601a40338005192600d402080432bde03ac00883ef1ade23e40cf80af1b0a5dd44d04043806a00e4028804f0e76354c1058d37028a00141c594768083112c2278d7709f6360201cc069003e00840358319007235240f4804104fe35bc18f854e808301ac18c8021007235240f4803b00a2013c39d8d53041634dc0a280531af600146498035008634b4a51831f0faa35bc139801101d64df4bb3844b1b12180c6bb4039863200e201dc03b0f92014c6bd8d7f089a01040278d370a3e361c0288d53041601a4033801d00ba34b4190831f274635246b7906f1926066c9808d8528f2351a02ec04100870c6406a4041809e34dc0298d7b0a3e361c28b8d810a12014439d8d5304160514034806d000a236c6bf844d0076207c3e481710e5e15c42f285e90956351c696937309f61e7441c85488077014c6bd8d7f089a0144027873b11b634dc28f8d870a2e36046a9820b028a00144dd91471a8e17a44d584db09d613944d189af21c6268201cc069003e2662016c15d01f606ec2ce802d2a0e294a016cd7f0d46057407d81bb1e12057407d81bb021634dc2e284fb1b02116401c93af005a5d7469e403982ba03ec0dd859d09f6360420b86a30172042c69b8125078200e4b3a803b2d5e26fc41183e7047a41345a487b3251635940188d7b0e76145c4d34039878235bc27d8d8108b2057407d81bb0b3a17b420b8d85021634dc69e8109031603ec0dd85c50f22239401c402d821634dc28480fb02ba04a4016801f004a4e4c05f80391b0e447c28a851f1b0252ec6bd40398b3a120c35185c50a1203ec00285e91b0213fc6bf81470a2e107422c8d7b010640e421f93e1040a) (ReplayFast.packedGroup 6 0x14c00f801d0042013400d897f06ad102e00e88e500ce485c05f93f70cee1dac4c88f630aea3ff21e1d40328fd0e16029804d09a50b766118ff484e709cc16e8053009a471a1abcd9312590b76139892d0543014c0268d9284e70b74026857504e655ac2d983850542014c4cb892d126a5c544a142a191ca007c16e801d02ee16941508357125a25247cd83b7076a24341478916870b09cc809838487631cb495c438591ca0d5c2c6892a84e70b742ba827311fd0a8613982a085bb09cc034806700d601b4a558357123e0b74472858d229624aa16ec35711ca013416e890d076e4d9445f900127d244244938bb312250b761ab88e5049e0b74489910911a21e549788917070a567c4d9894887172434acf8916870b245c8be890c84e70e2c1c2827311ca01a403381bb00650e2e35e91cd16c652fa1c2c5b704e750ac4728053009a471c88783c92aaa1af41ab892d1292249c1398b630e0a244c893849b12550e0e269892c86cb18c48c14357ad4e25421a5c6a914610cf60298051009e0cee7078f170a2e3c7218dc5a928a228f217cd0430eed0b96286850e85bb08ec17686c123e10afe029804f27110af62dc9128857716d489442a180d2019c035806d295501c6319807085233ee42598fb284ff01340018053009e3f6c7208fe71cea3b24259937884f344244fd42738d7a574c026806b05e60f6492b426d98a25b82131d20f0ec109762de87290aae1c0c4288c2a84a71aac1ab424b8e3a5492124d01f02ea05cc23d85bb0d7e1a44340824912dd084e08a8dd502ed083632b8d82840f1c349f8805a83cb576c59541d98e4e58a20d9d09d099106be4f2875e835b1acc38e81ef114e4be421288050df9039638e86b3079608d418586191106222c80b87950f32206444c95ff0556433c1aa80e5042a0b943df937482ff1acc0bf41aba17a1c0a0d1c6a326dd06561d789e5109d064611983ad1d820e020c3c1df0e0505fe38e81ef27cd05f6ba4870282f30eb44fa417187824bfc962924506de403a0b7c3b71281053e2db857c827f258404841378d5611b426b84ba82671a2c35a874f0b0e16ac91088c7117e212c4299001207e47a48888777271a0a8437b86b8823742cc9de874481c711ec125956a81b714ecb5984fe81ab03fc40740cf8d9a4c6a054c175015102e610a82190db102560bc8eae811b57ccb164077a54a485474c405d8aae003a021cacf002616940218a0900ba2c6c000800900ee2c7c0df963715c2235418692f3110e2a94b1d8b1725f6170c23d86c5011a40c48708b1d15e21a84ac3408d811a415458e40779412004c02e800116362b3c021807715c24b0497992b9151a2a943938859162d01de504801300ba002403b8aa50d960f6404a80b9163a484c8188af1151a1304b4440b99412004c5678b1b0b4a010c3428705075e1d7446388c52ca216f42df8b1715fe1c9c4aa903715e1025603b8aa507b22b3c1858013141201740048b1b00861b4404a8b1d0d0a1c141d7928502d616fc8a5816d1f1102561ec8a09242640c457884c1206a2a3203bcacf0616282402e8b1b00860f2c03b8b1d242640c45788bcf151901de3428705075e5b5c3ae405d959e004c02196a7163a1a1403b905900ba2a94570894515764c1c03ec5bd001d01deb538b1d159e004c2d2804314122c7c35487190eee234480b8795148a2aec03b8ae111360ebcaae89011d8e2a3203bd6a7159e2c7c38c8a09163a010c35480130b4a1ddc4688795148a2aec46a886d100e1a1497983b92a2a023c552833707a21c8c58b95cd151a08fc27a405d8e42010c3428755141224f41eb91a515760174441879524ea16143509187001e4174381405d87ae459c58b93f30d922bfc82c8aa5002612142de8b0a8027010c50496a7163a004c57083af00ba2a94567882b105a232c03e979a80bb2824b538b1d00262b841d7804300ba2a3403b8b1f0d52595c5674077ad4e2c740218a0920b24b241ec917916362b3c3948b1700fa0d2c585405d9d8e2824b538b1d00262b841d7804315761c2403b83d900b901de55d96a7163a1c24504801315c20ebc0218acf00ba41644f59179163607ac9368b168027004c1dd8077154a021e1ea890b26460da203bc0432d4e2c740438b1f00262b3c504910911a21e545228076810f004c56783bb2d4e2c740218a0907ae447498a9179154a2c6c58b81ef00fa27da009d6a7163a010c5048a8d076e004c58f83d7262a45e458d8b1700fa1a9ca7989f705a60b540f5948b1549004eb538b1d14122a341db8043010e2c6c0098aa501722aec5228095118e578457840b980860b5411896a7163a28241db808f039e24243ff87f70dde2b3c80083d121bd025602182d5046228241db8709148a1ffc46381cf10da1a6c96e91d88027489c50480432d4e2c749798abb148a231c4258a8d15e21a848748aff0d9a34e40218a092d4e2c749798abb148a231c42590e9016223243ee886d118a1c241ea82930d520edc342874f127624dc49e910502d62b3c64d81a30e320c1c0d2814914be046408d941903661f7c3f0918b105e033c2d7850909e6443400989db0a363182009c66f0cda17f404a8012810f010cb538b1d0d52282454683b706fa1a143a7893d0e0a51b4521875d079201f446388c51192212c43688350fba023455292f31576)))) (q (q (ReplayFast.packedGroup 6 0x53b4503806b24a216b49fc89fb06960b544fc406faade15f42bd8703014e084a036c75500ee284c2d2806f141a1a1407185910b66281ca1a88d510a621b413f8a030b6a281426b89392b622ef4212863114164a647ec83a3140601dca76928d00da1c040b9817524a227ec37d89f9086a4fe420d803084ff01bc506901301c701dc50985a50086038c50787050e1a58dc9748ec511a6280c2c2865e81c7010c03b8a130b4a238447180e3140e170c0778a0304f7165c78c40efa8a2235443687170d52161c2719367176e0b8417c80ef02a2085c22e914881c7010c2ab92411406508c910870913f901be34882bd140609fc1d1806f141e1c14974921f0086161407185b3140a281c3488077142627fca7691b300da27ec6898a0b0d765154845841b071501be3488077142601bc4ce91a723da1ecc4fd8421083627fc50391c30886282c6898a0508f609ec24c427f8d1640149a1875d141e161c384864f008627f41b9827e857b169403b8a1318aa282c38a9159057a234c41a8b9d141e1c149a4858511d50af662a8a0b0b4a01dc509915911a6205415e89fd076613b44fc86c113f627fc12695c5141d0af61d18c55141613cc33e86c113f60af41d6967913f10af633e807714262804ba49115073e27fc0b992fd0c620af2279c47509e627e41d6974926aa1c0a279c07721c245f4a7644ed87520ecc500956d13f10e0620a88328047452c0ba802304250396185838080ef01dc2df976301c913a603986e881cb01dc50184e900ee28140d6863101ca283c2db80432e32190450541ad940a01dc0d69191140613b450380e5141e1d1400795a7141903962d296a714221c1407244ed8b7a01da274c5bd140d06b65028077035a464450142498b22010a0d6d6a714221c8450787050e52281c2d280e58b6e4a4c0214077a54a282c0728077140e06b439090c7023644ac50241ad80ee281c07292a51416092450684e9140a10b40d68fdd213a589a274d6a714220924506952314061a2c50792a5141601dc503871b01ca413c90480430b0a151c7f889b709ee18c4b134249941e01dc50380e5254a282c00786331fe23fe42a38043209e06b65038a0b140a4ef48954077a54a282cb538a11242a40949128077140a28344fd80430d0a13644ff925b071a283a072d2a52d4e03945039215204a4894b0d825d11b901de39491410aa6042c03b40e5a54a5a9c2748a0d0d7a55548878a0f0792488c124942b13f6280411a8a0b13fe07bc50887050a121d3c913891b095a11ec0d6851901c913a627480430a12003cbbf859122be053c4f6850307ae4aac9d744e98da24a94b5385a7140a488c86388dd241109264ff8307061627f49888a008007000c12442138006084a0d5c003035504fe001813e89cb000c32342678006099a26fc00313e1136e001876489a7000c32544c38006157a25dc0032b4512ae00193448947000c328449b80062d2a22bc00324f90246001809085cf000c173444b80063b4220ec003278510660018ed2882f000c7714415800650a2205c003239d0e2e001899e870b000c4e0438380065d6a00ac00300290d5e0019104867b000c3764239800608e216fc00320750afe00190f4857b000c20c42bb800643c2150c00321790a5600190928523000ca41427f800615ba139c00320f109a6001914c83e3000c83641c18006414a0cbc003207102e6001900c8107000c805406d8006401a035c0031e4901a600190a48063000c01840678006020a029c00305bd014602884e904d101465d08dfa809f013c7dd85d91f6d013e2e78fb4809b4734004910e804338f46ff85d91c75006e00d96ef15ad007e38286850eb6231441a88c710da221c2fc86a70c6627dcaf8870f2b32570400e80b90dae054c235954910de1ea414a81c103e1007693b853480371a142df9215218e59cc90492a5159a443456a858515a21c14af8875b2df6231c443859a800701340298003099624b41508003803a000c00d859911fd006e00180432ba6250c1c2801b12590076001804300a601344a8801d2ba6250c1c1801b803624d4139894700a6260200ec01d11ca006c00180430b1624d4139894700d2019c035806d2956468c2ba83af076a0edc1c58926803b239400d80030086162c1398947126a23fc00782be8007169400185e9243225446ae806900d6019c036801b04e6251c00794ab126a50d446887950d0a1aa44728053009a4a042b289490e0a51b40cb966a800700842d2806900ce007c00e806b00da05dc15d85b70aea24b4a55804f12a223941398947003624d4a1a88d10f2a291448b92f31226014c02685f7067a000c14d82a300220fa4148404fa3a60086034806700d601b401085b7295500866ae801b126a09cc4a385a500422524b1b88d5110e21b4b55894304e6251c02980512f5e452c33d892b0c561a1c4b64021803612b449a8273128e0144bd7914b08d64d2c49594671285006e010892d0036014c02685b31b25008615e801b935a09cc4728053003e0074010804d003600244bf8b390166364c4e8401b8a122644205801b11ca007c00e8951008605dc493858b04fe0ebc1e284f923ed006e205801b04e62394034806700a60144027806b00da0c3497d865d2c2a251c4a880431292250c48f94ab0d0a162c3828e4513ee0d4c881401b91ca) (q (ReplayFast.packedGroup 6 0x3eac2e78012801b142408180591d4e14b47ce8fa5001a05246ec84f909f63eb4a638f94801b0164753802d1f5e3e942e880f1089a14b47ce84510a12040c50484b11ade00348cf44b182164c8c3b6444d8a5a3e742268fa488a301640168970856b016415a802d2efd040e02c82b5095a00b47d78fa50bea12c408142b580b23a9c0168faf008606062e88fa4829b172c2e78fad09f23eaa02cc10b1f4a00b47d7850f1f5617340098fa5005a3ebc0a68d6f096a143c02c85ec829b14bc6ec93230a6902d65b68e6a80b3143c7d58dd9029a00dc7d2802d1f5e17349ac8509000a35bc073818119fe016405a83f108a23da433a8e2d22e6086410584831f623c3415a94d0816b3e4c7d58dd9029a11642e68011053a02d49af40598a1e3eac6ec814d006e3e9422c802d1f5e17349ac850907ce0fa47b48011042a01620c0c52f1bb2060429c453596da14e2297c50f26b214247d58fa508b200b47d785cd1bb2544441e8e6a8a1f21dc97144f581ee5d4a081d39b1f3900b64c7802d0206041e67f80ed1f49040e0169323009735bc0738fa4805b3eac0818cff0216157c7358dd9020e153c7b481530a9213d47ce804b089e517c28c802d1f2913d62af8e6b020e14bc07d854f1ed2054c2a4815729ce14a4002945f040a08646b88fb08207153c7b48fab02a6157c2a48e6b0a5e055c29a8f9d0a6614a4a7c9445020637647d284f509123e54287851928bd14d62a78f691f56054c2278035009614d48a387c90abe39ac9ca810b1bb114d62af8e6b011215242a785190a6a3e922afd5110a5d153e29780af021615249a0854f0abb15d4795454f81f6208ca5645498a5e042c6ec8e6b1bd62db407d8bf28a7354447354535af663e5228ccf6904221464772452f815e042c13883c48a5311647d2451f81e23e9228ccf690432180c7d8450f80960014a348f9c89eb42dc9ca426986de298c1a040b9844602e2115c22b04d113ce159953089db26348f044df82d659ca011c0230e050c860ba821285cf191448742898e4619143a341e385ce08ec351828d051202ec0f1806685f305d4018411d8aca1c8c98784de80bf16ac2c382f90dde4a1a005c04704220c849ce811d00be1f24005911889bf57242b2859106f2492c281405581b601542814499862a1c0a0bec17d146d0b2e00a80d305ea428c16544678e0a151c2d392868717154c2d9904f21de164406d850302aa46721acd53d28a10bb65c389fa852b05d414a42bd956606fc558427f8d9a519213cc6c52ca900f601e86bb09bd00f635d803c84870edc4ec41e98e461d1a0accd3b0af503be383870d2c95038e8b28e8f01d6334a057d6a7142201b445f900100ee284c07780a784f218c40ac854301c6282c03b8a13015e283435496a71422029c4fc868d00da22fc8239001118a20d4463886d13fe1c64b759427227628041e492f313fa5904507872303ee090c0f485a50c12183433b84f70af509e60ac854301c6282c03b8a13015e283435496a71422029c4fc868d00da22fc8239001118a20d4463886d23b21b5c3db89fb05a627fc38c96eb284e56d450083c9141e4bcc9ec85650bf64b320acc0e31416056432080e314160564391874482b35a9c5088077142602bc506806d117e400450796370b4a056450385a90dbe11ec8ff804282b301dc50980af141a5a9c508806d117e4004507805b079258dc2d2870d01c6282c35480a713f21a344628815118e21b4395815913f627fca7692b9048a27f45d4830706be07ac1ac812b0a7905660718a0b0b4a5a9c5088077142602bc50680a713f201b4463886d05aa47643189339140a16ac37f8043241a280a071c077142602bc50696a7142201b445f9001118a44040718a0f0e0a59444ff40e381c6155c071872500ee284cb538a1100da22fc80091590b4a231c44385390a7a1c0c21293b302b2228caeb40e3ad4e2844503806d00ee284c45f900122b216a4021904f0dbd02be03b8a13015e27ecb538a1100da22fc80080e2815f02bc505863f2d0d07ce2d481cda09e010a057d6a7142201b445f9001118e221c03b8a1322020f2417991b30dd6516c17540a7ad4e284403688bf200201dc50989ff04f25a9c50889ff00ee284c03688bf2002073450083cd284e283434b94ed015e08ec17680a703e6281c8de969c839b5a9c508806d117e400403b8a13077627fc884808713f502beb538a1100ee284c03688bf200202bc077c9fb01c744244ff40afad4e284403b8a1300da22fc80089ff22165a2c50640a7808601dc50985ab24062812034c23f20d223dc8178ecf01fa08a4034856324d501b60369227014e010c0578a0d00ee284c03688e111c6280c97492210b0e283c384846713fa0e8c1b980e3140e5c24615974902164c2425440e38b5203ba057c0a70086038c501868b25d248842c38761141e1c241d1864f234e27f41b980af21a9038e0369226814f038c506869100da489c87791ff0b2209fc501956f0cfe19ec0538a0f04264014abc89f907660eb44fe8a01236601ac0f08609039a18fcb1e427f882a4142071c06d01c615942c885ec81c701b450787052cd616140718a0b0c6601dc509904f140a43b450385530a06042c06d40e38d0a01dc5098a0f0e0a1d741d1966b0b0a1c3403692270afa15ec827806f14062814380872b09ae) (ReplayFast.packedGroup 6 0x1c6ec800d1c5e05040538d6f00321424034923301b603347b487871dca3eac28b8f9d006e011c02185911bd63cac07d96332a0e26f4351826f0022230c84b82151cd24a2c8ba8f0d01023704268961881b7001c12481c6819b01a47d5800d1c5e029c28b8f9d0032001c6ec8141006e058c02185911e563e9407d83e70ab23e4c1f88fb100221b5410b8be4814f01a47d5800d1c5e001c6ec810500c61e42042d4ad0aea02d2031c0690a523eaa00cc01900d23eac0068e2f000e3764082804700c652247d24063801a38bc0038dd9020a050408f87cd10ba01a47d585171f3a018c2a880a71d4e51841b08f6907e20212053c00d1c5e001ca5c8dd880d3003471780071bb2041400985c500d23a9c28f946b002601a40038591038d02160088209042e083c7868fb102623b92034c0af002617a47d78fa50bd605942e2800d1c5e001c6ec8141006e011c6f58f2b01f64c8cb1995071ade120c12780e7137212d47ce84611f1a065c10280111d1a4eec22d829b1f620884786403586a20212009c0131f5e3e9401a8ea70ba2010a01ac4f500263ebc7d28d6f096a010c2e885c91d4e3eb40b2975119fe53043dc84f71f2a114c24493c880273e940068e2f000e3764082814100d2029c0098165285e5d446b78cff04c200d2053cfa5000e376473580a71d4e03c4a6640a79cd6001c6ec8165015e5d445b64069814e004c0038dd900d239ac6f58b6d01f65de2034c01302ca001cba8855c80273e940068e2f000e376408281411d4e03c4a668e6b04e2004a02cd32311f500d62ba8fac8033001c6ec800d26a638ba009c13b023d001e7d28019000e39ac02c80df002603fc00880f71ade03ec67f803500d23eac22c80cd095a01ec2598f9d087e00bc03c80db192a41ec14981fb1e19036e009805901f633fc00c80071cd6037c07f801101ee35bc01a80691f56116406684ad09663e749458f95091201ec21f83ff0f7620dc47340cd801a38bc08493750f761f4caa0947d042e08247ce80899f6202168518f0c80d3001c735801300b203dc07d8e2b19fe35bc00c84fb09f23e546858fad278a062425684b30fe63e741ff94ba80b30164009815d09f201a42f481ba80d3001c2be405980260574baa80591f5611640068e2f000e39ac00997712ee63eba02ccfab08b200347178147000e39ac009815d008e3eb43c9805919fe00d40c4848d01da53243d787b510ca1e84424820509e2019c2a585510a2e18ec7ce84631f6101663c9801900263eac22c80071cd605740068e2f00b204a401284ff017e120c9918d6f03f20334beb8f9c80b3001c092914b017e009e013844a800f004c9d7810d00b20214003974d0bd2022467f80992c66541cb57849b03ba01a2044c007021a004c04293af0a4635bc073974d0bd23eac22c800d1c5e051c2e280591f5a00640ae8047006a12340fc8f9d22d6022422f84fe8113019c21f8205095a3a32003c013010a01647d693af063200640068e2f00f6037c07f80f701f600446b78cff006a123404484fb0bd23e544c384530e5e0dcc7b48145042a001a044c00d1c5e011c7d58793028e11640fc8f9d22d6110c21f84ad02863a32042c0591f5a00640068faf0b92021491985ed16150216009806119fe3ebc02c8fad021a4ebc27d8f9508a607f46b780f70a45018607d92d080b313e400680590aea48ca02cc01300b213f47ca940519fe122400c859715dd01660068e2f002613e47d5814709fa3e542f391a90b3a3ebc9198d6f2c66018467f401980260034717850901123e5400c8fab028e016427f86e319fe3e9407680db0b8a179c8d48cf3010a3eba06dc01302ba0164044801909fe3e943718cff001a38bc7d581471f2a14240dd80f71ade01842ba8fae80c303842e684b519e501660448f9500323eac22a800d1c5e39ac02c8faf2ee600647d580591f5e17347d240599cd602247ca80191f5611540068e2f028e142400980db0b8a152c02c886319fe45fc03040db9cd6036c7ce8531001a38bc08480891f2a00647d584550a12004c0ae924b066e1fe483e8ee50faa0cc47b493ab01be5d3206dce6b01123e54200800d1c5e042400c8fab08aa14243fc87910fa21f5441c883b11ce27cc26a8fa4803302247ca80db0a4a3e742008eb90a4e154c0068e2f1b9236ac1988ee51ed205141088013001a38bc02394051f4a006467f40db8aa6004c06d84f51add036e27c8fad01123e5406d8e6b1f4a121c2298013275e3ebc28484b503fa210c67f8f9d0132040a06dc4f92d45022627d84fd001a022481180da811300347178fab028e1424009804700b233fc01a80890b8a3e9422c80ed1c5a152c28c886307e245fc0088061041e39ac44b8ee48113010c27e879280c302242f38fa51f5a1234076806080b3004c07d85b32e99004e75381491f5613e47d680590026010a0a4c543002647dc0214143842e08247d886231e1901662eb8fa4802716447d28fad0bee13ec7ca84870aa6158c753851f0b8a004c0068e2f028601641ff84011f3a16d421f405988a6104441c94b480273a9c7d7814d00b2004a081c52b2ade06aa02cc02d09f217ca006c00d056900b62fa8012801b00b400680591d4e040ca2294871bb25db4735402d80b23a9c01681811f5d040e0068059290e4f02006c02d08a23ebc02c8ea7001a))) (q (ReplayFast.packedGroup 6 0x5d346ee410381720fbc003800b014d039e56b8ab107522b1a05cc3ef000e002c03780ff07e20fa4ba680e70206028c17482fd011202e408b410381ce03fc037974d07de001c00583f107d24b3c08182e9022e042461283b517c5045e7b78ddd063e2ac2084cbd1076a2b5a081c3f101fe01bcba683ef259e039c076c0c1000d03861f783e925e64acc955830d267a136c48a40d785d2291c52783ad142d029e5238a350752293a052c4210946589a051c0a3075e2d5a051cb53076e3022050cf851f81002e005815d00de4cb2031c1170149010610e83f107d2459cb53905b193a0ba46b5400b82120fbc1f883e90146010437a943d00c6001c7b78e6f1c6a02949df97a9056604841ce82e91aea3b9ca838d03019a4abc070800a80c75444076404180820ba417980a3021201bc1f780ff07e20fa40dd911302ae035c07380630e5e43348b386c7000e3dbcbd680a1063e033431080a702f9039e1f7905480c7010417483ef00c604c406d406381ae01bc889804105d20bcc1f490cd22ce018c34980e681af03fc03781bb02ae5d4c02082e901460fbc1f883e90e9a047c82a80d70686018c38086932c22039e0538a5481af0fbc1f883e9158235ac07381211ac50106037810301460fc41f48f6f07de001c051810907de0fc41f480d700820c7c55940d782120c7c0a580d701460fa418581430302062c0f587b32f523b9c01581bd04224b2c71a815b0f921f2c3f6882103aa0db412781bf1701062e18f814b1e2a028410595111cda26543e5882106da06fc5624181a2ce416c05095f926b1056e18f82d3132a4f1c87e864d075e20a417e8cbd1801050e05183ef07e20fa402040d781460fbc1f883e901ae050c03182ed00830ac402080a0828701bc081d2df020504c61f783f121aa0e145a240d781460fc41f48f6e81470fbc07f83f107d2028c0988143000e056ca8892cb004a044c06b839b1e06398c6b2837f05462a720adc3e907e20fbc05181310286056a09dc721027646220adcf911c450536b538ae882875ea482d943d22ce0f6a098c3ef000e0ba414983ef07e20fa40988343259e1c04479961102863ce434f976082630ba4051810907e204c41918edf0242552c781802b06a64b2c711413b870a1d1a098c2e907de0fc41f4813b0ee204c4540943d2246552ca838edf04b233da09dc3ef05d22b1496c8139ad4e35aa051c10907de0fc41f4834f01460ba4031831f027204ec37a943d2246552ca838a811c0a096465c413b87e20fbc051806f0276488c82c90570e020d0c0a4c001015d04ee05182e900c6042418f813107e20fbc1a18139069e04eca838cb903325d820a1c3cd12e62cca09dc3f107de0424031831f0262028c09c834f02760dfc6fa413b91e60ba4574869f140104e6a8893590082448c90e813195660f3456240a38212028c18f806281470d341a783ef07e20fa405186f5287a2f44bd48ac5268e544470740a387de0fc41f48131079653648b38a9920b6028a098c3ef07e20fa455982b10147010405141098212048e03780ff186104863d982e9287d04261f48ddd1b1e0fc409140199b660062083c3850bd9040e1f7903122a22452050c0a11c6901be0db80ff0206099c2b1806f04562e6a037c06f020e06dc094810300560424133411f9ede3ef43998fc282131084a6a860c820f040c13385630169040e1f7859f00de06dc1f482f702064ebc094810f0736036a081c2f707de167c03780ff07d2036c05a97790206541c6c541039e5602ba076c39b062a4b2a073c31d1dc1036e6b58006819b340c0cc8ddc81730d246a181e7060501be2c8806e811325ec5d28395075e2b1a037c06f011213fa037c3f107de03fc2b197790bd202e459e806e816b1644281408981fe06dc11592ff011102861a88f14811303fc0db822b07de167c1f883e9011213f427d842104ce4cf4186810b016a02849ad9507229502d61f783e904ce4cf407f81b72d960fc43a697611ede3ef471a8f151f860a5c3998a4c814f295c5118a2481431d340038693085e067c7c188bb1fdd02261f78d430842099a040c56d010102160508a94810319543a6406387de001a02cc059075e0eac5c1405996c20edc61e404b9876062c4574047942a02ba01bc6310f4d00d638683cf1f2e581200ccf111b6638cc1a88f6c801b0a841a24007800e012c9918107000f01a47d580191f4a17347d784590b8a003471780071bb204140a0804700b2142428b85471f3a00dc08f8121063200040408f690e9a018c01a8e308103006403491f70b8a003471780071bb204140a08037023e3eac7d285cd1f5e02143c9406380d2001c1ae820b042a472ca86874d1e1a3cf410d82e9027100de0348fab001a38bc02c85171f3a142400c8fa50b9a3ebc22c80071bb2050401b80470f92451c0318f690f0e082c10a82191dca3c3479e8fb10386188c6e6815b0c023ffc156868080c700347178047000e376401b814100d23eac7d284590f92451c02c85171f3a142400c91f707e2004410b8209011101660348fab001a38bc0038dd9020a018c02c87c280c7003471780071bb2050408280691f5600642e28fa508b217347d7811f02420c64000872f0a9a218402cc7cf0ff100660348fab000e00347178019014e48cc28b8f9d00c6020402c80071bb2539c9bd80b48103) (q (ReplayFast.packedGroup 6 0x12c1f6800b03fa01ec04e8295192e328403084cf2b5210fc220872b0d3a4e94120426dad4e03b20ecd5a90aea310c0ec826c813b012c9d7857501390966025951107da052c04b96a700564ebc1f3800b15a608741378283287a09646b682791806598c7004283999e15d40fd8d6d050509beb53821d15a60a1c64b87b32ac6300c9fe8beb0aea371c680421d969a4ff452041fd8296012c9d783ed001606ecbe48d71043a51e40fe421da75e0fb4137821d21862d340308a408057012c1f69323005650ba087c59d1b81012e087804b02960a4432a829782960dea025d6a7021e0a5c00583ed01f652b41f38d8b0095060e16395450591012e0038a4103064f7c0254183948228bc0c18c3a852f002c375810f295a1054b70410f85365a9c1f683e70016043c1378d6b050e29ec3d98b87052e03dc72b429b852e03dc0a5837b07da025cb5383e70016001c14d936101810a6e6b58b87050e325c3d99563058230ba14bc14b06f60fb404b96a707ce002c0338297053609bc1328c9726c2558c16086da853758fc8e4429787da002c143829584de0996b5380c082970994b53814a84cb0fb4132800685072b4c6018e0104f2095459f8bc103362ec213ccf351c220d4c7784265a75e087c96f822500f20fb41f3827927f60994060970128f21daa13cc00b2a0e58cca5293230b4208fc11d828282970ddc10f807907da0f9c00582791b16052ca2e80070507395c5c3427986f60fb49fd80ec84e30fb464b957884df0fb4003414b87da0f9c005822525be087c17589e7000e42fc6b54097829600ae1f3800b005609140ff837b012e096416341ff80f2262a015cccf00160f9c137965f25be03dcb4a802b058e07fc85d87232bf509be00593af14f6001c132cd6b0b2a3caa04bc00b07ce29ecb5380f7012e052c91b824501b5052e0058a7b04e1025e1bd800b14f65a9c12c80da80570f9c005837b05d6015c12c80f700ce00ac667950f086607fa015c37b00160f9c02b80f703761054b538a7b05d609646b586770cea416404b85e70056587401282650252134c0a5402b86f606ec20a806704b20f9c00584330992511c6b8802b0252052ea718e64812f0dec82c827104760ba413783e7121603dc0dd80670ada025c1438c9702960b2204bc097270655147fd84332c9109be13787250e8220cc0484271ad4e448c06d426fa4963292130c1fb21764c6a12cc00b07ce50f40fd81ff048a448cafb950f01ee10cc0334249957a2a6456292fd156108ae906963280c301849fe41dba7fa03ec11f81db222e3fea0edc2df27fa58cc0b2975101f65de4ab7828303b6119403341db83b60382110ce3f1e3e0d447bf421d96ee0664517421b876a001a107d267249a01ec76a420ba2364aea087d08924a6043c1cd414ba0c2510c94c4049815e0016020800b0092052c0248005041605840418469226e15ea105c20b000a002c23e420b86020bf4723906508ee001402495330082002c2bf814b89ca00ca024c0050082002c02485f700650126002800b0be2171c021400585e6002c020820b0422166410d85772a621644021820f00921db469383e121b608741f58c4b000a161417e876f19121f9c7aa88c10a86256c66a8d471b5e12d4a60814b160a2c2454487bb0ee61a34aef89b6843b54c459985ab134a2c1a10dc049041e002c516404985fa54cc024421180e6443a107c5910086002c27c80410fce082e2c88032841300cc057405180820fea00cc0511c16175c00c404f809e3aac7548eac840b5c1c59641fd8a0237ac2f492272c663caa0fcc591074a010a0f3c233077907761e6830b0e321bc20ecc317042507565ce903683871c8c01141bd8e421d120d5c1b70372002c25186ea831718bcaaf8628830337b42fb804282fb0ea400340db878e036a0adcf071e6e0a6c6b441578082570a0a2cf131e8e0a6c6b9414380820ee4204413b89f201ba020c30105fe01040388d4e82631b0c0ec41238256147208fc3cd25c9042602c8a2082071c1cabd40e180d60a52017c02f04f1035e35e8e6681730fd400583f6814f4b9c85640a381f6129a038c5690ad6019a020c30100a6196433c913706f20f941f58041287a0e641ce8701022a115c8ed82f880830dcc1f582fd008101be3f3804280835a9c06d400b87d202e48b383ef000e002c03780ff07e2444c96f80a32d4e29240208a4f287a4b6409d80e113f607fc97a8a4d146a0ecc50b82fd15a6433403840a3817201bc1f783f107d2028c96d813b01c20002051c0a301fe01bcba680b907de0fc41f480a706920d0c4de87011e5615d43c540a787de001c00580a6814702e403783e901fe5d341f7800700164d1c02080a3014f5a9c07340a387de0fa405c9347000e002c1f8834920aa079c0514041817201bc1f483f101fe06ec0ab974d07de001c00596a70082029c9cf810881730fbc82a80d701c20fbc1f4943d0172048c003800b00de0fc408182e920665ea49d78c3502133dbc084831f1bb9040e06b810301c202e41f780070016047c09840e187e203840ae86f4826302e40058a34823f0ecc50b41038172002c52740d78172048c1f78007001601bc1f883e90206035c08f412195ae2b1c1d68a82823f0c6400382b10212045e4bd8ac7079e2a6a084c0ff1ede38d478a814504160d9c40d87c5278e) (ReplayFast.packedGroup 6 0x5d40b9801d006a0e2c02197a7036a02d4b2892f316022adc869843a806b1c14342875b117e400402d8035016a43ac2d140b59596442455040358e0a1a143ad88bf200258dc2d2805b07920d5c88687a3118a20d43a792f3006a16b456582a7156e590428585150b2231d201ac0af106a20443828acd15720d7cb208307076a0c9c2a181190169007606187050d0a1d6c45f90012c6e016c05788c5106a2044463884b08f6007401a92f303e62b3455c835f060e5b0c1da83250c62073c8c88c590c1a413c5778a8b081e010c2718d3e806b00d40f98808806b07cc551401d88f6030c38286850eb622fc80096370b4a016c1e4835702d6231c43686a9071606c4021801d006a18ccaf885cd0cd100d65689109154d007602180af0b4a030c38286850eb623243ee88c5106a2044463888714b24bcc366801d15a22af4b2083b50b9a173c003810314b606841dd8255151d007e05780c30e0a1a143ad88bf200258dc2d2805b118a231c443874f028601d40d381b10c3a138448c8ac715a20ebc01a801f0d9a2a6a0d3c0c303e6204a0a1d63721d616ac409838b0085030e0d380af0186002400096a7056a2cba061c1a716365a9c59780af0b161a14061814316622b5452c910b127e234438487951582213c9b282b282875a9c59780af034e2c6c2c581e715264d94463886d110e1fec1db868515aa0ab455581432cfe065457b8ae7112a0f5c212917904962c8a156cad52d4e2cbc05781a71636162c0f38a9326ca22fc82388c7076e4b243938b230bf21a9c1568ac125e62b9c11996c12cca21fa156d2c90e4e2c8c35383d92d4e2cbc05781a71636162c0f38a9326ca231c436884b076e030c3428319244e2bdca8984c109c60b844ea8497092633f4169863108d6103c2c183c707263e0430641e7818602bcb538b2f0d0a069c58d81e704171b2c1ec82e9138608ec7c093231e5e5bda0f3cad51556065457392c107ae0eec95d8ac122f243641da8b23061e3c2a061c2ad166202bcb538b2f15aa0ac456083b5148a231c44381e715ce0f5c8bc8b2301860eec95d9033223a082c86c8aab061e1b241258b05249a12dc6a540c3855a2cc40578ad50562079c57383d72d4e2cbc5608a45118e21b40d38b1b1526030c39485c12592050a061cad52d4e2cbc3a782b115820c1c0578a45118a1c241568b3103ce2b9c1eb917916464be42fc81a716362c4400785a70a16146c582900908f615ec0ba8597221a030ca898cb683cf5a9c5978685034e2c6c368819515564b2436587291622169c582900908f605acb7b81e685632b541568b31034e2c6cb538b2f015e162c158979b117e411c16083c107722a4c573823310fe05ac15d9615162240242d38b0485835a9c59780af055a2cc400382b1876e0ebcb2e42ad815e5a9c59781a716360404b63901f02d62b541568ac105620ad600383b7075e0ace549828f15cd0ac61d183b9023e2b9a156cad503622c8c80f816b034e5a9c58d8b2f015e162c3428709076a55c4881800715ce376c059839307761b349018a930d362e34a8984af1935069e1568ac1034e5bcc59783b9000e02bc1db828f1525069e57382ad15825bcc59780af075e001c1e0828516621aa41568ac12de62cbc5738a93097e069a156d6a7165e02bc18c85ef148a22fc80082851662413c27742858b6e164414289ed21de140c2f89311275d0a8613a916e853703dca878d9c852f018c5694295a64a135c03a42838b6e0a0a142c553001d0a0e41290ee84e31ab416b41e796522b04549868503cd096634283c2828b09c40a2412382463dc471085111c3108f60b387432fa1083e23d87a282d306c45684155a4464854364847b2ce61fd4107944a82871a245558389160904062d48b10815b0f04003403d807a02b40248d2f02aa0dc40b440ad851e0c340248d2f073e1bac69d8691094646f4890924d02020c340248d2f073e0264bb180c2807b0c3402486eb007a0584697839f09f2050c69d80ad0af63ae4be8904f25e64932056c30d00921bac8ab803d02c202b427c81431a7604042bd830d1a5e0e7c04c870309f613e40b086eb1a763ae4be8956b2d9a0a0c66282590d2e08f2056c067070602b2141c61f2bf900f6024915702860c34697839f0dd634ec1a1834728e6059c033803d059e3ae46ad860303c21034070403d809234bcaa88553061a1bac1a18167028616441d885070bfe00f213cc37106de019a138cef51aa20a646af4155861a0e7c92f8155259d09be20d840c84b3049427d8416848f565c122923684830b1c72b89fa82bf1c944878557080e057c2824015802a1baa10eccc30be6010a0fec1dd15a907662ab87252e9e26d20c4c589015d06162c580ae82c7578c0a5c58d015d00ae0b1802a81db0edc05740e9801202ba066c8c511a64a8204ec34f01d1025e123931d058a0b32044c189030a32aa025ce5700c62a6a015c04b0056541cb1997510112052c20f829081131a8c784402b8056002c1388294805700ac02593af07da0f9c1ae800b0296027414b96a7012e54440ec931501da333c0fd8089019a4e643a081fd0c5a087414240cd8996033412040898112001a120c53b119a359c7c38b411f1d03b61f696a703b2002c03080ec83fb28bc5bb8199000d076614b804b275e0fb4005825903b24ff414a409d8056))))) (q (q (q (ReplayFast.packedGroup 6 0x4ca416443f981862ca212cc3f7161a2c3c57e8acd15be1ac401f84d90c660b5c2c3825915462bbc84284a887ef151c1fb8b0316020614af843f78a8e1c1423383f72ec62bca1fbd26f07eb5d8c57a43f180163e62104c78d0f121c841628209077b002c85043b3875e02ba162c5910b6e2f2a15cd25f27164972103c3d700325c142db80188097002c9ac83ed0095006600c8042809b3dbca038e3480330f5c15c8019040e2a0c393872115aa18dc56880af0b160edcaf88ad3009a001a15cc0190e421ca440542078e020ef2101c3f9285e395a00cc3d70e4e1c8439483b30406443c15c910d2ade0384379857b287a4aac33b82070b8e0fc49c0932b00310ae6456820387660f5c15c83b30e020f5c16287270e421ca488680e924a250f410181852cd10fbea838f2a87670f5c1d985750e421c04074839a876722b41d983b90e52443410383f124460fba1f8c7210e5232a43f343ef87661ca4886820707ae1c9c1e3c3c710b5081e1eb872725be0fb489f820687d3099405742d18a8e030c16843c7a0b6018a162c3c70e420fa4162814887d31c041de87270e420fa492883c287d30f1c3908077801201da1e3d42b0e020ef491187270e420f0e17f830f06020b0442c8316877b0f5c998438d876e02c460142d78c661a14b1d838d03de221c4fb88b90ba656d2162c3d725560ee4697803d07e202e20aec59d11d505662c5936481ff3b1c97f949f1539029e2d5965280f706540574027804e01ec0ae80a7037215c2053c4f9004e03ec27d84a501fe05648248d0b014e4b9c6d5800712d2286c5ad83af05890566013873d0aca13e427d8158840f0804031415981fe03ec37584a51a1602bc1ba88af15e9009e01380ae828b17ac2f48107820e15ea013d74d0016009c2f4920c804f0514b1980bf004a13e40134145aea65de42f4815902ba5d4c1e197790ac6019c2b284fb0792051416b8631044e081c1438d0b12d22dba103c2870a86003c685896916e20b145ba8705040d0b5ebbc814505ae22bc5bb819f000d0b5eba9977909f617a40a283bd021a33841be93fd087a123c7d782d7076e2dba1e1c1452ea602e4015856304f107c6265953b03e2564a0a2d7792ea617a41de815d212204340a243bdaea617a4bbc857c8113022477943b387ae4b6a1d5c02b015d04a670f8128810b1a7c04243a58d7a13a21ccc46902ce019a198c7030662140a1cbc74f26150e56b5391ee81b75a9c06d4389ad4e5cfa090d6a702410166b538058810b5a9c04241e5ad4e07921c1d6a708450dfeb538dbc86eb5a9c3504371ad4e31121b6d6a7143d0d9eb538a4082135a9c0844351ad4e576a1a6d6a711250d26b538396868f5a9c50e4345ad4e3ce21a1d6a723bd0cdeb53894e865b5a9c4a54325ad4e3072191d6a717a50c7eb538b12863b5a9c5834317ad4e2ab2187d6a7165d0c0eb538b3286035a9c59242ffad4e2caa17cd6a717910bb6b538c7085b75a9c1e342d9ad4e2b0a16bd6a718ad0b26b538af8858b5a9c5b942c1ad4e2a5215ec71926fd0aee8848ac685734514b6f8581074211fc240831500610ad60a68adf23462b9207ac90b01ea29ea159cca51fd229920cdc15d280a4cb4b1241458772338209acac507662a5a060d6a702690186b53800b028a0f8c63e80610181054eb539594807b0ee401e4093851e2a5a044c0891b3e066c6644065906a21b4443868d046619843a7870f0c6629aca8b859b2b821cd44ea82d905b61014049844f02a611bc03242b186ea15ac09382b10e9a1cc428242b1865a5432156c6c90b7e05dcb16809f2a75017e26a86b500bd0a560208cae84ab1c8c017423787c6001a0f9c0050d7e52fa0f3c58b0ec1077e0ef8626836b344475d41078be634ec0839136834f05842fb414387162bba073c7170b5a0d2a05ac83510225b0c72d8102803f23543448974803b030c38286850eaa296400e8ad9003e1d6c46388c5119220d43cb80b515f6050c575830b01ce010c2719491164e069c23d81b1162a151c8a989d32c8218c42d28ac50b064bfcb9f816b233256da0d3cafb0086138c436884b16121aac4ef8a39190a18c42079643086a2a5a073caeb0e0a1a143ad88c710da212c82785911612271c538840f0c6210d43068607095219dc07385070b0201a419f943282872bec06187050d0a1d6c463886d109602bc0a1904f1612271c8748a710297103c2bc414381861c14342875b11921e5c4628835118e212c02184e329222c9c0a18b150a8e119c4e996410e72178c58485a5158a0d740d290090d8a0ee415c4143815e06c4a128dc3158a0eec10d40e7a09e164458494a109fd02d606187050d0a007c3ad88c5106a296411b401f803e052c57d405b944e02ba00fc0af0b16404c021401d803e007201ac3b5015d007e2c28a590186007c01a814b252e4c9201ac585015e162c2c68043071602bc35487050d0a413c94b979315da2bbc97985ad2dda2ad200fc5850d52296406187050d0a4a4400f80af0b1a0ed41db9297156a0a3c543401f94b21aa486e88d3106a204446a886d0d0a030c38292910b0a007c3188669040e174c2a18043209e490414a401f8186007c34f80ae803f1c143aa92ff057a039c1af9641060e150c333401d803e030c38286850eb622fc800805b079258dc2d288c5106a231c43686a906ae) (ReplayFast.packedGroup 6 0xc0c18f814b00d5050618181410297159426b90eb177a2354180886d0e464a7c538414189ae1a1c18186d107f2505c07388d510da29c4060863125fe4bcc0f24137a02601aa03ac06b202601d457d80af0da2127c01b858d0d0a1aac08288c7109621b481e951d02961b5a082ca452f364d9456283af152e0a3c575407580ea01ac01b80af0b2243ac4688795148a041455a813721da2bcc00e85650e460cc45e14137a1d623443ca8a45020a2ad42d686850d561b4431892ff150e0edca3683f90aca1d14564872327de2b6c57992f31a261482082d0eb11a21e5446a886d10a6212c2d6868509ae2ef449c86ff14e216344d884270856085ca8e87050826223c31e407580ea01aa079c4d708da231c45f884b10a621b4800951d092e04dc49c86ff2222456414e89e90f8210c203ac59115de00dc26b80af0b1a3f9a035c0370086170c26c806b162a1e8c7f5406b806e010c2d38c18806f0c7402a804301e601ac0828afd00322c242e18931244e161c5764019820a2bf403580f300ea015418e874f0032003c0a083d720b246948b38aa1156e2d5408d874515962c041728036828302bc03a805500320f5c95c810515fa010c03586d105a22c1418e858b000257c48bc8b00820b01ac368807500aa010c18e810504ba16f4582922715da05b42c3949128122c02082c31d00d62c24354801d063a01ac34280f300ea015402187250aae008c3a2843b15d9036618697092c2a0072035c06b01b21c94581855705ce478492d84ed02be14fa06cc06b160a2c0c079807500aa010c18e8141156e100458480af0b1600040828ff3076a489c4628aed102220d43458acb054e0d7c51f81032c821d8c55081cf0b9e17341ea8bb306ae0a6c04f80d92d2a39ea0a0c075061a58545658b0901e601d41be805500860c74b5680af2212162c4688795028101ae5818afd01e601d41be805500860c742008b090b861e8c38b9227015e2bb42c5800513621a2c98c88bf079240041ab9159120a2c0435286b715425ab45d993d904a24e0c035944d06663bb454440f380ea0154021831d0dde1c243828ab7160a0a3c1868a892e1203cc58195a7173a193cb138b0915da4a2c3d18587132e2c0435780ed20cd03ce03a831d0e0a2c143848ab7061a5c2457e828f1512015402180af0b160edc8d191a5161101d656e805500860c745658075161203be05780ad8b160ebc0ee407595962b7402a8043063a063c55083cb00ea2adc0c289cc80eb063c5508acb063a01d40568705160a569c1b9930705862c0a056cadd00aa010c18e8185035d01d656e83b3063901560778b0300aa0a145844055815e015403a80ef015901d657e871701de5a143b8831d16061a1455b8709076a50642d280f30039015607787710aa616ccbbf81b907e602b402a85850b3a01d457640ad815a2c0a02ac5b30aa60152077c0ef0aa62bf40ae8aed09ca0e0458287110ac6159c2a1831d067a34ec31891ff2b6a16942db85e9116622c45848795200240143bd83a32b010576077859d09ca34ec91c40ef837e2bb434a8435037e2bb42ce8381160a2c2438680ef02ba09dc550415d8d6e1ddc2d285ec81df2c240df8aed07022c1446988350e1a0c74382815c80eb2c2418e8b050e0a2b2c03a895901de0f5455041bf863a0e045828705037e2c24565807501de02bc1ea858d12b22a820dfc2c51596063c03983d715422b742db92a5160243bc8ff816b06ca56720c7c3d90d9608220a0c31d26260a3c54440ad815e050405696ac82830c743b88141003902b6354831d15964fbc1d780ad1511050618e815716061a140a08add27c602ba0a0c31d02ae2c0c34282930ee20dcc18683b9011e545456587b30216442446887950282010cb8480af0b861e8c2c5840504422fd4544414195960dccaa3922d293e2c02077c41116120df418e8acb160a1c1407796ad2566442454488d10f2a090c05740ef960a1044584831d15962adc153835f031e2a8488486b707a2234c46880ef102a20d43ca8a8916d60934b61933103d62c04318870123560504581418f882228cc581801d0639050652280ae820b2c14382858b0e1a033441a88111d8a2c0c56581bf020a5ab455b83b502065b0c0e7863129ed0416382870d0b16256488483d115da234498c87950d1a4bc4544901d156d027604e8fe7015e489c1ba409d89f202bc22884f91bca02bc397818f00165d4c00880fb056e34649718fb9033238ec009810502820fb47bc82150139063e0c780ae856f02bc27c8de508a2063c0d2975301f63464227819900d1063e27c8de51d863dac0c782b700251146167898725a23d52227c3e31d850ade2ab948709f2113c1f083df071e333c2bb85971dfe52cc9c8957d1cb201e485d82b6889f06942ab84f9262a1144227933a88a313e4021870326424e948ae87f502ee345c04f899b2301113e05781a527963d52226c6c30411112e8ac88d10f2a3fcc0574443869e2b64220c5a9159910ee318842e883300c40928418886b0e94162442faf564882211c2070a89107e10393f4882b0ebc003441187ae0b12203c3e1002110161db81e6879f08d41e786b70ef11006103941a87ff01cc1624259869a0c7c180831d2e3240dc1644209858a010c8b387890e021c2c3948721003208241fc8259069a0c7c180831d2e32)) (q (ReplayFast.packedGroup 6 0x5c18183d1062e00b404e812301a604dc25585652ea60fea09bc37700e1048e00b80b481a70bc406980ce813b155c0164051805a155c02e8043013a0c5c01680510e860d740a686370616005c18183cd0e320c7c2d4934d11a620545b581eb02a6546c2e18fc0813b01441b9814d0c6e048c16081390139048e01680510e86053400b83030c6e0f34b4582e901f3177417f409d802e0c0cb4b812280a3053400b83030c6e0f3401680b90746155c18f8051062e017402185a900fa0b04aae8081ad2e20b417f88d9224a0a24180407d85d20fecba9816522264b7c148960714f901762b2802c80a30c2c00b82bd060500b602891e1005a005c1818637079a053402e83d1062e014439283c900fa0c0404081eb1b5902061228725010249441d083ed030215d429e4081848a0de4986872506261d1429f846303820bac0c1825106d203e4abf4051805a01f400b8303063e020402185a900a20dcca038637079a0f440a68317013a49448918da31c8615d409f409d805a005c181863707a20c5c04e8123933a0bfa04ec0510c6e005c181807d0102010c18f802d079a05341dd82c107d60f4418b83790b520f2403586cd019e0944069948504f6511c8308de91dda0b24b6f84210aea342a028c02d079202e409b82d92a1a1d3418f80170606020402185a900fa18dc1e683d1029a0c5c122975907420b04886805100164ebca8385030a0a15d484e86030246329c1a78e0280a31d34318831f002e0c0c04080430b5200b41e4807d06021c5402883fb05fe0b4c89d86891a0d020601683c9002e027404080512efe0bfc0aac5b5016904de016801706060ee431b83cd0299020631b81b70372002c3a6950d005a0f2400b8303079a0f440a68317048a0e8491b80812bd102761b983ab14a100b604e874d06e602bc0158a5100fa027431b874d06e60b64183801706060d7418080af005604dc18f802d224a234c40a8b6b02a6010c04a83d507be3a240a6402d8b4a16a40164137921e027632a8637013a478418f8017060601f4180874d026e449431888d5110e233c01b86af2e66054c366886d209e010ca8c82ff176e052ebb182c8826f0c7c00b83030b5207341ca409d802e0c0c03e83010d5e1c541ae837306f2014c16c8307013a18c439f9161062e04dc0a588d5110e1854212927882970de400b830300fa0c0435787150efe16949d991dc826f07043188017060601f418086af0e2a0c7c09b898521be0e5417f86bf059504de00b83030d5e23544688887202e233cb99803703d6034c13f8136813b0dcc16c830700a60de41ae8017060601f418087150e8a1c9404e82ff21be234c4688815202e2dac0f58153016a09fc0e080d3026f033c1608131975e053204ec379067901f639186410e89017631b801706060f241e882b9048a0c5a00bc017110e201c04e82ff026e0c5c356863700ba01f418081530e3a58ec30b824b061e18c4212872128024c548638747029a0f2401b92e1046a0aac25b8f2280fb4a9402ec05d00fa16fc226407d8c6e005c443809d05fe04dc18b86ad00f9017631b8017110e027417f8137062e1ab402e807d8602054c38e963b0c2e0c3c318807d0379017604e813700e600440f283d70f0a1e0c2d28017026e027417f85bf0b7a01f401b895505921a8c23a81a30d02556c945914b0b2e144c2804017826e0c5c4148017008610440a68637113205ac2db90ee802f017404e82ff002e136401b84e3059220a40a68471026e0c5c31b889902d616fc2c1405d813a0bfc00b84d9083e00da00bc0170b4a20a409b8317013a0bfc057805d029a04c418f85a7006e052c390872720120c3c31b830102d6593a0a5c96b006d04c609b83170c6e20ac44c83a702d6278c16c405d802e169445c820725720b6491382c9013a0bfc09b83170d5a0f5ca00878f22f20c3c12c834d006e0c04383940d10ea29c200bc5c5026e0c5c04e82ff00ba053410392b905b202bc1eb878f006e008c16483750ffa0b041dd9033089a5934926830102a617e47878d4d18ee005a02ec137062e08d43a9887b013a0bfc02e85db0a8604c418789d3063e16f4b229227084a0b2490a8037190619ca098c543026104460888bfa82631c841be8703060a1d14318813108c64c144b58b5904ba10fa02ec09d05fe16140a587212da21c0c02e825d09fe0c143a2928b0c6204c604e82ff00ba1c8409b83170e9218dc098835d07964584180414b8b0a0624164961f206d04de3658137040e43ea09bc18f2f1a1b2c04e82ff001e0f642df847b201245e415681b3021a141204ec401013a489c2de831f0b7e00dc35e914b02d6165c841814d031e18dc0e48209062e22643c18829110e1214180950903150276057809d02961af4afa831f026e010cad3830f0066151c95287f5060205042238fd3006d052e35e83bc828316fc0aa409d8d7a57d409b809d2b4e0fc204ec137013a44d4ad38032813b1af4afa81370e421c9c01981550592010c01b84d5013904de2db8591020d039e21681b4816b00dc368806b0b8a01d419b832d06060c7c1ca8717026e0b2434384d702820b640a583f90e0e505c07388d511a6212c42988351272109c0578591016a150c39c88df1fd617a476140b589ae1a1c27f840f2a3a12540cf80b105821a7405a8636829700dc03a81370592) (q (ReplayFast.packedGroup 6 0xa6012898702ca06ec07d8027001615f42c19009130634ec03580791915009600581650bd617a40dc80290aa6158c01380af04ce051404080890afa55bc67092d10af6009462186770cfe1074113828b05b502269688f2a8103154c0578027037217a42f5808125a20b72040c0290aa6009c057856304ce02042f58051046e0b12040c3671fbe0162028d04d00f100a61c580af0bd617a4013802905ba17a42f5800b004e00a4044956f06fa020402880e081031bac621843c80a306e40b284692bd2099c113936c805302041f1800b00a206e42f4950527264c8c95896df005200940f894bb1b260152040c5eb0016014401380af07de37aa022c0450bd617a40dc83ed075602bc13c855b004e37ac1158f2a80f35bfc596404580f2261c02280ae80f302541b9807907da0594996808107ce0d7404e80bb016e459c90a92e126ae395a05bd019016d02eea1292f725c2080a05bc165265a1bac2a185dd16522cb417f86b70e0a3e7a04ec6eb013a02dc2ee8aa8816f3cc497b90ab061a3ae46ad942f2a5e028e6c98036813b1ca43c48675065e182204ac02b00f2059499683e72ea603dcb4a874104823784b844079812a0fb40b2932d07ce027403c80f701ea0b1c06d943d04c1027604a83ed02ca4cb41f3809d044a087c1758247000e279c09c409d8986364204ac1652e9605940dd83e707da242c0b2932d058e487404086eb06e6001c979836f0a86069407d8095024204241c4836d24ae41842ee8b77097e1b344b48a19033e34a44c44081845a11a40b282910e8608f41c283e7010232041f6837b012b50948b3872b065e25a414395b6810308b41cc81650e8611a411e838507ce03548d68d3b01460a4469780f71fa200441f680072c4a0dec955838906da04841ed8fb91a06095c1a384d5125101a600b830280b7002c9fe826c808b0dcc0154039870200e401dd04f006d00e61c58039008a00ec382859100b602bc4d888bf2002505c2d2810680bb1c140b1405b8b221a2c382805d162a0b14b11814f0792081c566816b15be0c2c02d405d8e221a2c02e85430ac6159c19e8631015e16344db405d8b2206ac2fb404d875a31ba022c039209e0e2c814831f002e0c0c01b90eb11aa221c42988d10d6a11b41ca8751060217e48768bbd085a432c31884bd0cf244dc34886810b2257f43608fdb062e122c14f403980720b2491d81d4807300ec809803915f61af416296230b6e081c3938ac915b62bcc2c890ef17aa05ac1ff83d90dca0d9454f4039a09e404c01b8039117e400487581428073404c382803913b22a1c00383bb254d00e60768a8705fa02bc1d783b515b600e455a403b8076404c57b403b80760114598804d061e2b9c057858d03f9013601d8045000e2cc418783b9158202bcb3e8005117e400469d86910b2246f48aa84ee808b0c3c0228ae7015e00141da83b7158200e4549404587660c3a01dc30f2c46081c57383b315aa588c1038ae706161c9c59185b7061e1a2c2c8857d23fe2f548d9816b08d6514c55540398d2e00f4199959f0dd21f6c0879632805b00e401683170c6e005c18186eb0c624bf4373830080730124016c317002e0c0c31b83d1003e03041608231061e1c3417f81e50786437c34480111f8e2354469800b168618ec31c87fb100e21b441a88a105521b740f5802d05b20ee4186800704d245bc01c835d07ca3abca128d03063e01340c9812d008900e60038637065a0cdc01d8edd0682259c0e792ed0326097a016c35f2c82150c528804319b60f9404a401f802e0c0c016801f0792017402180390632020404e82c102ae0bfc354868900d204e41ea8637062e079438c9427046200447e388d507ca002c318880710da2d1c12981eb02a6546c01b409d805a155c04e80410d2e46ec180805d0086007c00b831f016e0b24b1a968b070502de00b8303079216a489288d510a622dc01b847b21325ae204ec05d0086007c1e4802d0a86005c18182ff013a0c7c2d480b70592138c0c4958e816f00b4040805d00d200e42b58569032e02bc1d3814d047e0a3405d80532ea60ff2040c03900ba010c00f83c9005a150c00b83030746155c18f87170b5202041dd80af029a54b418b86372d160bfc08f816b22960b241ba95e681030c7c18c8081016e0f5416d40b7802e0f7c057828903e60e0a040c2c100860f2400b830305fe514420388d103ca405c1ea81308073007c16c808102ae00e41e081e5080d00e605782d90102055c1b9802d00d200e420480f9010a023c37a8223054202da07cc2f705f601c201cc05d05b202040ab802d00165d4c00880fb00720792040c01f0c6e0a4c1a2837300ba010c1e4802d002e0c0c05785570ad615a418f85a901020f040f184bb05920dd40d293672d160bfa040c01706060b041bf80812cb101461dd85e903b5007e016856500a200b407c874301720eec1608631013a0c7c00f83fb2ea6193c00b82ff00d6004406981e4803f010c00b830305a6010417f86a9003e514207cc017060604dc18b86b7024600b4028809d25c60c7c31b871900ba010c2d4877f11aa21b407c82d30082002c17f82e10592008c0e1914b0e820f1a07cc1230dd603e209bc02d0aca0144091809d063e005c181802d008616a47e085c301a65d4c09b84ab07f5048e09180410dd5048e17f80510c6e) (ReplayFast.packedGroup 6 0x1db40e384e70aea489a02fc07307c20f94005805f00c6019c2ba88ed012254cc4de88f72865019e09d88ed01fa3e9c2bd40638216017c086800507c2001c039800b22e24ddc2ba84f903f25b24042819305d237fc7658515040a2c5418f8adf05de2a8a02fc00b07c2017c003937709f215d4037405f87ca54cc4de8099021a05dc47b812923c2000202dc3e107ca002c0578c4b1e8213e466d8a510085014e11182a080434734afc802100a6003c5874053a39a014cafc8021161d014e390961122ce343c01095f90f121b241628043006e2c345518acd09b2018a010c0210e421e243648053085a00da029c05b0e4258448b38d0f00a61e24364867500be3ecc78b8299054600441578d7a80c707bc78d405babf2008402987212c22459c162800d00c21d0c1bb83730402016c72b945d0f121b24006916721661e24364907f006e039c0d6405b858a57e400680610e420dcc3a181670f121b2400980070ad2065c13281ac804357e41628021001a016c11e80618172004c1fd405babf2008439087890d92459c8e6800f18c60bb42a1805b262a16949518bff0e124a1c8c88c5280431c843a286310e92017c02d80532bf21e243529611239a459c98280612b42018c14c8011001637b4010858506a6306c192849d17bd0186ad08d0f0675017eafc87210f121b248b3811a80b70b140214053abf21c843c486c9262a1694b089167058a014c007805b179a2f14216805f119e222442a8939177206f49de80610b2e3f6a030d5f900a6003c39082c500b658443c4867b22ce2f343648bc500be233c98a85a5085a222442a89391772161491c405babf2014c00787210f121a9498a85a52c22459c02d8a9d00c201b403b929f00cd01de26c832317260ea494f8f6680db57e459a805280cf136425c8663119d0186390961100b62a74afc80530f121b243529167178e018459a8b8e80c7490c7d94061801e017c38d85f905f21a1439095030f4a231c443861516aa143202fc6310379016e00b80530e421e243649611058a016c02f802314dd017e02986850e424c5495c95f9001e1e24364867d2c22459c7f38575073a0e841d196710ec2046c17288c515322a9c1cb8a9a80b7162c21140538e4258448e68aa8809710cc391805323ce019a020c3db022d00c621b97a2805f2bac5628a970e120132013c3fb2a1a478400640138092009c00985a50746010c01783f9003e010402286850096016c44e87950061016e0138537003e1a1402183eb07c20b4c36c82e10c622bec3a685572baa4b8c830806315b1012e01783f9003e0e8c00985a5004e010c02080450d0a0fac169804b118e22fc43690010f6e0c6c8ac8631161a155c3a6404b803e1a1402183a3006101165908b2d22b223443ca97632e6e2bd2020c02f07f20fac98b403183ce01b2017c0130e5e03a2013c013004e1cbc03b40278026009c82c80e8804f0f848b382d30746009c020840115562b5459182a515cd009e1fc83e122ce004c1f591892d1e263c82d829680270f841d180130422459ca549315281e1dc4169804307f201a41fb8b0f14d62c32009c0490026009c021800b25c61f9a013c04300260fac1f0800b05a60e8c01380312b4a00bc8044031814218dc5698ad9159a00a4342871719460d2a017c3a32b4a08142e885cb0052018c279802f00d216a418f402f85a60e8c52d86a5289500a631b8ad923462b32013ceaf1bfe3a6c2218eca804b13e410e4013804a002c0098043004e043401485c7057e50cc1dc8cce8053004c005813a804f15f427c80291179004e01380130085009e0058583090202f451680ae802700bc0058029032e002c01780290106004c01383b9247e1f9a017c3eb0016009409740298aaa1f9a013d3cb0026002c16d837d004e010c057802928661f9a014c2f30016349c21e80b30fcd009e16d837d27960fac00580af000a2d0c8488d27189610f4263801d0d5200b2012c00b004a160c24080bd067202ba012c04300164ec43f3401387d64782006c0af004a01144c3802925c600342e192012b4e003c390905927ca2b4c6f0801307ae008c0b68e0a802700944c38029001a170c3909059008a48049f28de12b4e003c9718165037603dc005802700262aa4572815b075e005a013d5a715a60f8c7058013aec605b2006c025005216fc01781650376003401383e307ba09fc0428012804f059401281bb01ee0034022800b058e012a006c025005216fc23d802f130e05940dd80f725be444c013800b008a00c405c800d03f608040e593a8801b01f402b95390d9a0b6c5ae8097210210e4006403181ee0f74a9c9081214607a2017c02525be261c0b281bb01a603dc07d802f0402011401386f50062012e02580b880630f8c02d402f8e4600bc24c847b0e060c4c0548030805300944c3816503764b7c014805f01ee132c005847901a64b8c02280270dea5004012899b244e0954a3d804301020224030809515b22bec59384e303de5ef477e40958b522bbc404831f157246145864089955e2a8c1ac8316810308140308aa880bf00944c38029280205940dd80f72226009c00580450a8602d401b922706ea020427b805f05121bac69d844527ca103403c405f80862cb457a805f05fd0206bdf820c80f30c8413940298052059401281bb01ee56a44cd94bb0145)))) (q (q (ReplayFast.packedGroup 6 0x93c343832d003e001c187963b12c60d7c38389cf2c820c040a38b6b0c7218ecba1869d03da1fa49a881d7006e0ca423684d70332067424b404b805602bc03480390d5200b400392f304c900ae057817309060eec1dc8393071e0b04abe80b1003e0b64057863700d20c3c1af8d0307a20c5c67b94970056012c23e8d910aea07e201cc01f061e012403486370e32017c04e80a306020d0c18b802d07a2581414788d305b22054126400580720012094c6d105a1048eb458004823f1b441fb411da842001208dc3a50009045e51d8004807b00f4002411383360012088c6d10569043e14a8004821b07cc0024015802a0012085d5a70009002e00580048213055c00240d781ae0012083cb950009000e001800481fb267400240498092001207dd6c5000903e653b8004806700cc00240f59a5e0012076d1d5000903a6887800481cf546400240e18946001206ad57500090316ace8004818344cc00240bf9766001205ed2d3000902ee8988004817336dc00240b785ea001205ad455000902ce53480048153317400240a5ac120012051d1b3000902868908004813f5804002409d8dce001204cd5610009025ea9a8004812b50c40024091a04a0012043d1bb0009020e9058004810344d4002407f8c8a001203ec6c1000901de35f800480e71af4002406f8d760012031c6970009018634a800480bf1a44002405d8dca001202ac6eb0009014e3828709158100ee01d805300aa0c5ca1689fb0362010c29088c710da16949138aa7153e27543188633121e030a02ac38b0075014e0228aae807701145578aa30b5216b401d8042808b014c0228411040e0f5c0a4878a80a31c040ef404b845207fa012c68704e1008e1b88068801701fc0524005800a0bfc0059227004a2ca4382804b015e0004011820700c5012e57280af0016489c01282ff000a002420a400b8096009417f800516521c140058ad300ba017c057807300a21d6c4628835161e2b9402a950106160ebc0ca96730b7e2afc554816b259231bc380872702e22a4202fc05d000a48c202ec04b05fe0014594870500162b4c028805d015e162c3ad88c5117e20d48008b0f165a540442692f3157d0176028841f00ab0014594800b00de2bd2028c0250085012e17f868b07e9011610392b8804b0094208904f05fe0014594800b00aa2c3c596805d07e90096002923105fe002c02285b723fe11ac2c8814f02d62b4cbc0872717220ffc911804b004a0e8c5728af516422aa4185868b28a5009617f8ca1004a2a445728b2115520d740bc404b8b22003414140458b22053c5c885b72c6616c2002c00506fa10f40058ad305fe2c3c0298b2d015e011497992b915521c8c1e88b210ca6344c46880370f2a413c021858b26ca017a022c053165a2afc02285910aca413c02a811d0a062c846898aa907aa43cc84893af034d011617f80af076a1c240298b2d06fa10f402180450b163fcc0e188bf15ea4004af1884d006e00660fb80d3009500160288ad320b22eec010800507921c840058b0f15ca2aa400c8703046a0184a86800d07fa0e8c0728829110e1214224406185fe0dcc1ef817d157d01460058ad305fe2fac0308b0f165a2b942c8904f0aca140c38f830b00a25a1402a81190efe23544698887102201f41ae837300ee2afa03ed5c9245a1c8c31888cf164101de38483a9064d01865728b2d00862b4c07782fe809f03fcaac8ae280172b4c0279763001616ec03b838b05fe0184594870500fa018c000407d85fe298453c8a09138a299a030c7252572002c2dd85a500ee0bfc5068b2d15ea2afcb4287190d161c24b76404f95a65d8c17f804f015e0ebc572404f85fe01dc00585a517d6018443e88d1202e013c332868b21922b6a030c0771659013e02785570e4a1d14318807717d6002c2d282ff10fa23443ca8641164241cc299881703b1013e03b9230801701dc027923100ee013c5f5800b03622c8480f87250e06155c61589650e8a0c140959235084a18c40bf84cd26e22f5a027c00b0362489c03b804f00b31c940368702809f0df421e8b2105fe2ca43828b2d015e2bd436991588017489c03b838b0016155c027923080170e2c9138077001630ac02787f51d6e444c5fb400ba44e0e2c03b800b009f0df421e816d1fd5002e08580590716013c75b95110016160a02cc7251f8a1d12005c4810cf619fc913800b2596534414d8113059a5c241f18a4b000e328402c404f97d6042c913838b07ba01842c180430902013c96594d102265c2436d8a4a80c3497ca88806080ef3f8c03b901f0d9211ec2de87f52c2a084c04f84ce80ef16f48dc407385fe162c626406f85fe2c3c233803680db0c5439285bb218a445c62f847280cf00841eb8bbb0e4204442de89ef254a15043fa8d04804b00941fe4063965a0bfc979884d11a21e54121805f851e2a4202dc3bb010d014e1eb8020804b02e4002c0af000a0f8400580251ec601cc02982e907ba0f8400580251ec60f14002805304d609f4acf839f0e0241fc30784fd0301014e07e901b018900161f0800b004a3d8c002800704ea014c8918084804b017c002805b07c201cc1f2800b004a16442d988ed038e03f404c9533137a02fcb5785b505d223dcab686cf038602d48f1402580160f8402f977f004a1db40e3859309cd017e1f0800b00be) (q (ReplayFast.packedGroup 6 0xdc2d586b50eee01bc0248771002e2a0c52c81c500fe02a4564401f8056005c0219571005a00ec0208035008e00e4384875f117e411c800847b03622b34482866b003e05ac2c180af021e000201cc0170ee2468c01c8adf2ae200a201cc0170e121d7c4648797118e21b40d8872b006e16acb5094a70072150c94f4047802e00ac3848041008600d43af88c90f2e231440888c710da00ec3b8824f008e55c4aab83bf00961a148d180290362016c01b835b0b565a84a5384d904a602bc488845d0bc206a40a884dc80b7005c34281b1006e16ac0798ac88097010c00b804100561c2401a875f117e400401d802d00c6047402581b1006e16ac7cd84bf2d79012e00b802b008e55c45668063007604740218017008200ac02383090e1200d43af88bf208e40048758905006e19ac1c3816b02924022023c24f002e00ac3848041008600d43af88bf200200ec308802d00962b6c023805b00c6047457380a7006e11ec0d8809915be2a7435b890480b7005c34588c710da468c5db8adf0c625a0c2d580f2809700b400b802b0e12010401a875f117e400401d835b05762a7201ac017006a00aa023c017244204cc45f8037200211ec0d88adf28a2241404c86b7153900ee016803b01b5010601280428077005c02181850076005c01580430896010c2d285ab006e40240b580430b5600dc23d85a90b4a00ec016801700561dc40578ff3118e22fc43690012202011c56f90230082165c0258ada80830264020404b802e138c5db94910c62030cb8485571856045459b4047802e00ac02180af1fe622fc8239001118a231c0168a150b5600dc23d85a50e2a17e4384874f2ae20c24b108387115208bc33286710172489c021824f159221b442586af09c60b845db84970922085c31a80eb080620fc209403b805a005c0158ae32ae22b4201cc0171d8a030a018c21b015d00b600b802b015e0ed401683bb000d00b600b802b008602bc7f988c90fba22fc80088c710da1fec1da80250ee200e401685a50b5216ac01b80310076012c88083c906ae05ac0238aa31516016c484967f23b2073c57786312ba9016e54582310b4a005c1da810715de02c40d0805f00b3174482540478006005c02c801c807706c45664031808600ac0578039005a00c400b85ab006e0ed40128771003a016401440318b5600dc23d8030805b00e400b802b008602bc7f988c90f2e22fc80088c710da214c42583b522b200b4122803b017e02f40638047006e017c901404b82d22b32023d1590d6a505c02391e915ed00ee149802506fa005c384868523465ec43be8acd0df20f4c41887f1103a2b440d8891d006e5a84a5384d904a611741b585e1042e032c3b1402d802e00ac02180af1fe622fc80091590072231c43688070ff60ed401287090e9e00ec34286a923465ec476286f7009600dc016805b02de576448482d523b208c4275808b03a607445ec888d23161ea48d081f480b72a3c0d88a8a8097005c3428ff3118e21b47a782528077005c0158043015e3fcc45f900122b200e4463884b007600dcb5e94171bb6011e0248a8315a2021c8a78061159100ee01d80170056010c0578ff3117e40048ac8039005a1adc99987770e1a376c568929d159900ee00b802b008602bc7f988bf200200e448286b7153500e600b802b008602bc7f988bf2002231441a83b50e121c64884803900765ec43bb86a50d6a00dc23d805f01ce000c0508ddb2a022a8a01dc043002e00ac0578ff3117e400488485a90b5600dc0238aa30076000a023c0430b5600dc23d85a5002e00ac0578ff30072011c30880d307920d5c0ba86cd20064a2412287750b521c64463886d110e1dc402f869b003a012c928970900262bbc0d99237176e50fcbc5404b88f60d5c0ba8173002e0c4c1c8807900da4bbc20d8aef15160e34ac58416808f16ac01b83c90b4a0d5c0ba847b251205cc2d480170ee2017c00e804700b22c32023c723253219040c340398086005c01580af1fe622fc80091090e32009438496bd0ef64adc88080370b5211ec016803180be4a22016caa703622a8a015c043002e0614021801700622a64015802d1562442446b879711aa21b442586b707460fa411f869d015e5d8c55a868b0fde00dc05d84e305c22edc169863102562d42016c02d005500c60158017008e00ac057805b04c900b602380168057010c0158ac1002e2ac401680ef156500b65588719005a03f4354801700b62a04057858b2346419c55c85a50b565c2403c8031006d00b600b8a99005a2ad4b9b88bf20024424558402d8ee24aa48c88631049100ae0218017015e162c9a488bf20021cbc3b88ab122122a6400e805f014500960c28016804728e426a840f2e6a178a00fc30906920e1a00bc017003e008a00bc14b00d2005c01c86a9005600b42d2802507160552016c35705be0f541dd802c804b120c05783750072010c271802b0d0e01a431b871922160d2c46a82d3109600941dd82c106a202c481e824507aa125c249803709820e841ab96df08d6103c3cd80cf062a131420b4025808601a401c863709c602bc38c8687069600ac891831706a208fcacf802505b100ae057802b0096016c096828f05b104b618b823f004a00e2095c0ab27f9009631b830700d20f4438c960511aa21b401288d3106a205440888871096) (ReplayFast.packedGroup 6 0x1a2c974846d08ce231c56f8b0d2b562a8a008c037031e01cc10483c900521c4c0248011008a005c0158adf125e24cc5868aef15460c2c3588061015207bc06e8631277a58f430b8d5322c23c5c44180c906c20d8c214928f231d00ae00b870500e601240158af3153e1214443805f1172585c02e402b80c2046a014c10b008a005c5738b1116462aac2428883202e0ecc415401f808a0502006c00b00e6042c0248043002e2b4456a8705003e00a4566800d22a600dc45980830f2a4ba45644029801601ccafa401f8c62017c02e400d802e042c56a870500e601242338ac91f4602a2005c043002e002c061800d005200ac00f801b023e2b3200fc0290016030c0158c13001a005c021802d0252007c0c28cf8803f011400b80c30e0a231441a95b50c66007c5718ec7031e0c2c54784df009900b60618c13008a005c382868515be24bc4998b0d06161a9c16b8633015e2a8c217858b075e213c0c78aef007e231c46288bf108e0194545402b80520034022800b0186010c00b868522ce0f640158037015e162c67c88c90f2e5a3456f8acd032a2a8a015ca6d001900a6006800b00865b4c02280c3002e00a401b818f005a00ac00f402d808a005c568802bab76161401f4029808a005c06187050d0a5e3400d8db50e26007c16b8633085e5e0c54f401f802e1a14553807b15c5003600b801d0017002c59a8003003e2bac56c83730086005c342831900ea02bc0ca8089005200345938ec70086005c057858b000604144648797117e411c463886d0ff60ebc56c830b12a6255c3428a970466064443f83c902d6452c8048afb0982169427189d52d7e1784131902b235d0036014800300162cd402180af003e2bac00b858b15b20c2c1b98723027a1c0c006801307822a5c0c883c9004d00360018b35008602bc5758b15002e162c08288bf0e461c0c1888685032a02240fb9047118a2054463886d00ea1b341d7830b0e3e0dcc39783190c821d2cac680510956003403881eb01a20acc52e80df0792165c0c880e506aa2bec3358bb505c100a600b800b166a000c057801f15d60ebc014872329d2001a014c00300162cd402180af003e2bac00b858b020a22fc82388c710da0ebc56c8b2700520f0419f8a97046621fc0b5914b220e2bec27e978b13a900a6001800b166a02bc00f8aeb082a005a00fc00300162cd456c8b150e3e0dcc0218017061a4bcc1dc808f155e1ab4012911500ea1c0c057847b0e46041459388c703de221c30c842503c209bc20c400b8086005c342800300ce243c05786310b160414463886d13be00dc81181b10b2e2c9c4ea8afa8007000c00b83b3002e002c342800300861dc400f801d121e02bc31880ad109e231c4368bb713be2b249568036803f010c00b80030016007c00b80af015a2b3200fc1852345002e01480490006007c3b88043002e002ca118a5915aa1c14015805f06fa005c0908a830d1a08cc4ec97a5118e22fc464803720021f740529023203e09ec568858502d62b248ac80af016244f4825400b8092007c005802b8782045a005c109002e000c00f9763015e0ebc021858b00be0df43b88bf9118a22fc464883520021e5c005802b024a00b427e910719c2144c07c402d803e049c00b8003075e010c2c5805f0c0e183c070833f005a00cc5f7402baec6010c00b8003015e0ebc2c58bf9118a20d445f9001001623243cb80290a0a108401581a5159a16a440585de805b0694024804301ee027401685a501aa1e8a016d1590bbe2c8c2a38b0c8057007c2828043002e000c05783af0b162fe445f83cf200212840148049006600ac01687770d6a00dc23d80c101f500b602480430b521e8c55180ed2f9d00ae057804906324b4413c89230882038c5c482e319d9002e25080af00be010c00b8543130e0b3c019800b25a215c40b0802b09ee181c05a86312b6a04048ac8b22805715ec1078c4e8053000c02180ef002d000e021801f005600b4014804925721c2c057802525e61dc400b828f2ec6027401a8a7f154e0edc35790670b524e1c0018aa2806b005c084910911a21e540ac8a9325d22a1a016c029002e1dc40848ad52ec600b40018ac9138a00da014c0af004a1dc400b80d9006a00a41db828f150500d6057877125e6005c06c808925720074391808f2a2a0dcc1dc830d222a442446a88d1110e1e540ac828f03c22a3c20c840b04961094b6c402b803e010c00b8771158e00ac00e80af006a243c31880af002e1dc400e8ac72ec6013c56d80852e6e43945db4035802e162c088804f010900ae0848043003e2b1c573802b008202bc01a8adb08ea489c2cb803325be0254ba98238806b005c38289b112b2271446388bf11922a7401b90010fba11ec0d8901f01322b8c0b58a85010a456402f80b12406068411780588057010c00b818515ce010c56f85470b52005c3828049003e2b1c38c8921124a033443c802b0bb620d42ef8ae32b6a1ce44d481a501e201bc318845b04320174062809722921a0c0428033172e28fc2c1834f2a864434709402d809202741d8402b802e45644688795262603fc542401f808600ac016803b008200d40238039002e1c243af88c5106a007c542868d158e1c64bd2803703622b7ca80810f15cd007e021802b005a00ec0208035008e00e400b87090ebe22fc8009571003e))) (q (ReplayFast.packedGroup 5 0x30c00b8cf9118a20d4408800f00361b82007c0c302065b0c0e78631279d003600b8cf9118e221c0228ab1156606bc54c83d913d645e40f595cb1579002e00b8053008a035c07480910102488c31883c90e161d7c46288bf106a411c00592610e6e454c405835f1571002e00b8ac115ce4cd455540078086005c001810b0d0a0084022800900ce2eec0078037015e28540f38007118e0f7c43696810e99000e0048003158a2b6418380170086002c54b81352022231c462884b0ff6204400881cf287e040c598976315f602bc0068dc301621a640b5801504b608bc0178aaf05a651649014011a03602bc00b800900062b140058a972022231c425813515b20c1c0218afb1b8611ec006816b005e05cc0088077000e017c04640118012000c5628017001602bc54b9011118e212c0218afb0162162c43684e324aa124c318840f0c19003605780170012000c562800b152e4044463884b00862bec6e1847b0ff604d42c18001001a005455783d5015e005c0048003158a002c54b9011118e212c0218afb1b8604d43fd847b0b06000400a8aaf0d9a00341228ad92dbe0044009801904a2511c01383a0802b02c4aec810c8023407c04d912325de50dc1ce966107360e3433e8a75101a0142006c00901b6002e005800900062b1456c8307002e1c2402183a307762bac057858b1fe606bc46388c511922abc42588110f2e08ec00681cf0502040c19592031662046401b801115f61a2c81f818d0045004611d92030776027c23a914b06b6165c03595a921360cd2006c0170012000c5628043015e3fcc463886d10962b641dd8aeb07461c242c581af155e003433a807d0d9a526434280370156529c81f86312bc900360018ad9002e0eec57583a300122b143848043015e162c0d78aaf04763fcc4648797118e212c0098307210a2bec345800d059a0f241ef92852cde048c3358671003a138c21784970c6205ecb7e874c801b000c56c801707762bac1d18009158a1c2402180af0b1606bc557823b00264c8c34e828a8017005c001800900622b12004c00d001601240018043002e002457581091662296438280250022231441a801506ba1cdc3188054802b000c006800915d6002c37a83b90092000c00b803d000e03d405781130c49004600b931301250026001800d15b2002c0248043002e02bc2c583af000e0f0454b868d04664d940ca88c7117e2abc425904701ca21fc1e4816b002219dc030805715f6160c6e18009098a02dc15880148023002c051400d8016003495280af02160114004800701660212006c00b00e657d4006800b008a010c00b874f003e00dc0c780290022) (q (ReplayFast.packedGroup 1 0x600180010012011406d4001800601140048043002e001c02980af0b162854000800b018633e4462800d0416003c8bc83c9129a2b1cb718a9a801f) (ReplayFast.packedGroup 0 0x40028285000500160008017000600141c58074800b413c0004003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37784 : (runProg 6 (evenMask 217) (s37784,get4 s37784 0) p37784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h91 h96 h104 h106 h109 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s37784 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u91 91),(R (R (R Z4737 u15 15) u78 78) u79 79),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u1 Z1663 1),Z5413,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2599 114),Z7205,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u68 Z173 68),Z3784,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1120,(R (R Z4905 u15 15) u79 79),Z1120,Z1120⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z6597 u64 64) u128 128),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7414,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4022 u78 78),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u96 Z1228 96),(R (R Z5007 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6852,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u121 Z2938 121),Z7586,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z657,Z4226,Z657,Z657⟩,⟨Z1469,Z5185,Z1469,Z1469⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R Z7030 u64 64) u128 128),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3254,Z7728,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3586,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R Z4764 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z5505 u91 91),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨Z2648,Z7245,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z213 65),Z3829,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1143,(R (R Z4926 u15 15) u79 79),Z1143,Z1143⟩,⟨Z1970,Z6738,Z1970,Z1970⟩,⟨(R u117 Z2788 117),Z7448,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4065 u15 15) u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1302,(R (R Z5047 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2210,(R (R Z6882 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u121 Z3026 121),(R (R Z7629 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z676,(R Z4324 u91 91),Z676,Z676⟩,⟨(R Z1499 u125 125),(R Z5218 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2388,Z7070,Z2388,Z2388⟩,⟨Z3353,(R Z7755 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3641,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4795 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1814,Z5584,Z1814,Z1814⟩,⟨(R u114 Z2694 114),(R (R Z7289 u64 64) u128 128),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z277,Z3874,Z277,Z277⟩,⟨Z1172,(R (R Z4949 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2018,Z6769,Z2018,Z2018⟩,⟨(R u117 Z2836 117),(R Z7476 u104 104),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4103 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1336 u122 122),Z5070,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2241 u105 105),Z6935,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3088,Z7653,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z823 1),Z4478,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1537 96),Z5257,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2444,Z7114,Z2444,Z2444⟩,⟨Z3390,(R (R Z7795 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3725,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1100,(R Z4845 u78 78),Z1100,Z1100⟩,⟨(R u68 Z1853 68),Z5737,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z7351,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z3973 u15 15) u78 78) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1206 u32 32),(R (R Z4972 u15 15) u79 79),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2042,Z6808,Z2042,Z2042⟩,⟨Z2898,Z7522,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z587 68),(R Z4130 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1403,Z5111,Z1403,Z1403⟩,⟨Z2278,(R (R Z6981 u64 64) u128 128),Z2278,Z2278⟩,⟨(R Z3182 u64 64),(R (R Z7687 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u114 Z899 114),Z4618,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u96 Z1634 96),(R Z5324 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2478 u64 64),(R (R Z7157 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3470,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1692 65),(R Z5429 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7220,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z180 1),Z3791,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1124,(R (R Z4910 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1937,Z6716,Z1937,Z1937⟩,⟨(R u53 Z2757 53),(R Z7428 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4046 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R (R Z5011 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6861,Z2189,Z2189⟩,⟨(R u57 Z2953 57),Z7593,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z661,Z4246,Z661,Z661⟩,⟨Z1473,(R Z5193 u91 91),Z1473,Z1473⟩,⟨Z2363,(R (R Z7036 u64 64) u128 128),Z2363,Z2363⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7735 u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R (R Z4769 u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1771,Z5525,Z1771,Z1771⟩,⟨(R Z2661 u113 113),Z7252,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z225,Z3837,Z225,Z225⟩,⟨Z1153,(R (R Z4933 u15 15) u79 79),Z1153,Z1153⟩,⟨(R Z1974 u104 104),Z6746,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2808 53),(R Z7455 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4074 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1312,(R (R Z5051 u15 15) u79 79),Z1312,Z1312⟩,⟨Z2222,Z6892,Z2222,Z2222⟩,⟨(R u121 Z3037 121),Z7636,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z773,(R Z4342 u91 91),Z773,Z773⟩,⟨Z1507,Z5223,Z1507,Z1507⟩,⟨Z2407,Z7077,Z2407,Z2407⟩,⟨Z3368,Z7760,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3670,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4808 u78 78) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1818,Z5661,Z1818,Z1818⟩,⟨Z2699,Z7297,Z2699,Z2699⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨Z1177,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1177,Z1177⟩,⟨(R Z2024 u104 104),(R (R Z6778 u64 64) u128 128),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2846 117),(R (R Z7485 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4112 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1340 u122 122),Z5079,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2259,(R (R Z6958 u64 64) u128 128),Z2259,Z2259⟩,⟨(R (R Z3101 u122 122) u128 128),(R (R Z7659 u64 64) u128 128),(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4502,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨Z2456,Z7119,Z2456,Z2456⟩,⟨Z3417,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3732,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1104,(R Z4857 u78 78),Z1104,Z1104⟩,⟨(R u68 Z1864 68),Z5749,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),Z7358,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3980 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1210 96),(R (R Z4977 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2047,Z6821,Z2047,Z2047⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R (R Z7556 u64 64) u104 104) u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z595,Z4162,Z595,Z595⟩,⟨Z1418,Z5127,Z1418,Z1418⟩,⟨(R u106 Z2282 106),(R Z6995 u104 104),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z7696 u64 64) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z911,Z4670,Z911,Z911⟩,⟨(R u96 Z1640 96),Z5338,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2487,Z7167,Z2487,Z2487⟩,⟨Z3489,(R Z7840 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1734 u42 42),(R Z5462 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2613,Z7228,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z188 1),Z3797,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1128,(R (R Z4917 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1945,(R Z6725 u104 104),Z1945,Z1945⟩,⟨(R u117 (R u114 Z2780 114) 117),(R (R Z7433 u64 64) u128 128),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4055 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R (R Z5026 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R (R Z6868 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u57 Z3002 57),Z7601,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z665,Z4268,Z665,Z665⟩,⟨Z1479,Z5199,Z1479,Z1479⟩,⟨(R u109 (R u106 Z2375 106) 109),Z7053,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨Z3317,Z7739,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3609,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z4775 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1789,Z5535,Z1789,Z1789⟩,⟨Z2666,(R Z7259 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z248,Z3858,Z248,Z248⟩,⟨Z1160,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1160,Z1160⟩,⟨Z1982,Z6751,Z1982,Z1982⟩,⟨(R u53 Z2818 53),(R Z7462 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4086 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1317,(R (R Z5055 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2232,Z6904,Z2232,Z2232⟩,⟨Z3068,Z7641,Z3068,Z3068⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4358 u91 91),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1517,Z5232,Z1517,Z1517⟩,⟨(R (R Z2425 u15 15) u45 45),Z7083,(R (R Z2425 u15 15) u45 45),(R (R Z2425 u15 15) u45 45)⟩,⟨Z3376,(R (R Z7768 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3683,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,(R Z4819 u78 78),Z1082,Z1082⟩,⟨(R u4 Z1828 4),Z5692,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2704 114),Z7323,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z310,Z3882,Z310,Z310⟩,⟨Z1181,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1181,Z1181⟩,⟨(R Z2028 u104 104),Z6789,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2859,(R (R Z7500 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4116 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1349,Z5087,Z1349,Z1349⟩,⟨(R Z2268 u42 42),Z6968,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7666 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z869,Z4540,Z869,Z869⟩,⟨Z1571,Z5297,Z1571,Z1571⟩,⟨Z2463,(R (R Z7127 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3424,(R (R (R Z7822 u64 64) u104 104) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3753,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1110,(R Z4887 u78 78),Z1110,Z1110⟩,⟨(R u117 Z1900 117),Z5864,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),(R (R (R Z7387 u64 64) u104 104) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3985 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1216 96),(R (R Z4995 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2056,Z6829,Z2056,Z2056⟩,⟨(R u57 Z2916 57),Z7568,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z4182,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u96 Z1432 96),Z5135,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2293,Z7005,Z2293,Z2293⟩,⟨Z3211,Z7713,Z3211,Z3211⟩⟩,⟨⟨Z938,Z4718,Z938,Z938⟩,⟨(R u96 Z1649 96),Z5359,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2503 u128 128),Z7175,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3498,(R (R Z7847 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R Z4754 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u114 Z1744 114),(R Z5493 u91 91),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2639,Z7241,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z206 65),Z3823,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,(R (R Z4921 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1949,Z6734,Z1949,Z1949⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7441,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z440,(R (R (R Z4061 u15 15) u79 79) u91 91),Z440,Z440⟩,⟨Z1288,(R (R Z5038 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2200,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2200,Z2200⟩,⟨(R u57 Z3012 57),(R Z7619 u104 104),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z669,Z4303,Z669,Z669⟩,⟨(R Z1495 u125 125),Z5207,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z7062 u104 104),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3339,Z7750,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3633,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4787 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1803,Z5570,Z1803,Z1803⟩,⟨Z2683,(R Z7279 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z264,Z3862,Z264,Z264⟩,⟨Z1165,(R (R Z4943 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1998,(R (R Z6763 u64 64) u128 128),Z1998,Z1998⟩,⟨(R u53 Z2822 53),Z7469,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4094 u15 15) u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1325,Z5061,Z1325,Z1325⟩,⟨(R Z2236 u105 105),Z6919,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3075 u64 64),Z7648,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4394,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1527 96),Z5251,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2432,(R Z7101 u104 104),Z2432,Z2432⟩,⟨Z3384,(R (R (R Z7786 u64 64) u104 104) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3691,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1093,(R Z4825 u78 78),Z1093,Z1093⟩,⟨(R u4 Z1836 4),Z5704,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2709,(R Z7337 u104 104),Z2709,Z2709⟩⟩,⟨⟨(R Z329 u79 79),Z3886,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1195,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1195,Z1195⟩,⟨Z2038,Z6799,Z2038,Z2038⟩,⟨(R Z2881 u64 64),Z7513,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4120 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1365,(R Z5101 u91 91),Z1365,Z1365⟩,⟨(R u106 Z2272 106),(R Z6976 u104 104),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3178,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3178,Z3178⟩⟩,⟨⟨(R Z888 u50 50),Z4594,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u96 Z1588 96),Z5311,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2472,(R (R Z7136 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3441,Z7827,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3759,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1116,(R Z4900 u78 78),Z1116,Z1116⟩,⟨(R u117 Z1909 117),(R (R Z6489 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3992 u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1221,(R (R Z5000 u15 15) u79 79),Z1221,Z1221⟩,⟨(R u106 Z2175 106),Z6839,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2922 57),(R (R Z7577 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z653,Z4198,Z653,Z653⟩,⟨(R u96 Z1439 96),Z5146,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u109 Z2336 109),Z7018,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R Z3233 u64 64),(R (R (R Z7722 u64 64) u104 104) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z956,(R (R (R Z4733 u15 15) u78 78) u79 79),Z956,Z956⟩,⟨(R (R u96 Z1656 96) u128 128),Z5388,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7191,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3528,(R (R Z7852 u64 64) u128 128),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u91 91),(R (R (R Z4739 u15 15) u78 78) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u1 Z1668 1),Z5417,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u114 Z2602 114),Z7212,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u68 Z174 68),Z3786,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1121,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1121,Z1121⟩,⟨Z1924,(R Z6661 u104 104),Z1924,Z1924⟩,⟨Z2753,(R Z7417 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z387,(R Z4032 u78 78),Z387,Z387⟩,⟨Z1231,(R (R Z5008 u15 15) u79 79),Z1231,Z1231⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R Z6855 u64 64) u128 128),(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,⟨(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125),(R (R Z7587 u64 64) u128 128),(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125),(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z658,Z4237,Z658,Z658⟩,⟨Z1470,Z5188,Z1470,Z1470⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z7031,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3256,(R (R Z7729 u64 64) u128 128),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R Z4765 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u114 (R u106 Z1755 106) 114),(R Z5507 u91 91),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨Z2649,(R (R Z7247 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z214 65),Z3830,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,(R (R Z4928 u15 15) u79 79),Z1146,Z1146⟩,⟨(R Z1971 u104 104),(R Z6742 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2789 117),Z7449,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4066 u15 15) u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1305,(R (R Z5048 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2212,(R (R Z6883 u64 64) u128 128),Z2212,Z2212⟩,⟨(R u121 Z3027 121),(R (R Z7631 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z677,(R Z4328 u91 91),Z677,Z677⟩,⟨Z1500,(R Z5219 u91 91),Z1500,Z1500⟩,⟨(R u106 Z2391 106),Z7071,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3355,(R Z7756 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3644,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4797 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1815,Z5585,Z1815,Z1815⟩,⟨(R u114 Z2696 114),(R (R Z7291 u64 64) u128 128),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R Z279 u78 78),Z3875,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1173,(R (R Z4950 u15 15) u79 79),Z1173,Z1173⟩,⟨Z2020,(R Z6773 u104 104),Z2020,Z2020⟩,⟨(R u117 Z2843 117),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4104 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1337 u122 122),Z5072,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2242,(R Z6940 u104 104),Z2242,Z2242⟩,⟨Z3098,(R Z7654 u104 104),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z840 65),Z4496,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1539 96),Z5259,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2452 u79 79),Z7115,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3412,(R (R Z7796 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3726,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1101,(R Z4847 u78 78),Z1101,Z1101⟩,⟨(R u68 Z1854 68),Z5743,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z3975 u15 15) u78 78) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1207 u32 32),(R (R Z4974 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2044,Z6809,Z2044,Z2044⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z7525 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4134,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1404,Z5112,Z1404,Z1404⟩,⟨(R u106 Z2279 106),Z6990,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3183,Z7688,Z3183,Z3183⟩⟩,⟨⟨Z901,Z4658,Z901,Z901⟩,⟨(R u96 Z1635 96),(R Z5326 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2480 u64 64),(R Z7160 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3471,(R Z7837 u104 104),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1698 65),(R Z5430 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z7221 u104 104),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u1 Z181 1),Z3792,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1125,(R (R Z4912 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1938,Z6718,Z1938,Z1938⟩,⟨(R u53 Z2761 53),Z7429,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4050 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R Z5022 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2190,(R (R Z6862 u64 64) u128 128),Z2190,Z2190⟩,⟨Z2999,Z7594,Z2999,Z2999⟩⟩,⟨⟨Z662,Z4250,Z662,Z662⟩,⟨Z1474,Z5194,Z1474,Z1474⟩,⟨Z2364,Z7038,Z2364,Z2364⟩,⟨(R (R Z3260 u125 125) u128 128),Z7736,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R Z4770 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1776,Z5528,Z1776,Z1776⟩,⟨(R Z2662 u113 113),Z7253,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨Z228,Z3839,Z228,Z228⟩,⟨Z1155,(R (R Z4934 u15 15) u79 79),Z1155,Z1155⟩,⟨(R Z1976 u104 104),(R (R Z6747 u64 64) u128 128),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2809 53),Z7456,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z493,(R (R Z4076 u15 15) u79 79),Z493,Z493⟩,⟨Z1313,(R (R Z5052 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2223,(R Z6895 u104 104),Z2223,Z2223⟩,⟨(R u121 Z3039 121),(R Z7637 u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4344 u91 91),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1508,Z5226,Z1508,Z1508⟩,⟨Z2409,Z7078,Z2409,Z2409⟩,⟨Z3372,(R (R Z7762 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4809 u78 78) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1822 4),Z5662,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2700,(R Z7301 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R Z302 u15 15),Z3879,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1178,(R (R (R Z4955 u15 15) u79 79) u91 91),Z1178,Z1178⟩,⟨(R Z2025 u104 104),Z6781,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u117 Z2847 117),(R (R Z7487 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4113 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1343,Z5081,Z1343,Z1343⟩,⟨(R Z2264 u42 42),Z6961,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3102 u122 122),(R Z7661 u104 104),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u65 Z851 65),Z4504,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1564,Z5283,Z1564,Z1564⟩,⟨Z2458,(R Z7122 u104 104),Z2458,Z2458⟩,⟨Z3418,Z7812,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3742,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1105,(R Z4869 u78 78),Z1105,Z1105⟩,⟨Z1871,Z5800,Z1871,Z1871⟩,⟨(R u53 Z2729 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3981 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1211,(R (R Z4978 u15 15) u79 79),Z1211,Z1211⟩,⟨Z2050,(R Z6823 u104 104),Z2050,Z2050⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R Z7563 u64 64) u128 128),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z599,Z4170,Z599,Z599⟩,⟨(R Z1419 u32 32),Z5129,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2284 106),Z6997,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z7699 u104 104),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z917,Z4694,Z917,Z917⟩,⟨(R u96 Z1643 96),Z5339,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2493,(R (R Z7169 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3491,(R (R (R Z7841 u64 64) u104 104) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z5476 u91 91),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2623,Z7235,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z193 1),Z3801,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1129,(R (R Z4918 u15 15) u79 79),Z1129,Z1129⟩,⟨Z1946,(R (R Z6730 u64 64) u128 128),Z1946,Z1946⟩,⟨(R u117 Z2781 117),Z7435,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4056 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R Z5027 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2195,(R Z6869 u104 104),Z2195,Z2195⟩,⟨(R u57 Z3003 57),Z7602,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z666,Z4286,Z666,Z666⟩,⟨Z1481,Z5203,Z1481,Z1481⟩,⟨(R u109 Z2376 109),Z7056,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3319,(R (R Z7740 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3611,Z35,Z35⟩,⟨(R u53 Z1032 53),(R Z4782 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1797,Z5538,Z1797,Z1797⟩,⟨Z2671,Z7261,Z2671,Z2671⟩⟩,⟨⟨Z249,Z3859,Z249,Z249⟩,⟨Z1161,(R (R Z4938 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1984,Z6754,Z1984,Z1984⟩,⟨(R u53 Z2819 53),Z7463,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z517,(R (R Z4087 u15 15) u79 79),Z517,Z517⟩,⟨Z1319,(R (R Z5056 u15 15) u79 79),Z1319,Z1319⟩,⟨Z2233,Z6905,Z2233,Z2233⟩,⟨Z3072,(R (R Z7642 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4362 u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1518,Z5233,Z1518,Z1518⟩,⟨(R u109 Z2428 109),Z7086,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3378,(R (R Z7781 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3684,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,(R Z4822 u78 78),Z1087,Z1087⟩,⟨(R u4 Z1831 4),Z5698,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 Z2705 114),(R (R Z7331 u64 64) u128 128),(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨Z317,Z3883,Z317,Z317⟩,⟨Z1182,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1182,Z1182⟩,⟨Z2029,Z6790,Z2029,Z2029⟩,⟨Z2869,Z7501,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4117 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1358,(R Z5088 u91 91),Z1358,Z1358⟩,⟨(R u106 Z2269 106),(R (R Z6970 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7672 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z875,Z4546,Z875,Z875⟩,⟨(R (R Z1574 u15 15) u32 32),Z5305,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2465,Z7128,Z2465,Z2465⟩,⟨Z3425,Z7824,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3754,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1113,(R Z4888 u78 78),Z1113,Z1113⟩,⟨(R u117 Z1903 117),(R (R Z6025 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3987 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1217 96),(R (R Z4997 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2097 57),Z6836,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2917 57),Z7574,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4186,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1433 96),Z5136,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u109 Z2323 109),Z7006,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3230,Z7715,Z3230,Z3230⟩⟩,⟨⟨Z940,Z4722,Z940,Z940⟩,⟨(R u96 Z1653 96),Z5366,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2504 u104 104) u128 128),Z7179,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3501,Z7849,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3582,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z4756 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z5499 u91 91),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨Z2645,(R Z7242 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z207 65),Z3826,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1135,Z1135⟩,⟨Z1950,Z6735,Z1950,Z1950⟩,⟨(R u117 (R u114 Z2785 114) 117),(R (R Z7443 u64 64) u128 128),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z446,(R (R (R Z4062 u15 15) u79 79) u91 91),Z446,Z446⟩,⟨Z1294,(R (R Z5039 u15 15) u79 79),Z1294,Z1294⟩,⟨Z2202,(R (R Z6877 u64 64) u128 128),Z2202,Z2202⟩,⟨(R u57 Z3013 57),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z670,Z4306,Z670,Z670⟩,⟨(R Z1496 u125 125),(R Z5208 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u109 Z2382 109),Z7064,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3341,Z7751,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3635,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4788 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1805,Z5571,Z1805,Z1805⟩,⟨Z2684,(R (R (R Z7282 u64 64) u104 104) u128 128),Z2684,Z2684⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨Z1166,(R (R Z4945 u15 15) u79 79),Z1166,Z1166⟩,⟨Z2001,Z6764,Z2001,Z2001⟩,⟨(R u117 Z2833 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4095 u15 15) u79 79),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1326,Z5064,Z1326,Z1326⟩,⟨(R Z2237 u105 105),Z6923,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R Z3077 u64 64),Z7649,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4406,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1528 96),Z5253,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u109 Z2438 109),(R (R Z7106 u64 64) u128 128),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3385,Z7788,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3692,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1097,(R Z4838 u78 78),Z1097,Z1097⟩,⟨(R u4 Z1837 4),Z5707,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2710,Z7339,Z2710,Z2710⟩⟩,⟨⟨(R Z332 u79 79),(R Z3914 u91 91),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1198,(R (R Z4967 u15 15) u79 79),Z1198,Z1198⟩,⟨Z2039,Z6803,Z2039,Z2039⟩,⟨Z2882,(R Z7516 u104 104),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z581 68),Z4122,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1367,Z5103,Z1367,Z1367⟩,⟨Z2273,Z6977,Z2273,Z2273⟩,⟨(R Z3179 u64 64),(R (R Z7681 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z891,Z4606,Z891,Z891⟩,⟨Z1594,Z5312,Z1594,Z1594⟩,⟨(R Z2475 u64 64),Z7141,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3446,(R (R Z7829 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3761,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1117,(R Z4901 u78 78),Z1117,Z1117⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6493,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2744 117),(R Z7405 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3994 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1222 96),(R (R Z5001 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2177 106),Z6844,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2926 57),Z7578,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z654,Z4200,Z654,Z654⟩,⟨(R Z1444 u91 91),Z5158,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R Z7021 u64 64) u128 128),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨(R Z3234 u64 64),Z7724,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4734 u15 15) u78 78) u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5399,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7193,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3539,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R (R (R Z4740 u15 15) u78 78) u79 79),Z970,Z970⟩,⟨(R u1 Z1672 1),(R Z5424 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2605 114),(R (R Z7214 u64 64) u128 128),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z175,Z3787,Z175,Z175⟩,⟨Z1122,(R (R Z4907 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1931,(R (R (R Z6669 u64 64) u104 104) u128 128),Z1931,Z1931⟩,⟨(R u53 Z2755 53),Z7418,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4034 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R (R Z5009 u15 15) u79 79),Z1235,Z1235⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z6857 u104 104),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨(R u57 Z2947 57),Z7588,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z659,Z4238,Z659,Z659⟩,⟨Z1471,Z5190,Z1471,Z1471⟩,⟨Z2348,(R (R Z7033 u64 64) u128 128),Z2348,Z2348⟩,⟨Z3257,(R (R Z7731 u64 64) u128 128),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R Z4767 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1765,(R Z5508 u91 91),Z1765,Z1765⟩,⟨Z2659,Z7248,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z218 65),Z3833,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1151,(R (R Z4930 u15 15) u79 79),Z1151,Z1151⟩,⟨(R Z1972 u104 104),Z6744,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2806,Z7450,Z2806,Z2806⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4067 u15 15) u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1310,(R (R Z5049 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2220,Z6887,Z2220,Z2220⟩,⟨(R u121 Z3028 121),(R (R Z7632 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z758,(R Z4334 u91 91),Z758,Z758⟩,⟨Z1505,(R Z5220 u91 91),Z1505,Z1505⟩,⟨Z2401,Z7072,Z2401,Z2401⟩,⟨Z3357,(R (R (R Z7758 u64 64) u104 104) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3647,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4798 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1816,Z5586,Z1816,Z1816⟩,⟨Z2697,(R (R Z7292 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R Z280 u78 78),Z3876,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1174,(R (R Z4951 u15 15) u79 79),Z1174,Z1174⟩,⟨Z2021,Z6775,Z2021,Z2021⟩,⟨(R u117 Z2844 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4106 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1338 u122 122),Z5074,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2247,Z6941,Z2247,Z2247⟩,⟨(R (R Z3099 u122 122) u128 128),Z7656,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4498,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1541 96),Z5261,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2454,(R (R Z7117 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3413,(R (R Z7802 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3727,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1102,(R Z4852 u78 78),Z1102,Z1102⟩,⟨(R u68 Z1859 68),Z5745,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z7353,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1208 u32 32),(R (R Z4975 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2045,(R (R Z6817 u64 64) u128 128),Z2045,Z2045⟩,⟨(R Z2907 u128 128),(R (R Z7530 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4142,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1410,Z5113,Z1410,Z1410⟩,⟨(R u106 Z2280 106),(R (R Z6991 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3204,Z7690,Z3204,Z3204⟩⟩,⟨⟨(R u114 Z903 114),Z4665,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u96 Z1637 96),Z5329,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2481,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2481,Z2481⟩,⟨Z3472,(R Z7838 u104 104),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z5447 u91 91),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7223,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z182 1),Z3793,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1126,(R (R Z4914 u15 15) u79 79),Z1126,Z1126⟩,⟨Z1939,Z6719,Z1939,Z1939⟩,⟨(R u53 Z2762 53),Z7430,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4052 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R (R Z5024 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2191,(R Z6863 u104 104),Z2191,Z2191⟩,⟨(R u57 Z3000 57),(R (R Z7596 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z663,Z4258,Z663,Z663⟩,⟨Z1475,Z5196,Z1475,Z1475⟩,⟨Z2368,Z7042,Z2368,Z2368⟩,⟨(R (R Z3261 u125 125) u128 128),Z7737,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R Z4772 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1782,Z5530,Z1782,Z1782⟩,⟨(R Z2663 u113 113),Z7254,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z236,Z3841,Z236,Z236⟩,⟨Z1156,(R (R Z4935 u15 15) u79 79),Z1156,Z1156⟩,⟨Z1977,Z6748,Z1977,Z1977⟩,⟨(R u53 Z2810 53),Z7458,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z503,(R (R Z4080 u15 15) u79 79),Z503,Z503⟩,⟨Z1315,(R (R Z5053 u15 15) u79 79),Z1315,Z1315⟩,⟨Z2224,(R (R Z6900 u64 64) u128 128),Z2224,Z2224⟩,⟨(R Z3050 u91 91),Z7639,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4354 u91 91),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1509,Z5228,Z1509,Z1509⟩,⟨Z2418,Z7079,Z2418,Z2418⟩,⟨Z3373,(R (R Z7765 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3677,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1070,(R (R Z4810 u78 78) u91 91),Z1070,Z1070⟩,⟨(R u4 Z1825 4),Z5689,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2701,(R (R Z7306 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R Z303 u15 15),Z3880,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1179,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1179,Z1179⟩,⟨(R Z2026 u104 104),Z6783,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2848 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4114 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1346,Z5084,Z1346,Z1346⟩,⟨(R Z2266 u42 42),(R Z6965 u104 104),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3104 u122 122) u128 128),Z7662,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R Z859 u113 113),Z4506,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1566,Z5293,Z1566,Z1566⟩,⟨Z2459,Z7123,Z2459,Z2459⟩,⟨Z3420,(R (R Z7814 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3749,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1107,(R Z4874 u78 78),Z1107,Z1107⟩,⟨(R u53 Z1874 53),Z5849,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2731 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3982 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1212,(R (R Z4991 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2052,Z6826,Z2052,Z2052⟩,⟨(R (R Z2911 u104 104) u128 128),(R (R Z7565 u64 64) u128 128),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z605,Z4174,Z605,Z605⟩,⟨(R Z1420 u32 32),Z5133,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2285,Z6998,Z2285,Z2285⟩,⟨(R (R Z3208 u125 125) u128 128),Z7701,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z928,Z4702,Z928,Z928⟩,⟨(R u96 Z1644 96),Z5352,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z7171 u64 64) u128 128),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3493,(R (R (R Z7842 u64 64) u104 104) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z4751 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1738 u42 42) u50 50),(R Z5490 u91 91),(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨Z2634,(R (R Z7237 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨Z199,Z3803,Z199,Z199⟩,⟨Z1130,(R (R Z4919 u15 15) u79 79),Z1130,Z1130⟩,⟨Z1947,Z6732,Z1947,Z1947⟩,⟨(R u117 Z2782 117),(R Z7438 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4058 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R (R Z5028 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R Z6870 u104 104),Z2196,Z2196⟩,⟨(R u57 Z3010 57),(R (R Z7604 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z667,Z4298,Z667,Z667⟩,⟨Z1485,Z5205,Z1485,Z1485⟩,⟨(R u109 Z2377 109),Z7057,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3331,(R (R Z7747 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4784 u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1799,Z5540,Z1799,Z1799⟩,⟨Z2672,(R (R Z7264 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z250,Z3860,Z250,Z250⟩,⟨Z1162,(R (R Z4940 u15 15) u79 79),Z1162,Z1162⟩,⟨Z1986,Z6755,Z1986,Z1986⟩,⟨(R u53 Z2820 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4088 u15 15) u79 79),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1320,(R Z5058 u91 91),Z1320,Z1320⟩,⟨Z2234,Z6910,Z2234,Z2234⟩,⟨(R Z3073 u64 64),Z7643,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z784 u32 32),Z4374,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1519,Z5247,Z1519,Z1519⟩,⟨(R u109 Z2429 109),(R Z7089 u104 104),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3380,(R Z7782 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3686,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1088,(R Z4823 u78 78),Z1088,Z1088⟩,⟨(R u4 Z1833 4),Z5700,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 Z2706 114),Z7332,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z323,Z3884,Z323,Z323⟩,⟨Z1186,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1186,Z1186⟩,⟨Z2032,(R (R Z6792 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2878,Z7510,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4118 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1363,(R Z5090 u91 91),Z1363,Z1363⟩,⟨(R u106 Z2270 106),Z6971,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3158,(R Z7674 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z885,Z4548,Z885,Z885⟩,⟨(R u96 Z1581 96),Z5308,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2467,(R Z7131 u104 104),Z2467,Z2467⟩,⟨Z3427,Z7825,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,(R Z4896 u78 78),Z1114,Z1114⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6217,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2737 117),(R (R Z7394 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3988 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1218,(R (R Z4998 u15 15) u79 79),Z1218,Z1218⟩,⟨(R u57 Z2099 57),Z6837,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2918 57),Z7575,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4192,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1436,Z5137,Z1436,Z1436⟩,⟨(R u109 Z2325 109),(R (R Z7008 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3231,Z7716,Z3231,Z3231⟩⟩,⟨⟨Z941,Z4726,Z941,Z941⟩,⟨(R (R u96 Z1654 96) u128 128),Z5369,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z7187 u64 64) u128 128),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3503,(R (R Z7850 u64 64) u128 128),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3583,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z4757 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z1749 106),(R Z5501 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2646,Z7243,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z208 65),Z3827,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1137,(R (R Z4923 u15 15) u79 79),Z1137,Z1137⟩,⟨Z1959,Z6736,Z1959,Z1959⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7444,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z461,(R (R (R Z4063 u15 15) u79 79) u91 91),Z461,Z461⟩,⟨Z1299,(R (R Z5040 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2204,Z6878,Z2204,Z2204⟩,⟨(R u57 Z3014 57),(R (R Z7626 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z671,(R Z4314 u91 91),Z671,Z671⟩,⟨(R Z1497 u125 125),(R Z5210 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u106 Z2385 106),Z7066,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3351,(R (R Z7753 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3637,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4790 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1808,Z5582,Z1808,Z1808⟩,⟨(R Z2690 u50 50),(R (R Z7286 u64 64) u128 128),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R Z275 u78 78),Z3868,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1167,(R (R Z4947 u15 15) u79 79),Z1167,Z1167⟩,⟨Z2003,Z6767,Z2003,Z2003⟩,⟨(R u117 Z2834 117),(R Z7474 u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4096 u15 15) u79 79),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1328,Z5066,Z1328,Z1328⟩,⟨(R Z2238 u105 105),(R (R Z6931 u64 64) u128 128),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3086,(R (R Z7651 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z811,Z4410,Z811,Z811⟩,⟨(R u96 Z1530 96),Z5255,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u109 Z2439 109),Z7109,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3386,(R (R Z7790 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3696,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1098,(R Z4842 u78 78),Z1098,Z1098⟩,⟨(R u4 Z1838 4),Z5723,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2717,(R (R Z7342 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R Z333 u79 79),Z3959,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1203 u32 32),(R (R Z4968 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2040,(R (R Z6805 u64 64) u128 128),Z2040,Z2040⟩,⟨(R Z2883 u64 64),Z7520,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4124,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,Z5104,Z1394,Z1394⟩,⟨Z2274,Z6978,Z2274,Z2274⟩,⟨(R Z3180 u64 64),(R (R Z7684 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z895,Z4614,Z895,Z895⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5313 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2476,(R (R Z7144 u64 64) u128 128),Z2476,Z2476⟩,⟨Z3456,(R (R Z7831 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3762,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1118,(R Z4903 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1913 117),Z6553,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3996 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1223 96),(R (R Z5003 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2180 106),Z6845,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2927 57),(R Z7582 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z655,Z4206,Z655,Z655⟩,⟨Z1447,Z5163,Z1447,Z1447⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),(R Z7023 u104 104),(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨(R Z3235 u64 64),(R (R Z7726 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z966,(R (R (R Z4735 u15 15) u78 78) u79 79),Z966,Z966⟩,⟨(R (R u96 Z1658 96) u128 128),Z5401,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7197,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3540,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1689 65),(R Z5428 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7217,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z176 1),Z3789,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1123,(R (R Z4909 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1935,Z6714,Z1935,Z1935⟩,⟨(R u53 Z2756 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4044 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R (R Z5010 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z6860,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨(R u57 Z2950 57),(R Z7591 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z660,Z4242,Z660,Z660⟩,⟨Z1472,Z5192,Z1472,Z1472⟩,⟨Z2362,(R (R Z7035 u64 64) u128 128),Z2362,Z2362⟩,⟨(R (R Z3258 u125 125) u128 128),Z7734,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R Z4768 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1770,Z5521,Z1770,Z1770⟩,⟨(R Z2660 u113 113),Z7250,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u65 Z219 65),Z3835,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1152,(R (R Z4932 u15 15) u79 79),Z1152,Z1152⟩,⟨(R Z1973 u104 104),Z6745,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2807 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4068 u15 15) u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1311,(R (R Z5050 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2221,Z6888,Z2221,Z2221⟩,⟨(R u121 Z3036 121),Z7635,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z771,(R Z4336 u91 91),Z771,Z771⟩,⟨Z1506,(R Z5221 u91 91),Z1506,Z1506⟩,⟨Z2406,(R Z7076 u104 104),Z2406,Z2406⟩,⟨Z3359,Z7759,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4799 u78 78) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1817,Z5660,Z1817,Z1817⟩,⟨Z2698,Z7295,Z2698,Z2698⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨Z1176,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1176,Z1176⟩,⟨Z2023,Z6777,Z2023,Z2023⟩,⟨(R u117 Z2845 117),Z7483,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4108 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1339 u122 122),Z5077,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2248,(R (R Z6945 u64 64) u128 128),Z2248,Z2248⟩,⟨(R (R Z3100 u122 122) u128 128),Z7657,(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4500,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1551 u78 78),Z5263,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2455,Z7118,Z2455,Z2455⟩,⟨Z3415,(R Z7805 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1103,(R Z4855 u78 78),Z1103,Z1103⟩,⟨(R u68 Z1860 68),Z5748,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),(R Z7356 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3978 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1209,(R (R Z4976 u15 15) u79 79),Z1209,Z1209⟩,⟨Z2046,Z6820,Z2046,Z2046⟩,⟨(R Z2908 u104 104),(R (R Z7538 u64 64) u128 128),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z592 68),Z4154,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1415 u32 32),Z5114,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2281 106),Z6992,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z7691 u104 104),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u114 Z908 114),Z4667,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u96 Z1638 96),Z5336,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2484,(R (R Z7166 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3488,(R (R (R Z7839 u64 64) u104 104) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1712,(R Z5453 u91 91),Z1712,Z1712⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R Z7226 u64 64) u128 128),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z186 1),Z3794,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1127,(R (R Z4916 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1942,Z6722,Z1942,Z1942⟩,⟨(R u53 Z2763 53),Z7431,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4054 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R Z5025 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2193,Z6864,Z2193,Z2193⟩,⟨(R u57 Z3001 57),(R Z7599 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z664,Z4266,Z664,Z664⟩,⟨Z1476,Z5197,Z1476,Z1476⟩,⟨(R (R Z2370 u42 42) u45 45),(R (R Z7052 u64 64) u128 128),(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨(R Z3263 u125 125),Z7738,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3606,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z4773 u78 78),Z1023,Z1023⟩,⟨Z1787,Z5531,Z1787,Z1787⟩,⟨(R Z2665 u113 113),(R (R Z7256 u64 64) u128 128),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z243,Z3854,Z243,Z243⟩,⟨Z1158,(R (R Z4936 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1981,Z6750,Z1981,Z1981⟩,⟨(R u53 Z2817 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4085 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1316,(R (R Z5054 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2225,Z6903,Z2225,Z2225⟩,⟨Z3052,Z7640,Z3052,Z3052⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4356 u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1510,Z5230,Z1510,Z1510⟩,⟨(R (R Z2423 u15 15) u45 45),(R (R Z7081 u64 64) u128 128),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3375,(R (R Z7767 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3682,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,(R (R Z4811 u78 78) u91 91),Z1076,Z1076⟩,⟨(R u4 Z1827 4),Z5691,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2703 114),(R (R Z7319 u64 64) u128 128),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R Z306 u15 15),Z3881,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1180,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1180,Z1180⟩,⟨(R Z2027 u104 104),(R Z6787 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2857,Z7491,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4115 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1347,Z5086,Z1347,Z1347⟩,⟨Z2267,Z6967,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7665,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z864,Z4510,Z864,Z864⟩,⟨Z1568,Z5294,Z1568,Z1568⟩,⟨Z2461,Z7125,Z2461,Z2461⟩,⟨Z3422,(R Z7819 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3750,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1108,(R Z4885 u78 78),Z1108,Z1108⟩,⟨(R Z1893 u45 45),Z5852,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u53 Z2732 53),(R Z7384 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3984 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1213 96),(R (R Z4993 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2055,(R (R Z6828 u64 64) u128 128),Z2055,Z2055⟩,⟨(R u57 Z2914 57),Z7567,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4178,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R u96 Z1431 96),Z5134,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2287,(R (R Z7000 u64 64) u128 128),Z2287,Z2287⟩,⟨(R (R Z3209 u122 122) u125 125),(R (R Z7704 u64 64) u128 128),(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z935,Z4714,Z935,Z935⟩,⟨(R u96 Z1646 96),Z5356,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2502 u104 104),(R (R Z7172 u64 64) u128 128),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3495,(R (R Z7845 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R (R Z4753 u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z1743 106),(R Z5492 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2635,Z7238,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z202 65),Z3806,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1132,(R (R Z4920 u15 15) u79 79),Z1132,Z1132⟩,⟨Z1948,Z6733,Z1948,Z1948⟩,⟨(R u117 Z2783 117),Z7439,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z436 u105 105),(R (R Z4060 u15 15) u79 79),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1282 u91 91),(R (R Z5037 u15 15) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,(R Z6871 u104 104),Z2198,Z2198⟩,⟨(R u57 Z3011 57),(R (R Z7617 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z668,Z4302,Z668,Z668⟩,⟨Z1487,Z5206,Z1487,Z1487⟩,⟨(R u109 (R u106 Z2379 106) 109),Z7058,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3337,Z7749,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3620,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4785 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1802,Z5568,Z1802,Z1802⟩,⟨Z2674,(R (R Z7277 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z258,Z3861,Z258,Z258⟩,⟨Z1163,(R (R Z4941 u15 15) u79 79),Z1163,Z1163⟩,⟨Z1995,Z6759,Z1995,Z1995⟩,⟨(R u53 Z2821 53),(R Z7468 u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4093 u15 15) u79 79),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1322,Z5059,Z1322,Z1322⟩,⟨Z2235,(R (R Z6916 u64 64) u128 128),Z2235,Z2235⟩,⟨(R Z3074 u64 64),(R Z7646 u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4376,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1520,Z5249,Z1520,Z1520⟩,⟨(R u109 Z2430 109),Z7098,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3382,(R Z7784 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3689,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1090,(R Z4824 u78 78),Z1090,Z1090⟩,⟨(R u4 Z1834 4),Z5703,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 Z2707 114),Z7334,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R Z328 u79 79),Z3885,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1192,(R (R (R Z4964 u15 15) u79 79) u91 91),Z1192,Z1192⟩,⟨Z2033,Z6798,Z2033,Z2033⟩,⟨(R Z2880 u64 64),(R (R Z7511 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4119 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1364,(R Z5100 u91 91),Z1364,Z1364⟩,⟨(R u106 Z2271 106),Z6973,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3177,(R Z7676 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z887 u50 50),Z4550,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u96 Z1583 96),Z5309,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2469,Z7133,Z2469,Z2469⟩,⟨Z3428,(R (R Z7826 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3758,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1115,(R Z4899 u78 78),Z1115,Z1115⟩,⟨(R u117 Z1907 117),(R Z6427 u104 104),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),(R (R Z7396 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z3990 u78 78) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1219 96),(R (R Z4999 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2173 106),(R (R Z6838 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2920 57),Z7576,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4196 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1438 96),Z5141,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u109 Z2330 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3232 u64 64),(R Z7719 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z950,Z4730,Z950,Z950⟩,⟨(R (R u96 Z1655 96) u128 128),Z5371,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R Z2506 u104 104) u128 128),Z7189,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3527,(R (R Z7851 u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z4761 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u114 Z1750 114),(R Z5504 u91 91),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2647,Z7244,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z212 65),Z3828,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1141,(R (R Z4925 u15 15) u79 79),Z1141,Z1141⟩,⟨Z1968,Z6737,Z1968,Z1968⟩,⟨(R u117 Z2787 117),(R Z7447 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4064 u15 15) u79 79) u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1300,(R (R Z5041 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2207,(R (R Z6880 u64 64) u128 128),Z2207,Z2207⟩,⟨(R u57 Z3015 57),Z7627,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z672,(R Z4322 u91 91),Z672,Z672⟩,⟨(R Z1498 u125 125),(R Z5215 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u106 Z2386 106),(R (R Z7067 u64 64) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3352,(R Z7754 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3639,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4792 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1813,Z5583,Z1813,Z1813⟩,⟨(R u114 Z2693 114),Z7287,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R Z276 u78 78),Z3873,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1169,(R (R Z4948 u15 15) u79 79),Z1169,Z1169⟩,⟨Z2014,Z6768,Z2014,Z2014⟩,⟨(R u117 Z2835 117),(R Z7475 u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z546,(R (R Z4102 u15 15) u79 79),Z546,Z546⟩,⟨Z1331,Z5069,Z1331,Z1331⟩,⟨(R Z2239 u105 105),Z6934,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3087,Z7652,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z814 1),Z4414,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1531,Z5256,Z1531,Z1531⟩,⟨(R u109 Z2441 109),(R Z7112 u104 104),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3388,(R (R Z7793 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3719,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1099,(R Z4844 u78 78),Z1099,Z1099⟩,⟨(R u68 Z1848 68),Z5736,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),Z7343,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z3963,Z334,Z334⟩,⟨Z1205,(R (R Z4970 u15 15) u79 79),Z1205,Z1205⟩,⟨Z2041,Z6806,Z2041,Z2041⟩,⟨Z2892,(R (R Z7521 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z586 68),Z4126,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1398,Z5108,Z1398,Z1398⟩,⟨Z2276,Z6979,Z2276,Z2276⟩,⟨(R Z3181 u64 64),(R (R Z7686 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u114 Z897 114),Z4616,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u96 Z1633 96),(R Z5322 u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2477 u64 64),(R (R Z7151 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3469,(R (R Z7832 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3763,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1119,(R (R Z4904 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z6565 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2751 117),Z7412,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4004 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1226 96),(R (R Z5005 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R Z6847 u64 64) u128 128),(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,⟨(R u57 Z2929 57),Z7584,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z656,Z4218,Z656,Z656⟩,⟨Z1450,Z5176,Z1450,Z1450⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R (R Z7026 u64 64) u104 104) u128 128),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3237,Z7727,Z3237,Z3237⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1659,Z5408,Z1659,Z1659⟩,⟨(R u114 Z2598 114),(R (R Z7201 u64 64) u128 128),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37784 ok37784)
