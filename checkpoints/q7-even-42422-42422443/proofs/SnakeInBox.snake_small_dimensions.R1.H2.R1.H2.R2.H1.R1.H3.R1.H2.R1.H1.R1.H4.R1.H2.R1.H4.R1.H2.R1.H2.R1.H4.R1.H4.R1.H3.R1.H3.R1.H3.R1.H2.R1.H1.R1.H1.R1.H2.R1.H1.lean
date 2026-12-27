import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s27380 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 8560181059691454447664) (lf 90117)) (node (lf 88859811120685952419553286) (lf 113261241024556) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4228259873) (lf 9371927887421373104206) (lf 4228259873) (lf 4228259873)) (node (lf 8523604047) (lf 7231916387398939181068) (lf 8523604047) (lf 8523604047))) (node (node (lf 1006739467) (lf 3522881) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 13825114190) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399367) (lf 1144052852273938544) (lf 14027399367) (lf 14027399367)) (node (lf 1071984270166999238) (lf 846754801579950094) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1812127763) (lf 3359083) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 9371909854331165917228) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 1022421579353014298) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 6494001593950499291158) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214813719) (lf 17046741118) (lf 2214813719) (lf 2214813719)) (node (lf 1531963) (lf 9371981917422762115126) (lf 1531963) (lf 1531963)) (node (lf 123709622509769) (lf 1022431476971077688) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440295481) (lf 7305703374689027883040) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1204363) (lf 3277077) (lf 936852082894962748) (lf 1204363)) (node (lf 7046766629) (lf 119858445107246) (lf 7046766629) (lf 7046766629)) (node (lf 97322144410151951708749891) (lf 1035953265466703956) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510288977) (lf 5903633721598635327502) (lf 6510288977) (lf 6510288977))) (node (node (lf 9887652990688889487364) (lf 3440973) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943849737030778894) (lf 16912449620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758980235) (lf 1022435872064864268) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 6493929535256949604372) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83572884127876) (lf 3252619) (lf 83572884127876) (lf 83572884127876)) (node (lf 101716973625493) (lf 8265060175009817395246) (lf 101716973625493) (lf 101716973625493)) (node (lf 941365585509941392) (lf 1022424878290599968) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7584211025) (lf 855766398881218582) (lf 7584211025) (lf 7584211025))) (node (node (lf 4228046863) (lf 1144009971319816199) (lf 4228046863) (lf 4228046863)) (node (lf 1548349) (lf 8265123232001670463546) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 1044938474623098940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007707) (lf 855771896439357472) (lf 1007707) (lf 1007707)))) (node (node (node (lf 188423) (lf 3162407) (lf 8560280149878373056580) (lf 188423)) (node (lf 3154485291) (lf 126455917625396) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 8486529212276024311894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 7231817309306648477710) (lf 843875) (lf 843875))) (node (node (lf 113809185431691) (lf 3473751) (lf 113809185431691) (lf 113809185431691)) (node (lf 8781505959783715618958) (lf 15033303136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301381) (lf 124804099981326) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941731) (lf 7674674278363839266836) (lf 1941731) (lf 1941731))) (node (node (lf 2214797335) (lf 3506559) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091763) (lf 1144009971320356910) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133264076869) (lf 1022431475628900388) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007251) (lf 7674566195271317061658) (lf 2007251) (lf 2007251))) (node (node (lf 2617548835) (lf 1144027563506122759) (lf 2617548835) (lf 2617548835)) (node (lf 138551150198964) (lf 9371873843126332932172) (lf 138551150198964) (lf 138551150198964)) (node (lf 68725718605901) (lf 1044959921408114758) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089087) (lf 6789149506826970382372) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1187975) (lf 3506485) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 119859250413626) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486430125394151096454) (lf 1144037459111051360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474179749) (lf 7674584203072756809742) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5436088337) (lf 3375461) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 138555109113976) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 1022408384944848918) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194637) (lf 7231817313704694988822) (lf 7584194637) (lf 7584194637))) (node (node (lf 12416458905) (lf 688133) (lf 12416458905) (lf 12416458905)) (node (lf 66524279136309) (lf 1008905280094470196) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748167) (lf 846773493613166640) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 891797394923503642) (lf 7852564533) (lf 7852564533))) (node (node (lf 99517413531813) (lf 1144039658604183652) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705583) (lf 1117004865827897420) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 7231763265011608305676) (lf 69825498701915) (lf 69825498701915)) (node (lf 1024121) (lf 828759094768107568) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 548871) (lf 3227913) (lf 972874282844225584) (lf 548871)) (node (lf 6715398561535624495238) (lf 123156845821996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4094107681) (lf 9298194954321929224270) (lf 4094107681) (lf 4094107681)) (node (lf 53332690018385) (lf 855760901323079692) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9597722763) (lf 3195205) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 125358150811726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564270277) (lf 1022398488668962828) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243941) (lf 7305793436785970806798) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161191059) (lf 3506539) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 9298167914032467279916) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553310987325458780586000) (lf 1022431474957811738) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449927727) (lf 7305703369191469744150) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214780943) (lf 783720902222528556) (lf 2214780943) (lf 2214780943)) (node (lf 94905178115550791936065562) (lf 7600977394952135344186) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043033) (lf 1044959920468590648) (lf 136903762043033) (lf 136903762043033)) (node (lf 66527500640313) (lf 8560081971703559094304) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597587) (lf 3277079) (lf 882809986878046270) (lf 1597587)) (node (lf 11342766245) (lf 11677859886) (lf 11342766245) (lf 11342766245)) (node (lf 13624729795) (lf 1144039658134208596) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 7010438366023221690382) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112709673787531) (lf 3440975) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318524477583) (lf 14362214486) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698504387) (lf 1022399588314824718) (lf 14698504387) (lf 14698504387)) (node (lf 9150634525732254580904) (lf 5903651739295679725588) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 9298086850338686091310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 1022438072430329888) (lf 1728595) (lf 1728595)) (node (lf 7583965233) (lf 8560181045397803286550) (lf 7583965233) (lf 7583965233))) (node (node (lf 10551960982613844508694) (lf 1135006071070359604) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 33539064504365) (lf 9298167921729048674362) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733439131) (lf 124807321206846) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056411) (lf 8560172043696106668064) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1237127) (lf 3326247) (lf 990906273539784784) (lf 1237127)) (node (lf 11745468587) (lf 139650057355316) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 9298276023513268551766) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 8559982882616152113166) (lf 1892579) (lf 1892579))) (node (node (lf 7600842263877932630150) (lf 3227993) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688749) (lf 126459138850916) (lf 62125695688749) (lf 62125695688749)) (node (lf 121509793800333) (lf 1022407285298987028) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 7674737328758622568468) (lf 1958115) (lf 1958115))) (node (node (lf 3825410069) (lf 11543830572) (lf 3825410069) (lf 3825410069)) (node (lf 101717107859607) (lf 7600896326860307644468) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995510293) (lf 1044959919126413348) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859795) (lf 8560009910810986151962) (lf 1859795) (lf 1859795))) (node (node (lf 12013838499) (lf 123154228707424) (lf 12013838499) (lf 12013838499)) (node (lf 1564735) (lf 1135019264605585484) (lf 1564735) (lf 1564735)) (node (lf 68725718556749) (lf 1044959922079203408) (lf 68725718556749) (lf 68725718556749)) (node (lf 17114808558) (lf 7674674287159932289060) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 1187973) (lf 3424567) (lf 1187973) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 12483166266) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1646665) (lf 9371981942711529554020) (lf 1646665) (lf 1646665)) (node (lf 8707908163813707907236) (lf 7010555459613533536270) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11879456911) (lf 3539301) (lf 11879456911) (lf 11879456911)) (node (lf 3959873587) (lf 8043564137036567134252) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644899552838074382) (lf 1022424877619511318) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693613) (lf 693636812295585814) (lf 7315693613) (lf 7315693613))) (node (node (lf 6107127827) (lf 15301640197) (lf 6107127827) (lf 6107127827)) (node (lf 8120639541) (lf 9371972909123995729972) (lf 8120639541) (lf 8120639541)) (node (lf 118761685926086) (lf 1022425978875985968) (lf 118761685926086) (lf 118761685926086)) (node (lf 16712114357) (lf 8560226083593100328986) (lf 16712114357) (lf 16712114357))) (node (node (lf 6641602578041397330052) (lf 138546787516421) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015911309487) (lf 9372081008709192351820) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701903) (lf 5903624713299868942348) (lf 69825498701903) (lf 69825498701903)) (node (lf 8121098337) (lf 846773493277622320) (lf 8121098337) (lf 8121098337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 7674692312553558081592) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 138550008840236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 499745) (lf 1008926169741606996) (lf 499745) (lf 499745)) (node (lf 53332689952801) (lf 990868890144440332) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10403045515) (lf 3342661) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488437388) (lf 139651802185806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638143177) (lf 1022408384273760268) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227529) (lf 8560172033800502018062) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12013756563) (lf 3457393) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 1135001672419770412) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085573325) (lf 1044959918455324698) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718439) (lf 792716004097916950) (lf 17114718439) (lf 17114718439))) (node (node (lf 6375612431) (lf 1026915279751708677) (lf 6375612431) (lf 6375612431)) (node (lf 103916399648923) (lf 8265069188806141919290) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008925627905540248) (lf 891816086956720188) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136904835801273) (lf 8560118000500578123808) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 172037) (lf 3359011) (lf 972881979425620030) (lf 172037)) (node (lf 11879653541) (lf 100067638165556) (lf 11879653541) (lf 11879653541)) (node (lf 55531042021443) (lf 139646433362004) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709823844560) (lf 7969669057857863204878) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 918813498284261508) (lf 3244369) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403519221903) (lf 123159932829786) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 1130500273023090702) (lf 44535388872717) (lf 44535388872717)) (node (lf 893003) (lf 8560009907512451268628) (lf 893003) (lf 893003))) (node (node (lf 118209782145171) (lf 3441021) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 9298122879135705120814) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 1022408385884373028) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 8560226081394077073430) (lf 958547) (lf 958547))) (node (node (lf 270353) (lf 102263507779642) (lf 270353) (lf 270353)) (node (lf 8389107765) (lf 1144016568390123578) (lf 8389107765) (lf 8389107765)) (node (lf 9224362949183415074970) (lf 1022431477776384068) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852565098911132447113276) (lf 7969930276531855818784) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 204805) (lf 3522861) (lf 8560280160873489334360) (lf 204805)) (node (lf 12550791339) (lf 12214730806) (lf 12550791339) (lf 12550791339)) (node (lf 98531217785703672605851654) (lf 9371954915616207143002) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930430971941) (lf 7010483402019495477262) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1140973581) (lf 3359067) (lf 1140973581) (lf 1140973581)) (node (lf 7583703085) (lf 139653278580836) (lf 7583703085) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 1022420479438716948) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859787) (lf 8560226080294565445652) (lf 1859787) (lf 1859787))) (node (node (lf 5973155865) (lf 12080685108) (lf 5973155865) (lf 5973155865)) (node (lf 855785096552530086) (lf 9371864822732938641460) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 48934106587207) (lf 1022420480646676518) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 8117360110635189665818) (lf 2007157) (lf 2007157))) (node (node (lf 55528894308389) (lf 1144037459110920199) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 8265123241897275113548) (lf 8523341883) (lf 8523341883)) (node (lf 139103322218701) (lf 124809334472796) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523849841) (lf 8560081975002093977638) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1253521) (lf 3391803) (lf 1253521) (lf 1253521)) (node (lf 97318390292621) (lf 113263388508236) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028807) (lf 9298276031209849946212) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 8117360104038119899150) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940557) (lf 3457383) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 8264952087519248678956) (lf 12148170915) (lf 12148170915)) (node (lf 131405666967695) (lf 82470016630806) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484325) (lf 6936696430122569564182) (lf 16980484325) (lf 16980484325))) (node (node (lf 120409073868947) (lf 1089648) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614280873) (lf 9372062981116543303732) (lf 136901614280873) (lf 136901614280873)) (node (lf 118211594469526) (lf 1022438073504071728) (lf 118211594469526) (lf 118211594469526)) (node (lf 8121147479) (lf 6936714450018637217824) (lf 8121147479) (lf 8121147479))) (node (node (lf 8412526040113757855876) (lf 1135043454465704056) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 105015844192430) (lf 8265105228598277226574) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825364451415) (lf 6493929530858903093260) (lf 69825364451415) (lf 69825364451415)) (node (lf 14167666970339759226976) (lf 8560145030894435418160) (lf 14167666970339759226976) (lf 14167666970339759226976))))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 855787289602146364) (lf 1597573)) (node (lf 3825541159) (lf 112161863598126) (lf 3825541159) (lf 3825541159)) (node (lf 401441) (lf 1135026961187029076) (lf 401441) (lf 401441)) (node (lf 53332555800609) (lf 7231790287708884205582) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 13624369291) (lf 3260743) (lf 13624369291) (lf 13624369291)) (node (lf 34637770711055) (lf 15301640276) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107521035) (lf 1022420478901846028) (lf 6107521035) (lf 6107521035)) (node (lf 136904835916005) (lf 990869989656068110) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801122323) (lf 3391859) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915996995749) (lf 837765195719196718) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085556937) (lf 1022418281220735008) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718383) (lf 7674692293861860409366) (lf 17114718383) (lf 17114718383))) (node (node (lf 6375563287) (lf 1135001673023848492) (lf 6375563287) (lf 6375563287)) (node (lf 9224227824150620029098) (lf 1144016568389894202) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117015867454455960) (lf 972880880249536572) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121530463204868280) (lf 7231979448788838760480) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1220741) (lf 3227941) (lf 936856480941473860) (lf 1220741)) (node (lf 15637815465) (lf 12080283700) (lf 15637815465) (lf 15637815465)) (node (lf 97926681115941660810297348) (lf 9298140915524447191126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709555343520) (lf 5903651735997144842254) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1171471) (lf 3473749) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 138553095848026) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 1022424877082640398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007659) (lf 6789194534027151147028) (lf 1007659) (lf 1007659))) (node (node (lf 963870386017198214) (lf 3359103) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93694038668630720082395158) (lf 1008901981559586862) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14698569875) (lf 1022420480512458788) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 6789122479731647971354) (lf 811059) (lf 811059))) (node (node (lf 15033704600) (lf 1144026463994478599) (lf 15033704600) (lf 15033704600)) (node (lf 139100906021045) (lf 8043708269816829296716) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555817037) (lf 1044959921273897028) (lf 53332555817037) (lf 53332555817037)) (node (lf 1139548161054703804) (lf 8117540257918819696672) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 335897) (lf 3522863) (lf 335897) (lf 335897)) (node (lf 26941055131661) (lf 112162668904506) (lf 26941055131661) (lf 26941055131661)) (node (lf 118211393167559) (lf 1026943867859796064) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076773038304280612) (lf 8117288046444081840142) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214731789) (lf 3490139) (lf 2214731789) (lf 2214731789)) (node (lf 797232803100295312) (lf 139653412798566) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1695823) (lf 1022435872601735188) (lf 1695823) (lf 1695823)) (node (lf 9224444023323630321834) (lf 6493947550754970746902) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14563877015) (lf 12482723845) (lf 14563877015) (lf 14563877015)) (node (lf 855784546461073558) (lf 1144013269855010868) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232641372183) (lf 1022431475763118118) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566565) (lf 7674701303260138422298) (lf 8389566565) (lf 8389566565))) (node (node (lf 88255274414891845003001860) (lf 125351842578437) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516143) (lf 1008918474234003532) (lf 516143) (lf 516143)) (node (lf 138553297944780) (lf 5534662810227242549260) (lf 138553297944780) (lf 138553297944780)) (node (lf 8523751521) (lf 7674737338654227218470) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1646745) (lf 3522875) (lf 1646745) (lf 1646745)) (node (lf 130304007577765) (lf 13691125836) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973352521) (lf 9298276032309361573990) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 7674674275065304383502) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7674638256168252850316) (lf 3211625) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12282388627) (lf 9371864818334892130348) (lf 12282388627) (lf 12282388627)) (node (lf 1071971074416623758) (lf 1022408385213284378) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16980484269) (lf 7969714098252183502870) (lf 16980484269) (lf 16980484269))) (node (node (lf 119859250946194) (lf 16644104312) (lf 119859250946194) (lf 119859250946194)) (node (lf 1116994424628740248) (lf 9298086854736732602422) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 66526963769429) (lf 846777891659677752) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798647) (lf 6789194540624220913696) (lf 7986798647) (lf 7986798647))) (node (node (lf 56628540203047) (lf 95669054717996) (lf 56628540203047) (lf 56628540203047)) (node (lf 139650796011694) (lf 9371909873022863589454) (lf 139650796011694) (lf 139650796011694)) (node (lf 8523604059) (lf 7010483400919983849484) (lf 8523604059) (lf 8523604059)) (node (lf 3293443) (lf 882802290296651824) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 7969930285327948841008) (lf 155653)) (node (lf 88859811120685952352403462) (lf 11543412780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 516145) (lf 1008919573745631310) (lf 516145) (lf 516145)) (node (lf 1843297) (lf 7674638245168773726220) (lf 1843297) (lf 1843297))) (node (node (lf 1812045835) (lf 3547567) (lf 1812045835) (lf 1812045835)) (node (lf 130304812884133) (lf 117661569302606) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564270279) (lf 9372081032898448162936) (lf 14564270279) (lf 14564270279)) (node (lf 1071984270166999206) (lf 8560136005003482988558) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 10134659219) (lf 3391851) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579221) (lf 981879284283686956) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192783) (lf 1130507970409906202) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 6936768487716607623190) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214813711) (lf 17046683655) (lf 2214813711) (lf 2214813711)) (node (lf 94905178124558541550665770) (lf 1135007169977909302) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930391) (lf 1022435875017654328) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121032793) (lf 7674638256163890004000) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1335435) (lf 3326229) (lf 972880879913992252) (lf 1335435)) (node (lf 3825606697) (lf 123156980039726) (lf 3825606697) (lf 3825606697)) (node (lf 13356277955) (lf 125351842578516) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 6493929531958414721038) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9887797105876965343236) (lf 3457357) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155307) (lf 17046683732) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893198019) (lf 124803965763596) (lf 13893198019) (lf 13893198019)) (node (lf 1117020816129425608) (lf 6789077440436839301140) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 810731505810817156) (lf 3309943) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 918829989012013102) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008921229322190992) (lf 1022425977802244128) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584161873) (lf 7674728322658879438870) (lf 7584161873) (lf 7584161873))) (node (node (lf 6375530511) (lf 1144009971924451374) (lf 6375530511) (lf 6375530511)) (node (lf 4094124085) (lf 981886980865081402) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357895706) (lf 1044959920737026108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007675) (lf 7305793446681575456800) (lf 1007675) (lf 1007675)))) (node (node (node (lf 319495) (lf 3211559) (lf 972886377472131142) (lf 319495)) (node (lf 3020251171) (lf 12080513076) (lf 3020251171) (lf 3020251171)) (node (lf 1026930679425286276) (lf 1035945569556414550) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811075) (lf 7674539167076483022862) (lf 811075) (lf 811075))) (node (node (lf 113811198713999) (lf 3490135) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959233624260750) (lf 136354475212896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 1044959917650018318) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056429) (lf 7674692292762348781588) (lf 2056429) (lf 2056429))) (node (node (lf 3825410071) (lf 3539327) (lf 3825410071) (lf 3825410071)) (node (lf 101717107957911) (lf 9150404814656219037748) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133264076821) (lf 1022435873675477028) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007219) (lf 7969714100451206758426) (lf 2007219) (lf 2007219))) (node (node (lf 87650737709102135901454371) (lf 1117010363385823237) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 138551150198956) (lf 981896874993287244) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332555767885) (lf 1022435876628267088) (lf 53332555767885) (lf 53332555767885)) (node (lf 8523735135) (lf 6789194542823244169252) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1253511) (lf 3522869) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 123157785346106) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466154191170060422) (lf 9372081019704308629600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705543946405) (lf 7231871352502177021966) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 5436219409) (lf 3424613) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 139654620758136) (lf 3691421747) (lf 3691421747)) (node (lf 52232104501263) (lf 1022413882503069718) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194605) (lf 7305604289999667413014) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563942553) (lf 14630469637) (lf 14563942553) (lf 14563942553)) (node (lf 8120639543) (lf 9298167918430513791028) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 1022420481317765168) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 7969930273233320935450) (lf 7852433461) (lf 7852433461))) (node (node (lf 125905692598437) (lf 1144039658738401380) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341883) (lf 1135019264605814860) (lf 8523341883) (lf 8523341883)) (node (lf 6510338139) (lf 7305550241306580729868) (lf 6510338139) (lf 6510338139)) (node (lf 8389533793) (lf 8560118009296671146032) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 155659) (lf 3260681) (lf 990888681353740336) (lf 155659)) (node (lf 8486285992611741450374) (lf 126455380754476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 499769) (lf 1135020364117442638) (lf 499769) (lf 499769)) (node (lf 6510338137) (lf 882782499087351820) (lf 6510338137) (lf 6510338137))) (node (node (lf 10403029131) (lf 3227973) (lf 10403029131) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 13825343566) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638012101) (lf 1022399588180606988) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755045) (lf 7674728318260832927758) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403111059) (lf 3539307) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 9371954890327439704108) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901283135817486237712) (lf 1022435873004388378) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735119) (lf 7674638250666331865110) (lf 8523735119) (lf 8523735119))) (node (node (lf 4228128791) (lf 819749699107340332) (lf 4228128791) (lf 4228128791)) (node (lf 94905178124557991190806554) (lf 8265060181606887161914) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136904298930377) (lf 855787289937690684) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641238745) (lf 6936804522011184791584) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1597603) (lf 3326231) (lf 891817186132803646) (lf 1597603)) (node (lf 11879653543) (lf 136351119769646) (lf 11879653543) (lf 11879653543)) (node (lf 14161600707) (lf 1117019159478976596) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 7231799294908138962958) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 112711552835723) (lf 3457359) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221927) (lf 136353804124246) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698504331) (lf 1022401787338113038) (lf 14698504331) (lf 14698504331)) (node (lf 1117020816129196200) (lf 693635712783958036) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5838921751) (lf 3375485) (lf 5838921751) (lf 5838921751)) (node (lf 9002857885867424759956) (lf 1008901980485746734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 124805307940896) (lf 5839167571) (lf 5839167571)) (node (lf 111225344864161882050265136) (lf 7969930271034297679894) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10551960982613844508686) (lf 100064484524086) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 68723570860085) (lf 9371954898024021098554) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126020867820241098) (lf 138001460740158) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2056379) (lf 7674737335355692335136) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1368199) (lf 3375405) (lf 8560280156475442823248) (lf 1368199)) (node (lf 12550774955) (lf 102266795671606) (lf 12550774955) (lf 12550774955)) (node (lf 56630151028807) (lf 9372081014206750490710) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859779) (lf 6493974567954688507918) (lf 1859779) (lf 1859779))) (node (node (lf 927837190414786694) (lf 3277145) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3288719401) (lf 15301738596) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629901) (lf 1022408384810631188) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056431) (lf 891794096388620308) (lf 2056431) (lf 2056431))) (node (node (lf 5972893717) (lf 11678031918) (lf 5972893717) (lf 5972893717)) (node (lf 105015642841239) (lf 8264979113515059462196) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 1022413883576811558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859763) (lf 8560036932408750424090) (lf 1859763) (lf 1859763))) (node (node (lf 8338730055520019054755) (lf 123154362925152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228341815) (lf 1144026463994544204) (lf 4228341815) (lf 4228341815)) (node (lf 123709890977997) (lf 1022438076188426328) (lf 123709890977997) (lf 123709890977997)) (node (lf 140204511707326) (lf 7674692301558441803812) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1253509) (lf 3473719) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307602444) (lf 136351925076026) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 4899528773) (lf 1117018059967430756) (lf 4899528773) (lf 4899528773)) (node (lf 9003056068993060733092) (lf 7231916388498450808846) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14026940559) (lf 3359079) (lf 14026940559) (lf 14026940559)) (node (lf 3691405331) (lf 8264925065921484406828) (lf 3691405331) (lf 3691405331)) (node (lf 114912858300559) (lf 1022425977131155478) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501005) (lf 8559982887014198624278) (lf 8389501005) (lf 8389501005))) (node (node (lf 6107389979) (lf 15301910628) (lf 6107389979) (lf 6107389979)) (node (lf 136901614297269) (lf 9298194940028278063156) (lf 136901614297269) (lf 136901614297269)) (node (lf 118761685926038) (lf 1130512369932877872) (lf 118761685926038) (lf 118761685926038)) (node (lf 16980549861) (lf 972862188216320026) (lf 16980549861) (lf 16980549861))) (node (node (lf 8412490009117514285188) (lf 138547391594608) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866551) (lf 963883575726997582) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510338127) (lf 7231790286609372577804) (lf 6510338127) (lf 6510338127)) (node (lf 991345) (lf 8560136023695180660784) (lf 991345) (lf 991345))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 8560136028093227171896) (lf 1138821)) (node (lf 1384489) (lf 139649520484396) (lf 1384489) (lf 1384489)) (node (lf 3825606689) (lf 1026940568519524436) (lf 3825606689) (lf 3825606689)) (node (lf 6510338081) (lf 5682263785514463297550) (lf 6510338081) (lf 6510338081))) (node (node (lf 11476787339) (lf 3162439) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 14362001492) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 1022413881831981068) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 7969930266636251168782) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161240211) (lf 3482023) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447603) (lf 1144008871808729132) (lf 103916265447603) (lf 103916265447603)) (node (lf 114912858316945) (lf 1022407286104293408) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 8560081966206000955414) (lf 16040911055) (lf 16040911055))) (node (node (lf 6375858209) (lf 1035922481221517356) (lf 6375858209) (lf 6375858209)) (node (lf 103916399583387) (lf 927843785336537146) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867454570648) (lf 1022425979681292348) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905574121688) (lf 7674692299359418548256) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 303109) (lf 3424547) (lf 1044939574134685758) (lf 303109)) (node (lf 12416524453) (lf 102266661453876) (lf 12416524453) (lf 12416524453)) (node (lf 55531042086981) (lf 1144050653250650196) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013430876934635680) (lf 8117243010447808053262) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 7527046280383705464964) (lf 3342673) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105904783) (lf 126458467762266) (lf 105015105904783) (lf 105015105904783)) (node (lf 51132727140365) (lf 1022418280012775438) (lf 51132727140365) (lf 51132727140365)) (node (lf 892971) (lf 7231862348601457147924) (lf 892971) (lf 892971))) (node (node (lf 819738705199775878) (lf 3473789) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 65425170178103) (lf 8265123225404600696878) (lf 65425170178103) (lf 65425170178103)) (node (lf 14430134467) (lf 1022413883442593828) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 972859989193064470) (lf 958515) (lf 958515))) (node (node (lf 794657) (lf 112159112429644) (lf 794657) (lf 794657)) (node (lf 8389107757) (lf 9298276008120105762874) (lf 8389107757) (lf 8389107757)) (node (lf 1126020317460381850) (lf 1022435875822960708) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139104664395965) (lf 8117504229121800667168) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 204817) (lf 3408175) (lf 204817) (lf 204817)) (node (lf 12550758563) (lf 136351656640566) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821732469624815622) (lf 1026940569324912730) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 7231844330904412749838) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731791) (lf 3391835) (lf 2214731791) (lf 2214731791)) (node (lf 97318524526737) (lf 15435956326) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854109071898132620) (lf 1022424877485293588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859755) (lf 8560262109091584475156) (lf 1859755) (lf 1859755))) (node (node (lf 10268893333) (lf 12080701492) (lf 10268893333) (lf 10268893333)) (node (lf 855785096552530070) (lf 9298086853637220974644) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 52232775721031) (lf 1022421580158320678) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131109) (lf 792718203121172506) (lf 8121131109) (lf 8121131109))) (node (node (lf 55528894341157) (lf 1144037459715145824) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309039) (lf 981896876469731404) (lf 4228309039) (lf 4228309039)) (node (lf 1135030266232520908) (lf 1044959922884509788) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1040509) (lf 8560118003799113007142) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1384593) (lf 3440955) (lf 1384593) (lf 1384593)) (node (lf 103915460059301) (lf 13690896460) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436416069) (lf 9372063007504822370404) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798918) (lf 792711606051405838) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879587985) (lf 3506535) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 9371765739143089799212) (lf 12148170899) (lf 12148170899)) (node (lf 1071971074416656582) (lf 1044959918186889238) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 15906676941) (lf 7010483406417541988374) (lf 15906676941) (lf 15906676941))) (node (node (lf 120409073868939) (lf 1106032) (lf 120409073868939) (lf 120409073868939)) (node (lf 136901614280857) (lf 9372080995515052818484) (lf 136901614280857) (lf 136901614280857)) (node (lf 1777753) (lf 124806381682736) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 8560027928508030550048) (lf 8523800679) (lf 8523800679))) (node (node (lf 1368103) (lf 1144052852743716988) (lf 1368103) (lf 1368103)) (node (lf 1144019321196298414) (lf 963883577471844430) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6376087639) (lf 675616916227932172) (lf 6376087639) (lf 6376087639)) (node (lf 3162371) (lf 7305793455477668479024) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 7969885255928744820796) (lf 1138823)) (node (lf 7046766631) (lf 113261375242286) (lf 7046766631) (lf 7046766631)) (node (lf 11806195463340117327904) (lf 1144034160575987796) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 6510321745) (lf 7674512145478718750734) (lf 6510321745) (lf 6510321745))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 15435874388) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893214411) (lf 1022424876948422668) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 1044913185855619086) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801155093) (lf 3424627) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 9297996778346138517550) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556881) (lf 846764697520144416) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040714415) (lf 7969840199041750106134) (lf 16040714415) (lf 16040714415))) (node (node (lf 4228079631) (lf 1144008871808172037) (lf 4228079631) (lf 4228079631)) (node (lf 9224227824150620029082) (lf 963872582355566650) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 1022435875286089788) (lf 1794139) (lf 1794139)) (node (lf 136904768684216) (lf 7674701306558673305632) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1351813) (lf 3260709) (lf 8560226106682844512324) (lf 1351813)) (node (lf 15637881001) (lf 119858847760436) (lf 15637881001) (lf 15637881001)) (node (lf 97926681115943860034904068) (lf 9371927891819419615318) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1013430876934635680) (lf 6493947546356924235790) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 5301985295) (lf 3490133) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959783715651750) (lf 139652607492186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114897932) (lf 1022425976594284558) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 614443) (lf 7674638249566820237332) (lf 614443) (lf 614443))) (node (node (lf 963870385950048390) (lf 3383707) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407855654) (lf 9371954891426951331886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 981902380672499858) (lf 1022421580024102948) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 679987) (lf 6936696432321592819738) (lf 679987) (lf 679987))) (node (node (lf 15033704592) (lf 113258624057422) (lf 15033704592) (lf 15033704592)) (node (lf 139100906021037) (lf 8265069198701746569292) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057755) (lf 1022431477910601798) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054572732) (lf 972865486751203360) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 598041) (lf 3375413) (lf 598041) (lf 598041)) (node (lf 33538124898341) (lf 113262180548666) (lf 33538124898341) (lf 33538124898341)) (node (lf 118211393151171) (lf 9371972933313251541088) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076771388835266596) (lf 720654012013346830) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3288473613) (lf 3539291) (lf 3288473613) (lf 3288473613)) (node (lf 97318457409680) (lf 16643981424) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232238784583) (lf 124804502634516) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941613) (lf 6789095455934860443670) (lf 1941613) (lf 1941613))) (node (node (lf 10805780629) (lf 12483354682) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 963869283820683316) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 1022435873809694758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566549) (lf 855768597904474138) (lf 8389566549) (lf 8389566549))) (node (node (lf 99517413499043) (lf 125353251962980) (lf 99517413499043) (lf 99517413499043)) (node (lf 1040447) (lf 9298167931624653324364) (lf 1040447) (lf 1040447)) (node (lf 138553499295948) (lf 5682236762817187397644) (lf 138553499295948) (lf 138553499295948)) (node (lf 1040497) (lf 6936804530807277813808) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1646761) (lf 3350935) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 136353133035596) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047094345) (lf 9372063008604333998182) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777095) (lf 828740403070435342) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1204243) (lf 3260777) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 927836088755142700) (lf 12550824099) (lf 12550824099)) (node (lf 1071970524325265550) (lf 1022413882771505178) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 15906480301) (lf 8117288050842128351254) (lf 15906480301) (lf 15906480301))) (node (node (lf 119859250946186) (lf 16912449541) (lf 119859250946186) (lf 119859250946186)) (node (lf 9150418326558640242840) (lf 9371909859828724056118) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 103971162662587912732344344) (lf 1022420481854636088) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986667575) (lf 6936768493214165762080) (lf 7986667575) (lf 7986667575))) (node (node (lf 88858040197222780681601030) (lf 98967589650476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228358177) (lf 8265123242996786741326) (lf 4228358177) (lf 4228358177)) (node (lf 69825364418639) (lf 7674566187574735667212) (lf 69825364418639) (lf 69825364418639)) (node (lf 3416479) (lf 8560172052492199690288) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 8117504237917893689392) (lf 548869)) (node (lf 100617059360931) (lf 117659287601196) (lf 100617059360931) (lf 100617059360931)) (node (lf 516129) (lf 9371954909019137376334) (lf 516129) (lf 516129)) (node (lf 53332690051161) (lf 8117360102938608271372) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 2885787659) (lf 3490115) (lf 2885787659) (lf 2885787659)) (node (lf 130304812884109) (lf 119860592590926) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638012103) (lf 138001326563388) (lf 15638012103) (lf 15638012103)) (node (lf 1071983720075411622) (lf 7674701296663068655630) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403094675) (lf 3441003) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 9150566939844758159404) (lf 33538661834773) (lf 33538661834773)) (node (lf 62128917192781) (lf 1022424877887946778) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735143) (lf 7010555464011580047382) (lf 8523735143) (lf 8523735143))) (node (node (lf 4228128795) (lf 17046757502) (lf 4228128795) (lf 4228128795)) (node (lf 94905178124558541550665754) (lf 1144014369366868022) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622509721) (lf 1022438074040942648) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121032761) (lf 8117360113933724549152) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1597579) (lf 3162391) (lf 990895278423507004) (lf 1597579)) (node (lf 7046832169) (lf 125356003328046) (lf 7046832169) (lf 7046832169)) (node (lf 13624713411) (lf 1117018059967332436) (lf 13624713411) (lf 13624713411)) (node (lf 6510288929) (lf 6789077437138304417806) (lf 6510288929) (lf 6510288929))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 119861129461846) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698537163) (lf 1044959917515800588) (lf 14698537163) (lf 14698537163)) (node (lf 1117020816129425576) (lf 7674521155976508391444) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 98966046916740) (lf 3449251) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702591025301) (lf 8265069182209072152622) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008921229322158224) (lf 1022431475360464928) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7584161841) (lf 882787996645490710) (lf 7584161841) (lf 7584161841))) (node (node (lf 6375858199) (lf 98963563118597) (lf 6375858199) (lf 6375858199)) (node (lf 4094124077) (lf 9298140900131284402234) (lf 4094124077) (lf 4094124077)) (node (lf 104576584816600607743361050) (lf 1022424880303865918) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072827) (lf 7674728328156437577760) (lf 2072827) (lf 2072827)))) (node (node (node (lf 581639) (lf 3227943) (lf 8117540284307098763344) (lf 581639)) (node (lf 3959791659) (lf 136351522422836) (lf 3959791659) (lf 3959791659)) (node (lf 1026932878448541828) (lf 9371981935014948159574) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811043) (lf 8117261024846317568014) (lf 811043) (lf 811043))) (node (node (lf 783705509597364358) (lf 3178841) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1450033) (lf 138553498501216) (lf 1450033) (lf 1450033)) (node (lf 130306960662733) (lf 1022399588717477908) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941707) (lf 855765299369590804) (lf 1941707) (lf 1941707))) (node (node (lf 5972893719) (lf 3211649) (lf 5972893719) (lf 5972893719)) (node (lf 105015777091751) (lf 9297978767246163886132) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610181) (lf 1022438072698765348) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056419) (lf 8117288053041151606810) (lf 2056419) (lf 2056419))) (node (node (lf 11208532131) (lf 1135024762902249558) (lf 11208532131) (lf 11208532131)) (node (lf 1135011022429913260) (lf 1008918473160163404) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725987057749) (lf 1022438075651555408) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523604031) (lf 6936768495413189017636) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1384583) (lf 3359031) (lf 1384583) (lf 1384583)) (node (lf 90671650296583557193433100) (lf 125356808634426) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466157489772093574) (lf 9150621013826612281444) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074085041039229124) (lf 7674593210272011567118) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9731956877) (lf 3457381) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 139654889193596) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644900102929465414) (lf 846759199962005526) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501029) (lf 7674539171474529533974) (lf 8389501029) (lf 8389501029))) (node (node (lf 14564139161) (lf 15033475168) (lf 14564139161) (lf 14564139161)) (node (lf 66524279136297) (lf 9371954894725486215220) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441649815) (lf 1022421580829409328) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980582645) (lf 8117504225823265783834) (lf 16980582645) (lf 16980582645))) (node (node (lf 125906229469349) (lf 126452763590758) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309039) (lf 1144026463994773580) (lf 4228309039) (lf 4228309039)) (node (lf 53332690001999) (lf 7674485122781442850828) (lf 53332690001999) (lf 53332690001999)) (node (lf 1024113) (lf 7231970450385677025328) (lf 1024113) (lf 1024113))))) (node (node (node (node (lf 548875) (lf 3293449) (lf 8560280138883256778800) (lf 548875)) (node (lf 8486322021408760414342) (lf 11543642156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4094042145) (lf 1144027563506401358) (lf 4094042145) (lf 4094042145)) (node (lf 53332690018337) (lf 936825694615896076) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 11476770955) (lf 3260741) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 136353267253326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564335817) (lf 1022401787203895308) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642343) (lf 7969876223440722624526) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 9371972904725949218860) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553901350691461298454544) (lf 124804905287706) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523735087) (lf 7969786155846221561878) (lf 8523735087) (lf 8523735087))) (node (node (lf 6375612439) (lf 918828887084204037) (lf 6375612439) (lf 6375612439)) (node (lf 105016045559987) (lf 918836586081779770) (lf 105016045559987) (lf 105016045559987)) (node (lf 136904298930329) (lf 882808887701962812) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238713) (lf 7674674284960909033504) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 7969930293024530235454) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 138550143057966) (lf 12416524455) (lf 12416524455)) (node (lf 8338874188302428700867) (lf 136347495825492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 7305586271203111387150) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112711552868493) (lf 3490127) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155279) (lf 138552827412566) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679437) (lf 1022407284896333838) (lf 1679437) (lf 1679437)) (node (lf 1117020815994978472) (lf 6789122476433113088020) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 84023517546404981246148614) (lf 3391869) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 1135002771931168814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107603027) (lf 137999447474208) (lf 6107603027) (lf 6107603027)) (node (lf 1007733) (lf 8117504223624242528278) (lf 1007733) (lf 1007733))) (node (node (lf 1318945) (lf 1144014369366392839) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 1026922977138868282) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126020867820241050) (lf 1044959920871243838) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2072701) (lf 891800693458386976) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1630343) (lf 3440941) (lf 1044949469739335760) (lf 1630343)) (node (lf 11611234443) (lf 12214501430) (lf 11611234443) (lf 11611234443)) (node (lf 56630687948871) (lf 1008926170815397978) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859747) (lf 6789122473134578204686) (lf 1859747) (lf 1859747))) (node (node (lf 927837190347636870) (lf 3293529) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3288719377) (lf 136354743648356) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132676) (lf 1022413882368851988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958091) (lf 7969930269934786052116) (lf 1958091) (lf 1958091))) (node (node (lf 3825475609) (lf 11678048302) (lf 3825475609) (lf 3825475609)) (node (lf 100617327796375) (lf 9150503893848021368884) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726246480931749908) (lf 1022418281623388198) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1728691) (lf 6789194537325686030362) (lf 1728691) (lf 1728691))) (node (node (lf 1351717) (lf 1144037459110920197) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 963882477960216652) (lf 4228341807) (lf 4228341807)) (node (lf 139103322218715) (lf 124809066037336) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114808510) (lf 855774095462613028) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 1384581) (lf 3522871) (lf 1384581) (lf 1384581)) (node (lf 97318390292645) (lf 138550948364346) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416071) (lf 1135032458745348196) (lf 5436416071) (lf 5436416071)) (node (lf 9003074083391570215076) (lf 7305703364793423233038) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10805715085) (lf 3408231) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 9297942734051098345516) (lf 12282405043) (lf 12282405043)) (node (lf 131405666967751) (lf 1022431474689376278) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389500973) (lf 6493974572352735019030) (lf 8389500973) (lf 8389500973))) (node (node (lf 50031738707987) (lf 15435874309) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614297257) (lf 1135006070466281524) (lf 136901614297257) (lf 136901614297257)) (node (lf 972895731106496662) (lf 1022431476434206768) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980549813) (lf 1044919782925385754) (lf 16980549813) (lf 16980549813))) (node (node (lf 8412526037914533249156) (lf 139646903238768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551866543) (lf 113257214541902) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523620447) (lf 5682272791614206427148) (lf 8523620447) (lf 8523620447)) (node (lf 991329) (lf 7305766433879904206896) (lf 991329) (lf 991329))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 855785090578890808) (lf 1204357)) (node (lf 2751782949) (lf 98967723868206) (lf 2751782949) (lf 2751782949)) (node (lf 466993) (lf 119854284357716) (lf 466993) (lf 466993)) (node (lf 53332555800657) (lf 5903624714399380570126) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 13624270987) (lf 3211591) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994343) (lf 14630469716) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107537483) (lf 1022418279878557708) (lf 6107537483) (lf 6107537483)) (node (lf 108807751456828358694338600) (lf 8560226076996030562318) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7748434236364146507923) (lf 3506545) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 9372080991117006307372) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573321) (lf 1022413883174158368) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911023) (lf 828744801116946454) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127759) (lf 94565516541957) (lf 1812127759) (lf 1812127759)) (node (lf 105015911276699) (lf 9298086856935755857978) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117012018962432152) (lf 936852083230507068) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905574121656) (lf 846764697184600096) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 565253) (lf 3178789) (lf 7674737355146901635140) (lf 565253)) (node (lf 15637749925) (lf 112162266251316) (lf 15637749925) (lf 15637749925)) (node (lf 97926090784102505085681668) (lf 1144052852273938516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709823844512) (lf 675618015739559950) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 918828891447050372) (lf 3375445) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015105872015) (lf 14630649946) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132458639373) (lf 846754801915494414) (lf 51132458639373) (lf 51132458639373)) (node (lf 909355) (lf 7674584206371291693076) (lf 909355) (lf 909355))) (node (node (lf 963853893275631750) (lf 3506557) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772698647) (lf 981880383795314734) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 1022418281489170468) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 1044917583902130198) (lf 974899) (lf 974899))) (node (node (lf 10805772432) (lf 1135019265209892940) (lf 10805772432) (lf 10805772432)) (node (lf 68723570810925) (lf 9372062984415078187066) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 1022438074846249028) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 936836689732173856) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 335889) (lf 3440943) (lf 335889) (lf 335889)) (node (lf 12550758539) (lf 138550679928886) (lf 12550758539) (lf 12550758539)) (node (lf 98531217821735768226848774) (lf 1135026961187209306) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 64328208785445) (lf 7674566188674247294990) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 3288473615) (lf 3440987) (lf 3288473615) (lf 3288473615)) (node (lf 797232803100295312) (lf 136354877866086) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8707854107422429315212) (lf 1022425976996937748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056395) (lf 8560280123490093989908) (lf 2056395) (lf 2056395))) (node (node (lf 10805780631) (lf 12214902838) (lf 10805780631) (lf 10805780631)) (node (lf 828762948696850582) (lf 1026919677798547508) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 52232775720983) (lf 1022424878693253158) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131093) (lf 8560081968405024210970) (lf 8121131093) (lf 8121131093))) (node (node (lf 88253503491431971867082756) (lf 1035953267547095140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516151) (lf 9298140910026889052236) (lf 516151) (lf 516151)) (node (lf 123160135155916) (lf 127558583386206) (lf 123160135155916) (lf 123160135155916)) (node (lf 8523817073) (lf 8560136018197622521894) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1646737) (lf 3473723) (lf 1646737) (lf 1646737)) (node (lf 103915728511141) (lf 119860458373196) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973286981) (lf 9372081021903331885156) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798886) (lf 8560081961807954444302) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027071633) (lf 3539303) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 8264979109117012951084) (lf 12550856883) (lf 12550856883)) (node (lf 936862535504150670) (lf 1130491477735243802) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 15906676909) (lf 7231844335302459260950) (lf 15906676909) (lf 15906676909))) (node (node (lf 102264984453258) (lf 16643981317) (lf 102264984453258) (lf 102264984453258)) (node (lf 833265998702641304) (lf 9298077847537477845046) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332287348821) (lf 138000521216048) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 6789149504627947126816) (lf 8523800663) (lf 8523800663))) (node (node (lf 30239321546787) (lf 1144052852273938439) (lf 30239321546787) (lf 30239321546787)) (node (lf 139650796044470) (lf 9150548944137946316878) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825364451407) (lf 693631314737446924) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195139) (lf 7674728336952530599984) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 8117459208518689669180) (lf 1204359)) (node (lf 3288670245) (lf 11677630510) (lf 3288670245) (lf 3288670245)) (node (lf 1597507) (lf 123152819290196) (lf 1597507) (lf 1597507)) (node (lf 53332555735073) (lf 666610816484802574) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1155085) (lf 3342663) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 917588) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980291) (lf 1022425976460066828) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915945) (lf 5682272796012252938260) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10182836929063844724740) (lf 3506547) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 9371783754641110941742) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008921229322191048) (lf 1022420480244023328) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1144045712428351662) (lf 846759199626461206) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6375563279) (lf 95666438012974) (lf 6375563279) (lf 6375563279)) (node (lf 9224218816401005428890) (lf 9298122885732774887482) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52233044189211) (lf 990895278759051324) (lf 52233044189211) (lf 52233044189211)) (node (lf 1024123) (lf 7969849211738563002400) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1613957) (lf 3309861) (lf 8560262135479863541828) (lf 1613957)) (node (lf 8560118009301034123428) (lf 123157382692916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125907840311491) (lf 1008923971792142422) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 6789095451536813932558) (lf 1859683) (lf 1859683))) (node (node (lf 81605370723237347941498886) (lf 3408215) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 125359358771296) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301387) (lf 1022431474152505358) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176133264657432618) (lf 792714904586289172) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 9298194936729743179822) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972369477) (lf 1022424878559035428) (lf 48933972369477) (lf 48933972369477)) (node (lf 111830139851395718072385586) (lf 7010483408616565243930) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 123156108083344) (lf 113258758275150) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100905971885) (lf 927853680941187148) (lf 139100905971885) (lf 139100905971885)) (node (lf 51133398294605) (lf 1022435875957178438) (lf 51133398294605) (lf 51133398294605)) (node (lf 1139548160517701820) (lf 990879885260718112) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 598057) (lf 3424565) (lf 598057) (lf 598057)) (node (lf 33538124898317) (lf 12482936890) (lf 33538124898317) (lf 33538124898317)) (node (lf 127008023109831) (lf 9371981940512506298464) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132901) (lf 8560009904213916385294) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5435957261) (lf 3318163) (lf 5435957261) (lf 5435957261)) (node (lf 97318457376912) (lf 16912449648) (lf 97318457376912) (lf 97318457376912)) (node (lf 44535523106831) (lf 1044959918052671508) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 6936669408524805292054) (lf 7584194661) (lf 7584194661))) (node (node (lf 12416393365) (lf 13690830853) (lf 12416393365) (lf 12416393365)) (node (lf 3825655861) (lf 9298122882434240004148) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 1044959919260631078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566517) (lf 7674728324857902694426) (lf 8389566517) (lf 8389566517))) (node (node (lf 125905692565667) (lf 1135032459349426276) (lf 125905692565667) (lf 125905692565667)) (node (lf 34638576148527) (lf 9371954907919625748556) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 5903597691702104670220) (lf 53332690034775) (lf 53332690034775)) (node (lf 1040481) (lf 7010591507102250238000) (lf 1040481) (lf 1040481)))) (node (node (node (lf 7379454317793767374980) (lf 3440961) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 138552156323916) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047159881) (lf 9372081023002843512934) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777063) (lf 7674692289463813898254) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1543675923) (lf 3309929) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 1144008871808499756) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 846761398985261082) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 720658410059857942) (lf 1957999) (lf 1957999))) (node (node (lf 981886983751221386) (lf 16912523388) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1116994424628641944) (lf 9371954895824997842998) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 103972048137830297584074776) (lf 1022421581366280248) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 113039213253971785714155574) (lf 7010555469509138186272) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 88859811084653856798556166) (lf 100067101294636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228325425) (lf 981897975981359182) (lf 4228325425) (lf 4228325425)) (node (lf 6376054863) (lf 720652912501719052) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 7674737344151785357360) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 936845485825196080) (lf 90119)) (node (lf 127005875364007) (lf 119858310889516) (lf 127005875364007) (lf 127005875364007)) (node (lf 4094107697) (lf 1026933972255146062) (lf 4094107697) (lf 4094107697)) (node (lf 6510338141) (lf 8560081960708442816524) (lf 6510338141) (lf 6510338141))) (node (node (lf 1812062219) (lf 3178821) (lf 1812062219) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 123159127523406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399365) (lf 1022395190134030348) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 855762000834707470) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3457387) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 1008900882047959084) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843418129) (lf 1022425977399590938) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927759) (lf 7231916392896497319958) (lf 7449927759) (lf 7449927759))) (node (node (lf 6375612443) (lf 783720902088310828) (lf 6375612443) (lf 6375612443)) (node (lf 94905178124558541550600218) (lf 9372080996614564446262) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136903762043081) (lf 124806918553656) (lf 136903762043081) (lf 136903762043081)) (node (lf 8120901689) (lf 792721501656055840) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1335443) (lf 3211543) (lf 1044938474623057980) (lf 1335443)) (node (lf 7046897705) (lf 126455514972206) (lf 7046897705) (lf 7046897705)) (node (lf 14161584323) (lf 1135032458745249876) (lf 14161584323) (lf 14161584323)) (node (lf 6510223393) (lf 6936651389728249266190) (lf 6510223393) (lf 6510223393))) (node (node (lf 9887797121270329483268) (lf 3539277) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015240155303) (lf 123159664394326) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893197963) (lf 1022398488803180558) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 675621314274443284) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 98966248267908) (lf 3187075) (lf 98966248267908) (lf 98966248267908)) (node (lf 103915996881045) (lf 927837188266770478) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008921229187940496) (lf 1022435873407041568) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 62129454063665) (lf 891795195900248086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6375858191) (lf 98964972896308) (lf 6375858191) (lf 6375858191)) (node (lf 8389107771) (lf 1008908578629353530) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825607806998102042) (lf 1022431477373730878) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089211) (lf 882793494203629600) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1171591) (lf 3309863) (lf 972891875030270032) (lf 1171591)) (node (lf 3959808043) (lf 138550545711156) (lf 3959808043) (lf 3959808043)) (node (lf 1026932878649892996) (lf 1135024762163953750) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876195) (lf 693632414249074702) (lf 1876195) (lf 1876195))) (node (node (lf 927820697673220230) (lf 3211609) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288719405) (lf 139653010145376) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301325) (lf 1022405086275698708) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 8560172037099036901396) (lf 1941675) (lf 1941675))) (node (node (lf 2214797333) (lf 11543085061) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091735) (lf 7527109350565335220276) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972254741) (lf 124805576376356) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 720660609083113498) (lf 2056403) (lf 2056403))) (node (node (lf 11476967587) (lf 1144031961552699399) (lf 11476967587) (lf 11476967587)) (node (lf 138551150149804) (lf 112157702914124) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725987057741) (lf 124808529166416) (lf 68725987057741) (lf 68725987057741)) (node (lf 115457101795695841518534718) (lf 7305739405685070168100) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1646727) (lf 3408183) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 126456320278586) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466157489704943750) (lf 9298194966416557129828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229092) (lf 6789194530728616263694) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10805715087) (lf 3506533) (lf 10805715087) (lf 10805715087)) (node (lf 3557187619) (lf 7600842279266732589100) (lf 3557187619) (lf 3557187619)) (node (lf 100949364644900102929465358) (lf 1022420479572934678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315693645) (lf 8117261029244364079126) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269787) (lf 15033491552) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 9150611980239078457396) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 1022424879364341808) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 936833391197290522) (lf 16712114405) (lf 16712114405))) (node (node (lf 125906229502117) (lf 1144040757645852679) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 9372062994310682837068) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 7969633027961332547596) (lf 6510338135) (lf 6510338135)) (node (lf 1024097) (lf 8117414165925346115632) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 548883) (lf 3326217) (lf 1044931877553291312) (lf 548883)) (node (lf 8486322024707362447494) (lf 136350985551916) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 499761) (lf 117655261069396) (lf 499761) (lf 499761)) (node (lf 6510338129) (lf 8560226075896518934540) (lf 6510338129) (lf 6510338129))) (node (node (lf 13624254603) (lf 3293509) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 138552290541646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638077641) (lf 1022407284762116108) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 882783598598979598) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161207443) (lf 3441009) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 9371981911925203976236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 101553901350691461164236816) (lf 137999044821018) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449731119) (lf 8117360108436166410262) (lf 7449731119) (lf 7449731119))) (node (node (lf 4228128783) (lf 981879282806915077) (lf 4228128783) (lf 4228128783)) (node (lf 105016045559963) (lf 9371864826031473524794) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454570696) (lf 1022424880169648188) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641107641) (lf 828750298675085344) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 106501) (lf 3522847) (lf 936853182406590526) (lf 106501)) (node (lf 15637749927) (lf 139649654702126) (lf 15637749927) (lf 15637749927)) (node (lf 1613893) (lf 138546787516500) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 7674521152677973508110) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 774698310208405636) (lf 3211601) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131404458762415) (lf 139652339056726) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132727140421) (lf 1022408384407977998) (lf 51132727140421) (lf 51132727140421)) (node (lf 893027) (lf 720657310548230164) (lf 893027) (lf 893027))) (node (node (lf 118207768879251) (lf 3416479) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 963865985285799982) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107619411) (lf 1044959918857977888) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 936831192174034966) (lf 958563) (lf 958563))) (node (node (lf 270361) (lf 102262098051077) (lf 270361) (lf 270361)) (node (lf 4094074925) (lf 1135009369001164858) (lf 4094074925) (lf 4094074925)) (node (lf 1126020867820175514) (lf 1022425980218163268) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8389369917) (lf 8560181050895361425440) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 204807) (lf 3457325) (lf 990910671586295896) (lf 204807)) (node (lf 11745452195) (lf 123157516910646) (lf 11745452195) (lf 11745452195)) (node (lf 98530627489893313900199942) (lf 9298167939321234718810) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 6936696425724523053070) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3342681) (lf 1187857) (lf 1187857)) (node (lf 7583703087) (lf 138553766936676) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 846758100450377748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958059) (lf 936830092662407188) (lf 1958059) (lf 1958059))) (node (node (lf 5972959257) (lf 12080021509) (lf 5972959257) (lf 5972959257)) (node (lf 105015642742935) (lf 9298077846437966217268) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 846767996055027750) (lf 1761367) (lf 1761367)) (node (lf 1126034062429536434) (lf 7674638252865355120666) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 55528357437477) (lf 1144037459580928096) (lf 55528357437477) (lf 55528357437477)) (node (lf 516155) (lf 9371909871923351961676) (lf 516155) (lf 516155)) (node (lf 139103053766861) (lf 1044959922616074328) (lf 139103053766861) (lf 139103053766861)) (node (lf 140204511707326) (lf 6789194543922755797030) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1646725) (lf 3359035) (lf 1646725) (lf 1646725)) (node (lf 103915728511147) (lf 139650460008506) (lf 103915728511147) (lf 103915728511147)) (node (lf 5973286983) (lf 1144039658134306916) (lf 5973286983) (lf 5973286983)) (node (lf 65427989127207) (lf 7674638246268285353998) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11879456909) (lf 3424615) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 9371729710346070769708) (lf 12550840499) (lf 12550840499)) (node (lf 114912858267791) (lf 1022438071759241238) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315497005) (lf 6789122477532624715798) (lf 7315497005) (lf 7315497005))) (node (node (lf 50031738707979) (lf 917509) (lf 50031738707979) (lf 50031738707979)) (node (lf 136901614297241) (lf 1144013269855240244) (lf 136901614297241) (lf 136901614297241)) (node (lf 118761685827734) (lf 1022435874480783408) (lf 118761685827734) (lf 118761685827734)) (node (lf 16443547829) (lf 6493992592248802672672) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412526040113556504708) (lf 139647037456496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551833775) (lf 1135020364117213262) (lf 140200551833775) (lf 140200551833775)) (node (lf 52232909938767) (lf 5903633720499123699724) (lf 52232909938767) (lf 52232909938767)) (node (lf 925793) (lf 855780692532379696) (lf 925793) (lf 925793))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 936849883871707192) (lf 1335429)) (node (lf 3288670247) (lf 102266258800686) (lf 3288670247) (lf 3288670247)) (node (lf 466977) (lf 1117012562409111636) (lf 466977) (lf 466977)) (node (lf 6510321753) (lf 6493920524759159963662) (lf 6510321753) (lf 6510321753))) (node (node (lf 11476885643) (lf 3227975) (lf 11476885643) (lf 11476885643)) (node (lf 26941189316623) (lf 15033172052) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107553867) (lf 846753702403866636) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205353373736) (lf 972855591146553358) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 9297969756748374245422) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085573265) (lf 1130500274231050272) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718415) (lf 7305757412386998288406) (lf 17114718415) (lf 17114718415))) (node (node (lf 4228079639) (lf 94566926385196) (lf 4228079639) (lf 4228079639)) (node (lf 105015911211163) (lf 9371873833230728282170) (lf 105015911211163) (lf 105015911211163)) (node (lf 9150593986187843141784) (lf 1022431477239513148) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905573990584) (lf 8560136014899087638560) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 1155205) (lf 3195173) (lf 891820484667686980) (lf 1155205)) (node (lf 12416589993) (lf 113261777895476) (lf 12416589993) (lf 12416589993)) (node (lf 97926681079912863791333380) (lf 8265123247394833252438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709823778976) (lf 8559964868217642598414) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 918828891648401540) (lf 3424597) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131404458745999) (lf 136354072559706) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947140) (lf 1022421578547707918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811051) (lf 7674593213570546450452) (lf 811051) (lf 811051))) (node (node (lf 7896026202252887867526) (lf 3539325) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65425170161703) (lf 9298140893534214635566) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569923) (lf 846766896543399972) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 6493974574551758274586) (lf 811091) (lf 811091))) (node (node (lf 123156108083344) (lf 1144026463994478597) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916399665325) (lf 9372080998813587701818) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555817045) (lf 124807723860036) (lf 53332555817045) (lf 53332555817045)) (node (lf 1139548161054703836) (lf 8560226086891635212320) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 598033) (lf 3457327) (lf 598033) (lf 598033)) (node (lf 1417261) (lf 139650191573046) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 1144034160576168026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076773038304280644) (lf 7969714093854136991758) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5435957263) (lf 3473755) (lf 5435957263) (lf 5435957263)) (node (lf 97318457409704) (lf 138553901154406) (lf 97318457409704) (lf 97318457409704)) (node (lf 8707854109071898083468) (lf 1022431474555158548) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1663147) (lf 5903651740395191353366) (lf 1663147) (lf 1663147))) (node (node (lf 12416393367) (lf 12214919222) (lf 12416393367) (lf 12416393367)) (node (lf 855785096552431766) (lf 1116991671688134708) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 48934106488855) (lf 1022425978204897318) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131061) (lf 7674692296060883664922) (lf 8121131061) (lf 8121131061))) (node (node (lf 88255274378863047984037892) (lf 1035953267681312868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 9371927886321861476428) (lf 8523341879) (lf 8523341879)) (node (lf 138553499295962) (lf 5460875833932270125068) (lf 138553499295962) (lf 138553499295962)) (node (lf 1040505) (lf 855775194974240806) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1384601) (lf 3506491) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 123158993305676) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028805) (lf 1135033558256975974) (lf 7047028805) (lf 7047028805)) (node (lf 108202919607636519910162470) (lf 6936804512115580141582) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 14027202705) (lf 3178857) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 918828889500385324) (lf 12282388643) (lf 12282388643)) (node (lf 1071971074416656526) (lf 1022407285701640218) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16980484301) (lf 7674566193072293806102) (lf 16980484301) (lf 16980484301))) (node (node (lf 119857170497674) (lf 16644087928) (lf 119857170497674) (lf 119857170497674)) (node (lf 1116994424628740264) (lf 9371864823832450269238) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 66526426882133) (lf 1044959919931719728) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 8560036935707285307424) (lf 7986798679) (lf 7986798679))) (node (node (lf 56628540153895) (lf 1144052852877934716) (lf 56628540153895) (lf 56628540153895)) (node (lf 139650796044462) (lf 9298122896727891165262) (lf 139650796044462) (lf 139650796044462)) (node (lf 6376087631) (lf 6493974566855176880140) (lf 6376087631) (lf 6376087631)) (node (lf 3227907) (lf 8117450194722365145136) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3227925) (lf 891816086621175868) (lf 1335431)) (node (lf 3825541157) (lf 117659421818926) (lf 3825541157) (lf 3825541157)) (node (lf 4765294659) (lf 1135030259721961556) (lf 4765294659) (lf 4765294659)) (node (lf 6510321697) (lf 5682272792713718054926) (lf 6510321697) (lf 6510321697))) (node (node (lf 42334217707533) (lf 3375437) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122137102) (lf 16643981396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698520779) (lf 1022431474018287628) (lf 14698520779) (lf 14698520779)) (node (lf 136904835899593) (lf 5903633724897170210836) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10182981044251920580612) (lf 3539315) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916265447573) (lf 7600977388355065577518) (lf 103916265447573) (lf 103916265447573)) (node (lf 8265082710607389065360) (lf 1130507970812559392) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584211049) (lf 7674701301061115166742) (lf 7584211049) (lf 7584211049))) (node (node (lf 6375858203) (lf 1135002772535476270) (lf 6375858203) (lf 6375858203)) (node (lf 9224227823600260169882) (lf 9371909862027747311674) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961290) (lf 103360737558588) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1040507) (lf 8117423164328507850784) (lf 1040507) (lf 1040507)))) (node (node (node (lf 122887) (lf 3326245) (lf 990899676470018116) (lf 122887)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (node (lf 918844288368394372) (lf 9371954913417183887446) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827491) (lf 7010456380421731205134) (lf 827491) (lf 827491))) (node (node (lf 96216999387275) (lf 3424599) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 126458870415456) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793849485) (lf 1022435872199081998) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958125) (lf 8560081965106489327636) (lf 1958125) (lf 1958125))) (node (node (lf 1677910037) (lf 3473791) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 1135002771931398190) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 46734814781461) (lf 1022425978070679588) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 7231844337501482516506) (lf 2007267) (lf 2007267))) (node (node (lf 123156108083344) (lf 1135020364721520718) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916332548268) (lf 9150512914241415659596) (lf 103916332548268) (lf 103916332548268)) (node (lf 68725718605909) (lf 124807858077766) (lf 68725718605909) (lf 68725718605909)) (node (lf 9335178535360133824700) (lf 1044923081460269088) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 79791760605869320014184452) (lf 3473717) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 117660227125306) (lf 26941055082509) (lf 26941055082509)) (node (lf 7896134315035445444742) (lf 1135030259722092640) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644005) (lf 6493992582353198022670) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 3288604689) (lf 3514795) (lf 3288604689) (lf 3288604689)) (node (lf 97318323159184) (lf 17046683760) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232238784527) (lf 1022407285433204758) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389533805) (lf 7010456384819777716246) (lf 8389533805) (lf 8389533805))) (node (node (lf 14563877013) (lf 13825515598) (lf 14563877013) (lf 14563877013)) (node (lf 31339772813353) (lf 9298140896832749518900) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038389123694614) (lf 1022418282294476848) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852564565) (lf 882790195668746266) (lf 7852564565) (lf 7852564565))) (node (node (lf 125906229436579) (lf 1144039658134208517) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341807) (lf 9371972922318135263308) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034767) (lf 6493893502061884063756) (lf 53332690034767) (lf 53332690034767)) (node (lf 8389599345) (lf 8117396151526836600880) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1138699) (lf 3473729) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 139651667968076) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512069) (lf 1144050653250650224) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 8117414147233648443406) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812111379) (lf 3342697) (lf 1812111379) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 963864885774172204) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412365) (lf 1022420479841370138) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211047) (lf 8560009908611962896406) (lf 7584211047) (lf 7584211047))) (node (node (lf 981886983751221386) (lf 16912539772) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1116994424494424216) (lf 8486529194683838267446) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103972048137830297449857048) (lf 1022424879901212728) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2039929) (lf 7231916398394055458848) (lf 2039929) (lf 2039929))) (node (node (lf 88859811120682653817520134) (lf 102266124582956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516153) (lf 9298140911126400680014) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 8560009903114404757516) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 891809489551409200) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p27380 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199c3ca82332279454637481d304cd451e8a3804d0add453e32686d303da0a2a7efcfdf082e3e128a6c41508323e3a765c36f1d9519963b390690cc9452e2b591498e821e5a8a3c56f0ad610ac230514582c606fa889c58b2225450e4378a7ca28305640ab8796a27f1d0c89ec7930f2a05941ba4f3f8b1a18e2765c36d00f938767678e1d09ba3b2a77dce87205e13748154ef58092012c1ac4e539ca63bd40ca8f3e9cb33d1477d81951cb144ee00d801d02ed21be55085bd1571200e401886ea2731d042b18796a26f18fc470885b0cb20c3c343835b0f2944d642f884f9226213a82bc49720ad44ce2268dbe89c31c243bc81f909c142e612390b8a0bf091c82f513184de1b62897c52f0be21682455c913115544462a39110a25b074c896512783a6449a42ac76910a944b6374863f0ec20ebc171835d0cb244ae18788e591ca244c42f5129848a0e9485c51278ec218fc37482c704820ebc32c8267224b238c492884ca247215c43a507da0fa1cf242ac03900760bb4891429f8e121de40fc8855053d448e1b5832ca24308546ae4c1f983e017a88fc05f183e029a88ec06900da0b5288dc6cf0515446648988e490132484404805e93c714344f1805ea1ff017c87f81d4a22f238c4928930a22b055c03e42a7854e082a412c9271049444e2c6807ca21305848844919925e246439e5111989e047c887c8c7103b24a440e4c4f88ea15fa60fc811100d2f162dd8bc4982330442e48bd0978b17042df8bc497ab2f546278bdb0b7a307a627c5b70b722f225eacc4f17aa170c60c50f782b204ca5a2c2e505d22d12434c92510d130e63b0891b924a246c39e4bff97fe43dc61c4bff8be217ec5ff510d8eee156c85e8672915f22bc408c9291021442e0b1910981e601f2883c48d0f25441607a807ca2071e4431c510182ca1e5287fc837100d43f618f83c093c7278c40448c99192278e49088b09073248441c49e193c2278c03e50fb81d601f20bdc16500f905e60bd802102f143e62c1856aa1ef17d45fb50f5870e43c42d350f386b20d440858157026943c643c888311b51f2e3d387110f950cfe3bd833e917f249445f48ad91be22b2877c0f700f943b6441887891e3244c47850bb8d7a42ec43a44bb8c7e238444f865b04c612ea875d075125542e63d183cb217143a629785dd0b3d439e1e79054a1bb1eac86e50e591de1b62860c6412181438e07480c6a1c31b443a485b0867f04ac19f50df889a19ca86ec3990e861ee286dc23706fd431e245807c9017202c02f48039006212a483c9070d7924b62e687bb0e8216aa17ec7ab0e9a0bec17e90c70b651fee3fd892ca1b3431436c4e998f560fb474c48d192762342839c7ab02e612ac83987ab04aa05cc1ce50d780ea01e40db50d588ba06ea74cc7190f9d164e05d8e988b1f042c09d42db8b1e01e42c942d785b601cc16b44a7894e128c01646798c8219e2869c3ef0f95434611782290ccd433e324864d0415240640189010d79240e35e829b120624bc42948d98d7a24ac49d89008fff1ffc46c50cd925e234a865c4ab218d432604c8171218f12a401650c58942127401645238a46234a835c02902ed19d6344867491df192c326802c9147244c45148718ba241aa42cc52d0b7a167a3fec251057d1386320887110ea1fec3fe885311da241c150867909c21af2400c80110b1101e203833a90ab19d442a892511dd430e123829a86f30de435e50c1889a19e285fc16b1e8d42f64788913118142ee4898906a1730ba41c150b78e521c8c80750b591a224ec49548579226215a859c0cd0196008403881349017243440550b185f21d3c08783528cfb108c23042ab809619f4155820aa15f00ec11481c503d942b61a38374a15703cc0df40af806e09ec05750a98a6216b2083c109020e1d3a853c2ef073142961768352a14700e43b48126a1431d342b4509f8072057403e4fab838a07aa7d2c22b04520a227d1cfa308da11ac7d24fa39f5611cc7d1509da13a3ebc2358fa8a13b11c423b8fa2a137126c36c5099809608b403e509787e21c641fa509582c206d2849c04d090a01f27dbc7250e523eda848c27b05bd423e324908d8f4e1d3a845c281112542261be83750ed20cba843c31d06e942161c78174a10703b40da4893806e02ba41bc929106d001e1148006801b05840de4007809607141064001801a001c000805f089e2014398c92711251ac628c807c8b471e74437887710061ffc49588d90b42168c39886b10f6106ae1ef80bb035542063d286f10ed61ee283fc48f00f91abe35787b11256200c437891707061adc39e46af8d5e1acc39e838320fb246c4928872a0f7040c09250638f52418a83cc0710b21242645286bd0ffe24222bac52b0aea156a83bc71b09f541d649d886e8a471fec49e451d8a3a01d429150738e9a16ca829d0530b6541c622d802ca0bb18fc3b086e920b941be177832ea0db191c332506b8dee1ef2440c801110141a62448792a0cf05ac1c541a9825606a2832c7a90a62418e25285aaa0b71ea482d5061925e21c282fc2e5070541760e9865aa0b7129482cc5310b650de6497890286ef0de403b8376a0af1e8429685bf0b3d41563d0816b070d24e649d8938a0a714dc29c802c8377192438a82070d0906e60dc807103751a96038807705bd1a8e351807b0d49) (q (ReplayFast.packedGroup 6 0x234449511f893e447a8ddc45d09e546e63a791b7884e10fa8dac71122bd46ce3b1891aa363220c45851af8d0e1e4a8d6c1c903d146ae07582bea35310cc2a584b71173228c45c51a78ba245ca8d2c7110d0a1a0411786ac8d37162c34d8792a34708bc10451a1886a21ec02f519f8de21dac3db519d890612143c946658d3e19928bac6f122e9466e21990dea333024406251978eca44242488796a32b0ee41f85193a3161e4a8c8c10b231f055c099518da15a00a4230518b84761a9a8c4c23b0d5523ce0f386a6918708dc1ba48ad892e14bc47688f3219a22b446185a709d206542af51878ab622fc46a518582ba048a8c1c251073121e61f188790d6946060e98942a2ff024406650678dce419a86fc5bd21be21628bec1e7065145ee49e90cd10b142d685a87b0a2f3009406251778ed20caa412c12d104a1fe28bac76b20d9421e03b85890f36421c3cb51738dee1eda8b8c091018d45be36287b6a2db1c643e7516b8e32457a8b4c65722cf152c45d88e6a2cb17543db51638dee173c3db5161894a17342d5515d81d6032a8a7c8ab11ad44de37b87b8a25f12542cf511f8b9616aa886c6cd22bd44263b28794a1eb08e435350f38a5a43a624b859ea1bf152c45b88d4a1a711840148132a167042c09950ad8ade15a429a8132a12314c42d550878ece1a9a833c4330cad0e2e123838a915322a445f855aa0bf03a406544f58d9a13d2829c71722bd3bd63f987f890b3125442c49438ec244da49dc04522b924be017911e925b1e8c87a44bb8dd212ea357c79d0d5d025602380949253191c8a749278c824432492cef521e5248e3d490528ccb191c332429f8c820a7a490c77721bd247e3d4892c923b1e8c83349178f4e434a489c7a320bd0a9e02582a6922308dc884490d8f3e44ba485c7a121d1241e0ab90ac920b012485948598f42216247fc233210d23ee045908491d703bc84846778c8219da1c3c7a3070d195e31f8656823b00c408e46738c8219ca0ebc03303ad076601981d883ab00cc0ea4437806a10da21ac035086910e601a8438814b00bc05240a1805e0282051c02f0145029e01780a6825b010409640bd807e02f20fec04303f907fe02181fe83f7010c0fd42038086080a21dc035087508060218200823f00c408f4451808a1142229c04508a5113e022844e88af011422b4455808a1152418c93b1061203649d880c91bf24ec475486592762192446c90d111920ee486883a9133243447d4897921a22623fbc9210fed222e490888a908b2484422481f9242207a441c921112d21b6441886c90c7220c431485191062142417c883105d108646f84209187237c46148bb91be22ea452c8df114923f6489890691c7244c48841c3924a070a42ec92510b922de49288b691232494471487b90f6224246ec87b11fd233e43d88ce916721ec459489d90f622723bec8dd0ef9222646e88fc908f2374423483d91ba20f23fac9290fe9221649488888fe7249c3f94841924e21023bec9230ef91cf648f873c9067247439e4831922e1cf235ec90b0d79203e48286bc8843221421041c39066070a406c8310385017e407805e900f203402f4805900e017a3fcc80500bd00463fc80108fef1fdc00847f58fea0042469c4330dce1d7c25c809d051e073432d487990f2220c4a187c68ceb1bfc32086748d6b17e41f1816b070a1cec3cf83870d761cd435a87c7127a24bc46985a687071e8c1c1438b8f460e2a1c2c7a307090e263d183888f631e743d847c78f3e1f1a2d3c7a10b4d167e3d0859e8b431e842d045a58f42169232cc63f0cb1196e31f865a885301342145155808e455287bc04921ed438e02390e2855708ac15540af81de02ba868c64721a119f6026867c8b1f01242c748718f4a21c282cc7a920b142a63d490a8a14f1eac8534fab84523eaa104c04b0411082e025820a841b012c106421180960842231c04d08c5119e026846688c30134230445f809a117a232c04d08c91f363d387cc8f9f1e9c3e7420f8096083a0f5c03b03d516be3d485ae8b5b1ea42d6439f8f560e7a2d9c7a90b6516ae3d485aa8b631ea42d847bb8f4a1eea05ac037016902c601b80b0839719340e5442d8c9610b2092c0390249048601c81208193011c06440cd808e0332342c6490d0941ee01c907a826b012409a4137809204da09dc049027504e602481388197011c06540c5808e0312063c047018d02ce01b80b2816f00dc05b41238072048a099c0490265049e01c81268ccf191c333466b8c8e19aa341c6490d051a06324868083d300ec0f441f1807607c20f6c03b03d907be01d81ee888300f4220443f807a10fa222c03d0889110e01e8442888f00f422343998f560e621cdc7ab07350e763d5839c8cd3191c334466d8c8e19b23dfc7a50f7d1ef63d287bc8f731e943dc47b78f4a1eda8acc04722b143863d490e0a19f012c86745a382d6168c82a47c98d861afc3e447f38fe600428afc7a70f91457623689e2812b031404980950db13c0609581f91e01456e8ad8aed859e0b44576515b967e0b1c588442b88c6192c215874ea25b1b4c12a82530e9e4446299853500593f1e0a5803522213e2e7e38f8b082a3dea7e3c41708323f6a7e0c35d225a074c7e386711f81456607584eb22a910a62148460a2af1cfc3c95155812a031a8a9c7670c8e) (ReplayFast.packedGroup 6 0x1c7e16882668d3f0bd41cc425b9452096c32bc7eb1455096e3d2872d234e286450e87330b6a173451087a10a5a125412d87b90742195c2178433144a1a7c836866d0b3e28a43438699039a235c46a87ff0dc2289c42788e310ba190437f88fd0e3e285c12289f9077a28541728833061e1ddc1ad8a1f0b061e5a38fc6e1074248b44fc82d104d612c43954657a34e286432b86e11451195e514825b0f72469c50c87330b9a288424a8a1d0a5a16d43d287210cae289434f859f11ae228c38f469f8e5e287c2c1869f0bf228ba47fd1b7087e108c2b4469f8f261a6434f87970476191c82987cd228e45041a3890711fe0c4c8dc866c8e5f17c42f78a2f20a6286a32bc52d0e5a195c3438689144e1e4c2b9858321be4bf450f4721892a239c452871f896e140450d90530e5d12ee88c88d684b728748d38a190de228942198a290df227e439987b50db6173451084950f4216d4396906905ae18fc7f287210cb6195c12d871f0e46240425d472191ce224445284b709721c8412e880e9fcb3f943928729260b195c981c4b725ff229447352fda36a17c45175069888e122c83447338f6e1afc514915f0e5d07c611a81f08e5b1cb4512875f14391cb639692ff14591cb63968a1925fa288c3a891a68e5b28a497f8a2d0de24bf451187510dc242043db8a1d074217343b18a21142a12541dc83bd142e27e4122872d0e5f1f6c517472d8e5a1bf48af472d8e661cbc39688fd10ea47ac1c153018d321e6297fc75b14394bf63f78a28a5f71e9c97cc2ed0e9d24564528914a5ef09141c14209838a082297ac2ef20de0ca40ae8120a5e7058c978c0f5037942961b590a4a5df4ba40ac813521ee158c1a59264a5d7192c97552ed8a3a149c07584faa5d711a43238dbf088611ac6db52e9821a043c932c78b0e9d04be0138021025e4992973c10725bd4b9609b92e3821e04343a752e18112039444980b1250e0314951c49b0e364b1226bc1592545133e35f86cd09a1132e26b86c5099d12fe26584bf0db14b0e17d8253073910d6235841f023e4b0c21a52df82b6048296ec67103f94b6e0ab822d06920dea96cc67103fa115444e8848a137110c21f86f321354b5e01780dd0ff14b5636386d709a54b4e0b080e7218d4b46247852689f30c8409144f589ea13e2956d2ad1069165e35580770b2d4b3e07b8526a59b03c4292524180ee4902965c2dd046e08e43cd52c9890a1192963c6bf0d9a134a962c6fb24054b0e43d8822a58301ec0398524a57f1a2421b52bd81da451295dc47110114ae603d82dca56f0bb41a852b58e2a081c34152b38df21db43df52b1829603f42ab812ca55f0444045839102f94ab642081fca55704443a752a981fa047a953c1c903d94a9608e800b01414a8e2b28134a543153c2c8529f820a048294ec3430e9d4a6e1a6874ea53319842215297898210fa94ac0ff023d4a4e04580b0a523025c0bb528f83b24a360ff884110694a2e19a81c103fd4a260388520817b020405e52878112039406352858e960d52941c4a50b654a0611881eca4ff08cc0f5527d85c60d7418750c7807a431a007c80b00be20a444e812d001e113a93dc661088d49e6298856aa4ef14ec3a752758ebe1d843a98b5695eb2bd41d98ba8a4e741f4489527182ba0c7c1bf4eb3806200d40198eb2a4df11e46e4526d8a86047a935c347027149a640388890d2d499e1a3815706f94996888856aa4c7091c14e52618382075292fc27703d549761d183af13fd495e12592572459496e3ee8adea42b1eac90a525982be049a92bc743073948fe17a923ea4ab03b405b525382aa04e2928c0e70195493e0488176a49b0654728524b8eda0ee417787b90d8e0e72918c3d52461492617191de98ff1f743f68c7ea3d31d6c8f4521d85ea0fac90e921ea48f1f745d851fd8dce47f2922c2e507460e12921ca6923922832920c07105b948fe1f48251073d48f624a84b8a4771a64565523995be48de3ee8ac0a46b044c919c53b004a05da918c12b0ef64892917c7650f2544b68968398a45b1be41dd87b8a45722bc05252298fa62b7a913c10b026947e63e991f8a44b0d74171833ca4470f6412091dca44305e479e517786d645da5c6cb9309fe2e3290fc3eb0f9d4876367839ea4370e8420d52198eda485e37c87b8a42b0bd43a752138c4212da908c573235d48163b49204a41f1c4c22e8680a41b074c3b08658a4171cd43e3517785da45da904c76d0f71245e38c8916a40f1d943cb491d87be091c48e520586d61e5a901c2490db148060b58388a3ff074c18751e38dd6478a8fec4330cb547ee0f3832ea3f31f9c63051f7892e1c3c27451f583662b028f9c3910e9d47c6436873c8d7b200435e517d8ede45f28f7c51123db126c8ddc713237547863b7906c8ddb1d7437691e0a3d70f243e651e98dd61ec28f3c7790ef6310a8f2c1530265478e3768af6a3c30ed43d851df8c821de448d51dd81761c3c14e4c0f8a5e14b460751db892e02ec38784e6a3b3056409c51d781da13428eac22d041d06de0398077036d439635f87ce872f05cc0b8839721c9474e0388526a3a30bbc19551cf871e05e28e6c74f05f64322799cf3303123a5a141c2830db1472e0aa8132a3930e941228386a38f1c6c36c51c5871e0fd28e1c2ef0e9d47061ce825107f146fe12590a6a37b))) (q (q (ReplayFast.packedGroup 6 0xa9c1a9820ca6eb02444775373886636e2999d333157944863699120a6d70dac993532b81a632f2890c28f21fe0a32610c68d1841314e6298db908e637226dfcdbf22423522930c30d24c14c760a7814719b14bae07292db81120312952c0d92503020c05050ff8c8e19349404eb382a6040c0904dbf8442086c6984d23806a00cc69e4c5388f611dc6d84c07838243fa5f6c0d901c2327a5f0c809100a204c5dec81d25492d5e2648444969b00c401a8cd29513006c03080b092d70c8499349539b92188c6e7493b8112032234bc6971aee085c6ae4697844a086c6a5425b969a4b6c0b28be1077a4c7436486d30e7e1be43db91a70b9a18a492c869726d64c4c9ae837f00ca01b411b822d265602c404482bd04b51a5e99386470c96111475986c90da219242c585830f22118c27993750d2e344c6978d211a5634949b98d228d2f051c32586490b06162c23187910c8e111499386030d2e36e469e8db71b6236bc11080e10e4624ea34bc6c90da2192c32485830b16118c2798791264e191c34b8d491a8e350469f872309b62ef460346978d921b4432586490b06162c23184f30f221dfc8af86470d2e254c5ab8dc91b76194c3928a891ada138c11b8cbd008e03a44b5911296af1c8c9988dc104f6136c65284b116ad254e6ea87231b8d1a5e0a386c90da213cc5548bed1baa4bac6df8dc70442194c34b804501c2254a5f6c64718a6194c6e48bbd09b637025decbbd08662fb2629cc530bde301a9bac6c90da213cc3238cdd1992334c66d8cd719aa4dce32984db0e46301a96dcbe1169a4c7496d873f0f26191c324863926e3441c8c5536781fe3f1a9acc8fd10ea0e2296dc3bd169a4dac98e933d0c8e192c39f91a7088a180c96d93592642373c6798db901fa151c7e387eb15394d76039807106fd4d669908cdca5b70ef45a6936b06ee1be498e873f234e4c9c36486d302ae4b6c1a3837f00e608dc14582bb0162022412dc73f2642096c6ae8d77052e330a989c07900f60dfa6c0cdc50e4e35c25f0c6f9077a4c4c84a8b4c9783154c5f54b57977a1f6c5e04b4da63a1cfc37c8b57169a18ac3db4b4d969a1be439f931d16ae4d046e18be1077a1edc8d385cd1b014d0631687b6969b2f845ab931d077a1b24323864b0e7e1be43db91a70f2e17342228c2d22be360466c8db3082a35bc13d82751942350c258830b16a21f5c5a64d818d92457c61686470c96111439f8797262636049a0878726b24d749afc15503694d76662854719d14c4e0349312a6b3305c2fc8c32a6831cfc3cb8749025215ac2aa8787155536066db8cdb0f0e151c54f4c2d82b6049a615cc250d1230aa5f0cb57263a191c325873f0df21edc8d3862b0c5a11143cb8d811afe4d9c6c4935f0e4630b4635843317c12d5e5ab86470c924d04351919726914d0639f8d890f2a4c869a087eb26b92b26346868f15912d5e9ac8b57263a0ef4323864d0c961cfc3c291a70f2a1114990812700ee07b420b86471a2634843298acca643191c32584450f0a4c7c20b82751a263484990865316cd4d665ab84171a5d2d5e5ab93489277136c49d4b57a32e122c2488079077a4d6409384171a4e331c990878726ae2d5a9b7c46d10094db6243934ea6d7191c324823b0d5201e41bf53278c8e19349935369a0ea216a9b3c6470c921a8a9b2c02101614d8e3298d20a6c322344144ceb808a0104675535fa6be1e0c3c28d82a6bf36243c38dcea6bb191c324935b95a61a2c5654dcba6b6188c30e8dcaa6b7371430c8dc2a69725449a553598c8e193411a81eca2d31b9c2199168a6af34842a38d26a6ab189c6e453538fde2b2a9a8c6271a814d3e323864b08854d36034807301e203dc494531da68a4c729a5cd250c42349a9a4c6470c92462c87a931ea68f1fbc92d53458d921fbc3ee915f15bd254e444880692a318943138dc2929b25444a9807c9297252c4a6807ca6871304243844098ff1fbc63f531980724c629a0c6470c924cfe5668adb0d122b5299ec15d024d4cee3238649153a2a6c3448a98a673191c3248a4314821a2451f53378c8e192403380650d4d4c76997931ca66b36242098d769b0b34a46c284131ae14cce55f868915814cc66e487291aed4cbe3ed8ac0a657059403e823726554cb68a28796a65708cc145532984160d52883c73f091e441a8cec73f23392fc62ff860117e14c9e11981eca64b131c0788526a647191c324918aa6433464689830b198d4c7e98f8d19082a345298fc4170832357a98ec6c922be2b1a98dc23b06e94c66082808b11dd4c5e3238649262b01e403b86a6a62701cc07980ed12514c4639f87b6a61f1b248af530d91b643b41c2530b81ee1492984c7170f9d0afe35f86c7057d4c1e44b88caa60b1bd483652fd82b215942418594a537108c22152098ace1d3a8ebc22d041946e694d8132a1bf07140f4506981de224a7f2c2fb04a60e6258fc66d046a41b2517c5050a062c7a515c6fb051d289e07780f709a1289607a91d69443039c8cc4a1f893e172c2d742fd8e9a0bf212ac6d704a609544914a1d81e64512390c7211451286e219930494331d949164a1787724822490c641124128560aa813493f30b8c3bd88308e671d948b1472f82ae04e2390c7ef0fca1c8217ec5b309560bf2396c5310ad11c865118a2d0caf096c3b286571451) (ReplayFast.packedGroup 6 0x7a4333545d80524f5aa2dc0250a75516607482dea8af095417e839ea8ab19b458f81e88cf323c433c453785ea48fc29881730a6e2494102802c816b022c05a545385de514c082906f24fe0caaa29c2ef25ea07ac03b823302420caa19dc33b0536514642b886aa89f081c95a835906a200a4a26c1570269512e12890a6a89345fc066809307391af638782c704821af20e5c24f040a072a865c74d05e6432c2d95447895600b2a22c537095216aa358c51b0d611af624b86bd23b9510e1258288a58750e49615359848e1c243d19358a8830ebc163943f84824542a1ec3af140550c690f86cf28611a7e125869ea56b06ec95a848508bd50ee298911ea873008c0138176923f1ef4362891ea1bb1be412590dc926f214449b52f785ca0ea497b4c218d1e3082001c041000544b63d5912c872f1eac1cb51a188d646829cac15d272900160228004915b17dc456442b809a10aaa0dc46f28354ac623792b0825f01ac09745978922165a43cc5f910f1466e3af919aa10f01e484349298d8224a2007c46f001d44160249104a7e7173c9f9426b829209aa9c7c477271d4ace06b92b2a4c3085493052d384764b4a96ec21b25b947e63f291f8838719140e1480d8c8a2032a1bc4890b2910863218420a85703bca15541d846a5072a01c48528054fc61dc93f0a7db12849f6539984664e629d5c15327554f3e11d93ce8cff08bc33f451f8c5e147a9a6c6c126994486360912089f3057427c52b786d64ada490c7071241495e1dd9256817b034405e525f8462497a935c15724d5478e36f91e2854f08ac15348eb846e23aa608c089182108261148208a86b056c94f529b88fe4a6a49dc0e5127550ce244934e8cfb11fc33e4fab80763eaa73dc189031a39eaa18c3eb0d3d50061799400a85f21dc3ff85a4a70b052c9c251db8bee476aa16d0f10711148e29187c69783138c5e0417b846e05eaa15c23104ee0b7aa14c91910ce0cea192c15d024e0c9419153d7887e4f5c221542788f2038c3fc5307891a1652414d3070af5003e2a984db089d000e0078005000620a409651e183d247840f5542580f601d416f54238382075aa10c7670ccd507e2c1856ea4f7122c93d541d8cc207b2936c0ff029649b2a0dc5530c1215f2a0cc0ef1125505e0749198a82b1b3c36b84faa82703c42639292a823469435152f38c5e4bcaa07c25705bd389e0c88e26a81b03dc16f45bb8b762ac454a85c51571502e26193c0816703c4059507f847241faa04c099012e1b62a03c4ad2781501607a8526a80719ec2768460a75f03c49d7540185e200b29ffc423252d4ff64918171005944160aa9104a3871eac8e153fb892612da9fcc765234d4fde2b791390ad13006240846085830b045fc85f718750b062fe85f318010ae616086cf05710a76381829ca7eb190437f8900a7e7127c37b85ab0e821efa9f8d0a70eda1b1c3df53eba7d613329f7c0bb1cd1460e17a9182a7cf039c8b8410982b6048494f81090b61224e04588928b774f9c2db85bb15414fb6055824d0135410e54b85c914ed3a5e74b904709ba410a9f5c6fb1126132a9f4c7410f253f160e98fc4924f11343458926a7cf2b142df8a96a75b11cc20f84db27594aa609f92a8a7cb055c1a38132a7c7202c9f0c8cb0af94f7e21f93c1084a13ca059c4c301654f762ce8aa4a5b3031c06284d905264b62389c45f0e26118a9ecc08127b14f6e26c80c6a7b3034405153d78de6199a9dcc4db27714f5603b807303694f4e241807c820f1e3c083536189de031a955c89d00bd3dee3c1857c9e071e3c1a042919ef64d84781411382264aaa143c2870d8e0a429b0c18d1fd14ac62a3841f25624d8421c53d18042224a9e7c1650f220dea33fc67f04194f362458442a7971214231530583d24c140f653c98e46143a9e3c4c901614f160b28791092216529e1c0ed0161142e26e850aa783108c23f843ea77f12242c853bd81ba12c405153bb8106028a9dcc46d089d4ede11d807ca76b4b8c09a53b386961d3a9d8c08901ca02c29d7c4c301614eb62ac844ea757040c09a434186821d3a9d4c23521254e9e082937ea577011495d53a5802a007403e53a38026006c03e50a3a1460482191c10702410c5619183150e9d2ef64088bbca74301c403a8598a73f01c4039834106260dd228fc48d01ea147a9cec42508814e6e09190a3a146041a8d0c045083e46829ccc31503d94e5e11d86a8a72b048c18b83250e9d1c4e3898682a727144416d408f828e4a52046c08d011e1b6294cc48b2531437e11490dea72301cc03d80b3004a10fa9c7c41f0ce211429c6c27d05ad4ace04084b1014948ae0ac922698230394449450b88e6035c25880812456142a275c4eb09e21b625eac4f5093613cc963871b25b5244e1d183cd12252f161de92b297872f145ea8c110b8a171c5e14bc5978a2f528a1d143271a4e3c2e48a74a71f2a549c6c5bf0b8229ca359c2a505621b62135c0ff06160472132c2650d6609aa9c5c65f215d4e2603a8073088600ac0f6538781fe052c2a19385823e443c2bd5383821643da9c0c02501914dfe0af8120a0f301d483c4897842a07040ec4005912e202c002844ea0ff03dc83f537d806a11d44055297890e4a5a9bdc76d0ed607b212dc6f90e7e096c3dc537985120a3c07780b0a6ef155c6794fa59f4a)) (q (ReplayFast.packedGroup 6 0x528e1d394a2a95f1ea4a57412f80c604baaaec7752ab9532632394c8a3fb1d7c8fe52038f4a480a833c75f20cd4836374920ca1bb0eec86e52d3808e4b4a9ccc1c927314b6610d92d8a2571ba490681d3225555fe3f58be2aafb17343e4910d2a21203e8ef880eaaf7084c0fe55778fd6311aab9d5732aed55e63928d60aaef1f5cabac7eb15bd55ce1c083312a55246e46a88db123643b435b8388aae31fb4a85556f8fd63202ab6c7eb18a94a263b691728ccf01e494442098412199a45cc76d234d12e645c84b8aad71bc4a7a490989262422008c889002155a61238382aacf0e9c5725565942654c452455638746291aab0c42308813bc63858ef0aabf1b3426a55578f4a555a8bdd17b0f8d247e2e6891ea55b070495681d8a2df16b42d7874122dd557638585fb0f8d556ea50846084f318d4983863684db09b413c86d8aab303dc31b48338c7e10cc419415382a604daa96d52d22bd43ae12390eaaaaf1c6c90155558c9252c2a88d5110f6d43ae1c190eb0f61554e11b909ea5eb0bbc197810525e9116e22d842caaa300f401b84d4aa9f009c0ba48c1a5c604ea33cc679118155363d182451de3124c778554ba70615c2aa4c3b9214e1b1c50b55479f560d52aa2c3bf2101547637b951ca6d30b9412281d307124da418855438a624852aa0d40902e954fe46a859eaa7b1db43dd54cd892e5332a9dc6cf051954e63a682f9095216ca21ec43d0859511ea2294470b5554de8c192a3078d54d61029464aa67127c8485201a0ea48029acc64126b10be617b82f8aa631db437c83bd0f7154be3e6915f071e54b63669058aa571f34a94d09722bd549e53b843315792366320870711b10c6618c874eaa4b121c279552390ae531aa90d10d2121547e3b692f8aa2b1f243dc54bba0ea4bda782cf7d1e0a06247345223858e488a481c6410e1207e44814c378bfe30da8b2c3cf29752ea62ea919e96971db48b24b0795d62c1c1638b3896132c245a583b117512bd6a8a8af4aa3b173c3df5513893e544aa71c7a320c2538aa8dc6470ed6485259dc2cf167554663f58c6096c72d8c30085f917f52d8e62885f718092c261d383a316c52bc65788b63075e2c22578c3b107662bc2052c08101a20292a8bc4850add54561d383a51611544e2e791632a231d042d5550f82e605c447752b980ea4ae2a86c3eb0f99542e3f58ac0aa131db48b15507874628f2a82c3b11479538ea718918aa070f3c1c1550189361342496c49702d60f3c2fb892ca9ff121c22354fd82d62482575c2d1059e2baa34fc3bb0d3d53ce1dc94f2a9e316dca7846818e221a02901c6f904b6480aa7dc489088d242648493faa9f31daca7bc6f10cd9415612283a5079e4152a7ac03d007619b2a79c3ed289553c62ef90f2867b066419e519b8a5a466aa77d465040a4322a76c04d2222482408a54eb903e22c25ebc5c90b7e2f5aa4ec4d3293a1352a74c6d10e9d539e23e93e2a1970bc486554e58a5652a2a71c6b70e720e0aa70c16b1575537e2c19278a9bb3acc85254db8ed20dac3cc54d98ca610daa34c5bf28d1535e3b39454a9ab16fc55d54d38e8216c2a68c43327f5533e5868689161d533638788fc8d0b012c0268684a99717dc87954a78a5a529aa64c76f2385531e1ec91dc915f22bc28454c59242061c42c46f58dea19a2a61c031006a1532a60c6f30cd12d262808b48a97f05aca4754a98c8252a2a5ec8470021072e17b81caa97705ac49090f12489218645d8860a97314049fd54b7822605d283ec7a305d244a43bd907c870f0f341238386a5ff4bfc91e48338a9622ec41954b58c821c1c47e54b3a1e20e1aa58c5310e9d48f62de923c85f30be401654af8e36129436c54ad840e0d52a55c71b09e550b6a168920a9531ddc48d5481891210fa490c5bd290122b622688ad1241529e24b85a4a94b3efc72e81a31dfd50be0b5849712590a1e01d8037050d4156296816b0b7a1254a179054a9470e9450854a1804a00a40ba549f832239a2a4dc4272935527628c8442a937122c21f54998a22126c2695497805205fa8fdc76f23f551f62de947ca6bb4d7484a4ef99f0e3cdc0cc8eec9de31bbc47e4e579df2068c72b4e4f9c9e3bc40d18f94a92b042c9f244098812389e78a8e271e393c560c681891d0139ee70a8f8f1dde068c7264e159cf63c540c88e249bfb3a7c75781a31c2937be6fe8ddd034637baa49c15d253d524612582ef076e0e728dfc3b7237d523e29685f7092e169aa46c5f710b1522e0c88e229e9b3d347bc425584aa0bf41ce4f4d9e9a061c7f0548998da1a2c63b54878d1e31e2a42c6410ef207e4a144f29889a3ca2a3ec75f086651f4a40c52d2901520e920947091a7446445188d2a90312542d2408d811a02c29bcd37901160a3aa3fc83111c151f625d865aa8f703bc05b54798d7e1b342664425884a1112a3bc23706f9517e2448442a3070fa48c151c1a8aa517c21f506b804a41aa335d1c10735199e333866b08fe108c379843e968301d403c81b495df2d045778b129f8b0ebc7e25475845a082aa39c68918f951c607981b4a8df08e416f4b4185a20b1c5a0546d8d1a31a2a35c11302ed51a629685a495df0b3c57754678e9a0e442d854658576438c16150a1a142518e87b8570a8c30beca1c839ea8bf515403d848b28bd4346868820aa8bf) (ReplayFast.packedGroup 6 0x2aa434190f9053e2d8257fc79d20b216bc5978c43187a2d6c2e59491179a478c57f8493120539de8af86cd07d629441d8835d1ced43e629890f927ca421c0994e7787da46cc1c7817122fe2aa45148ac10a6243e405d93e51ced46ce82c8aa8a1871f8456d48f5866a07fa476c10323c9200602693d2880f1c3c17483cb0ef607e448e88ed11ea4184400886d2172101c861517d8dae1b1caa842a1867e514415049138a62552c39648039226200ca20510385c61d8c1ae942883570f3c2fb81ab092e091c0b5892d0b4e1034a9188d685371c2414d4e8783063a1a860c48108c524763bb891ca04f1ea4a7485b28f8f1dcc3e34e918a5a46ca635c6490c8e1aa2615c933223248323acd163093e173ca6943dd8dce1d642e087b085370f7485c81f922460a6a5c1c23b06f5249e11a81ea84a70bec129839e920709041638902923b1c1c860476f90ba49f23b6c3b729220bbc8fd949322f91da6045802c8d071ea4a584681aace29ba2bbc29f007600e419642098e221a041048682853f4bfc14f8c6b23ee1db482987eb18150a7e97f8c6b276e0a7c2bb852b23ee30ac3b687690bfa1dba3b4d1b50ed11dbe38389268ed31fac63b45938bee164a14fcc6b0eda0a7c97f9576853f31ac3f091f720a6482c149891d18d61dbc3b4876d0fda1faca85915f1706440c60591b50d9a0f4c63b94890d4602ec748829f2ada456c20785f7076e409a905d1f718d61db43f087eb22d62cfa881cb832ae62eba48ecc6b0fc22472866c04304dd247663591f70eda414c3f58c0b23ee24741f783eb079231ac9cd950b0eda55dc63587eb276e47dc3b7876d22be46d459f8baf0d9a522405d82471d223154296892d0bee10440d54e918ede47dc8da87690d46414c9db8c6b18561db43a0911f24164164abf917f08663a42416c7a3105924763e691f68d7b0f6435e482d8bee05ac24b910310ea235c1c5c91d0e76169a0d5c16b092e06ac41690cd20c2169c39d838aa76f31ac3f093b70eda30ba9dbc7eb18d531b605d94cb0bee31b2905c76f253653ec90551f7a3ee31ac3b692ff2add4e6e3f68c6aa5ff1f84635521384d2036c13345798af2542a905c7410ad147de3eb8c6aa0af17dc82b511782f24a4c125828c921310cc4845103848e533282bd0570b7e42d249fc52d086616f42a648fd8e8215c2385c79f0e16124c47e8875127e482c1c1503388664bfc8fe46798e82518c2b4455f8cf2157a456c777115931ae3b6876918d62b82486c90d291940c607b852098d71f943b48ada8b93172483391170f6130ae61587690ede40c43f28c6aa0631f84615502b893e16ca636c8d7115647da486d14f23b51f563ea8c6c8a4717c4291890c98571db43b7876918e21fac6364c21984230aa346c68d0d1231c2814cd730e52371a80cc07900ee4056353879a9faf216446b88a3092a10cc373921323353f3642c84bb23f93b162798e098906118a603c6c50b5505fe048817e93c7123c9db483985c61d8c48c44e9915613a2152c3db14dd09be10a8c0682fb1d3c08985a902f9075e0d9840508323fbc2089019082e405411b826f03ae1a942028417202a10647f78411203208dc13781d702ae3c840c08f5b27363b1407e82a50fae1f6c0b2807913c64ef441c81891d0d278e8188fc7205206b4ac783bb158605e4a50876522c610fa137c0d92b3209ec70441d7880a10647f78417202a08dc4f1837f0f9a075c3ed87e522062b1c4c2898115ca03dc83f9113245d075e20284191fde105c80a823713c60dfc1ba8411203206b40eb83c7077e09bc3da82df2ab22b02137cda9046e1d94a2c92150f6e0b5c6d58da9247e044c2d4906b02ee5024a12871b0e2a0b7c545846101ee3bea0ebc417080a405420c8fef046e278c1ba837f082240646d58da9035a09f40eb83bb0eca1edc1378e87008e03a441c86b322b225c4a038ac0907303a416e426f9b5636a40c481831e423d6c1a181790b521d3a0ebc40508323fbc208901904ea3f3413d8e0904de095c20b9015046e278c1ba837f27363b140a380311b5636a41e093bd05ea0e7ca0b8e87007e02040508813102220e40c48f210692042c09a8fd72b26070410a903103ae2014237864f08ea40ac94d902893c7101420b901508323fbc11b89e32a6240cc07b959d277a0b72acec7db0fca0b748b68ae4a06740cc3e69102a0671f34819559b8fa62b72a03d1130c714ef68b69033a4522b724f1c4050822406420b9015063a3f3420c8fef046e4e6c7628147035a0b7c47582d701ee03a4704916d22062b7c56089e30fae18e4819879115b5440e202902f082e40540d687db0fd61c8c5638ae3220640ca4f1ce87010200fc8178031044211ec40489e310263bec9de93d9280e40a2accc0cf05bd565e9718132ab2b1d943db55938f1e158c3a7539b9b5636a40ae831f24e34e6c938559184f65062152c40508323fbc9208405082e40540b290310c4a055c790807108323fbc6d58da9082240640d6916d031206047438f5b054a45c4563863909d609f4352558fa06218d42e885cd0f661ed40bc943920d6552486e91c108863f1c814558d81de0b7aac5d06708664bfaac4c7e115c9471e12891c6ab0f14bc2f790e8ab0b307c9525583874a284aac0c49511f94ab610a92acaa3f1e94a8f54d988ee5362a30c25328c1)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee44fb86470c92320463a8c7d170e1b743af87790cb2238444888df121e19d40fb85072856274c3948c308a0f192463e86ff0c8e31d436e89f504ae2d3436886d30d820a3426882c517d21cac21985071b66334c64d814b17c1073e11d89f7262e0dd418086470c92462c2478469266e518c86386a90f22193410686870da21b041d0831f063a073c16f88eb04ae096c26885510b9227343f2934d17d117266378c8117ca1d7c2e449cd8c8e1f9463a8be9086636cc6d88b4d0c8e31d45f4850708663554669814b2199154682c8c34839f4cdca31823b262e431c354855113ee0dd418f831d0c8e19248c5919d091e1e4439f89cd18621ca46b789d320b230a461a81cf04b6469c05b4c319b8636c466b8d6d0a8e4164a28825b1869273699b946304764c5c86386a90f2230c44e689d3a85235ba4e6c6a918621a1c20c89cd13a3518c84a49cf98de4edc5b749cda1f6331a493c4191a41154632386492316123c2349373139e518c11d93172126274c8638c6113ee2df462d8c5d13a2273435487910efe1934106863d0d820dd4631892716160b7c1688d671ad2352c6b68d331ade003432a81f70fca34545b0814f01c2285c9f18bab0aa241f2631d37304b647e4631545982ae4e949f253738d521e44324864728b24dcc9a554598c8e19248c5807500194f4e8fc8b60a797191c3249373891e462a354c6490c8e08ec4fb86a900f20df2635c23918d54d8e323864d27a54d366a08c8f096234f28d0cc9b096636c2889c39d0d0140a664c8d8f0962365a2e4c6e50b91361e67981811a2134c6117820a9a47361c20b8d2a9a271cfc3cb4ccd9a66194c6b3444189861102639c6490c9615942314b599a62194c6aa43538e9619243268353054e4a125a8d3631a25289e323864915b21a2456849f795be1f9456f90290c92191c4fb86a30f2208eca31918b091e2d4457290290c92191c4fb86a306d62b7c9e593170476518c8c5848f090a122c0938a2726d6096c9fc82df016e06d40e78d25083235b20e7c7291a4635a46998d67199a324ca36814b0a8e037425881cf23412d466e1872915ca35bc12d82de944f27dc81486470c92462c24586a306d6518c11d8791262e2b7c3238a27162b1f9463a4a278c8e30a412d8b0d05be0b446b78d67024e151c66649f7a79640a456f864718e60db41b5936b0fca2b448ab94330da21b049b98d491b7227dc12b82d103a635dc5ac82df144e10cc5a849f7a2ae50cc6dc86d10d8251b44fb89f3186a2c548898433269a51645f4546d84b64fe457e843315f14dce324868915b131ce9e58adf186731ec323864b0e7e1fac6418c73234e30cc222937317cd51665139330a85333342a38d66a82f37246b682d128514f2e56f87ef2052192432393cb0d464dac1b5946304762b7c62d8b650fca2d8412d909105be0b440e98d32a79740a456f86470c924f2c62d8c5d0d121f943f58b611586096c1b5936b21222d940e98d48a7971fbc56f502995be191c324873f282e1a8c98b945928c61e5c2489029037a4d22814c6490c96191c351873f0f2e160c9e58491291251b436486d10e9216ac27982c12051522632386490d461cfc3cb84910c5e4d22a36c62b2691518e323864923c701d48f154598c92191ca0b86a30e7e491aa0bcadf0e7e505c3ca8c7b1b125164352841728e234ba63dc64918f551666c484151aed51461688afca853191c32494ce98f75094347868918f550963238649284947968f28c82a84b51b463954178e7e1e5412d8c82a80f191c326827527a708c40f54d819b02374a9dec62b03714ede0e98b12a7531e5c351539b85ca1d8412281d322a244d41874d459a8a194c6da537589a6111297fcd211936341406c81472b09491e3cb849121e9482e0859374a3f7159427951f789221a9a8f2c73f0f29478e03986a6a39b1f9456f51b3891a14928b9d519158543ee323864b1a5e1e449e69356a1231fbc5855045a122189c3129044a1f31fb43f78adaa1233ee43108fb2a0e3160c91750598fca30c2641d0592ade320a82cc7e5218539de73b87d72b1139de73b87e515b539de6418c438fb62b6a601c48d21f52f36a858ac2973731bc3f78c5a96c3318c3f78c8096b70b741454b2f858e0b444ce49ef863e0dd24e5c2f90e9d1a16388868493931d948b9491380764ea21f6c3ed12262cbc4e48adf0bfe2aa24e4c9c9190227b44f7853116b61d944e582f516c12d6eaba8ada939727b44f785310f52272c63085eb181a416c0b8817311de2d6c3a749cb8a621ea42e690a921221b448e649c98a621ea45e68c0320b605c40b985ed1392272c62f88ef2a162b6c3b2921517361d3a601cbcd0bda18046014bcd8c022f3456e4c3d8fae2b6a5e6c53122c22a2a4dec9bd137600b25cdd0a1009a2d6a5b0d5432a1e409a5adc2fb20e24282597c3ed2451244e48983ed17621f4c5d7491387da2ec448985ff1735244e48985cd07da2ec4832860117252bfe17b874e92272e9c1f6924684131d9c34c820887db29a482987cd15160fb42f585fd15fe244ca964aff988e55f461e491382e605c41ca83eb12262bfc56e957d0eca542c56d4aff809a14c43d4874f2aaa192c477806f08c10bf612a82fd0f66409a1f6c7cd151617f42f583eb14a20fb41e487e1236a2b6c8af86cd0d9239dc57f839502e2) (ReplayFast.packedGroup 6 0xaf40998021018e04e45a88d55042e010c01881bd16c236cc856814b09de201423c8db096c31b24368862f23f52d4606780e301be031c6d88d2109de06f431790ac8cab191c32484690caa462c6dc4b4d8faa369435786c922be0fe25a1c47918a636cc3c89396962b1f546d286af261e0a4c1fc47d587921f52413c09d10091abe3648827068e1abc6d2409d8c8e193410a8217043634f46b38db9280e497c9e5809d1935209e198882719d204fc07e812d1b6e153c324864b0aaa15646d98e091b5d27de4fb8cb901d20ab48cc8d050302289e84a8d2093ef06244f0cd21139b0584a38409d822e363c4e68237013a104469080f313c2448416f49e18c8e19241b586a2939b36c411b88c71b1e1d2c2088d2102c203cc844947712261dfc3c88daf1b66506c6db494381e6250c19a89e09287250c07981f3139a27dc51381b4961b1f740034a279a7a0d6c3a5873f02c6056c0aa879919a60cb4942830b168527de323864921ea0d6c32386490e7e12449d449f58c8e192487a465588d219542388c731b5d27be3a5873f280e0cac87f494392861dfc63584910f0e36ca4f0d35f19d1273e13d82d6939b501c2058d8e9347022483449438f0a36e2487c089015d21be6d287d58d921abe6db87cf0d171f1400343638fa61f5463841cf8d161a2456d4007839e0f5400341cf93ee295a003c9f714ae0d8c00381cf190615de32386490e7e491c3ca43f38c921934115820c86c7001c0e791e528c64c5c0da931e865300e4326864b0122041401642e9871e0f0215dd0751285001e00389f704b60ca41dc82bb07e62bbc16b8d6485770d8c00383290772073c4fb857705760ba488442bb93ee1b2436982ba8aef096c0e786af22110d8e2bb836315c515de0038329039e35f41dc857686530ca4437890f04b6191c5868649161e073c32681ef1a6a1b0439f89cf0d12362435187b7263e1e5c3159090921f096c3238b0d0c922c3c0e7864d03de34d44e786890d5e3622437c3290c8e096c0e7864d03de34d44e782d11abe1abc0e78d89221231ea357d46328dd0ca6360873f0f6e0d741b181cf0e7e2dc48cb91090f2e4ef49a442e98c921934117820c800f0ba40e78d7b06ba27dc0e78a490e9635ec324873f06520cac00386ae8aef27dc1fa42e985d215dc12d8a49075e284a2bbcae507622922174c9f70c921cfc0e7874b0652001c43786c90da6191c32682e900ce019402389a303d60af412d90f523c90ba63a5886f0da60ba41ce8577074e1f945d845778e961b4c43782e9073a27dc324873f039e0ca400386c90aee2c745db825b26c60aee1fa82ba85d347341748577ab06096cab342e98e9627dc369857705d22c722bbc1cf0e9615dc39f832b020a23bc04889f70c920ca400386c90da60af49b1825b15c91abe47686ae90df192432689f70526084443783f91aa521be32481f915b11abe67383351aa11aa603c807b06e907de323864b0e7e469c22241cf83ee4d3c0fb89f7039e1cfc03c807b09121e4c1be46598cb236ea340c68108fa11ec6e14681a4de373a33ac6470c964d0a32ccdc90ce2356232ac47708fa36ca31ec15d13dd1726324864d23ad15462308dae8a8b36bc3298d3e88571cfc89e837683ef073c36486d10e961d1432386490c9a1cfc0fb9327064208cc0f5825b19064f4c8ab858b0b06154421585c91b7233746e085491ba618a46e48dd509e615122e4ca2715bd151626d8a908a7f08dca06453da6ae331a283c31f267907de56f81f7072f1fbc56341f78e961cfc1cb81cf1866455c2c587450c92160c215816513ee193411b820d0c8e1f940fb87230a0e35646a08dbb1b6219c43298c688a0f191c36086490e7e03dc31489e10f6e51ca0fbc1cf22ae27dc39f8397046e44f40fb86d10e921b046a48da311d60c7c66e85070c521edc6e984d50b5621bc5f44507994a36e48ab858313ee1b4431e86470d8213446e484b116ee2fa45ef8bcb179e285ca3686550a7e41f45c74397839e27dc360873f072e1e4c1bb8c8318fe285c8b98c33170a2b6cab98bb0872f141c0e7853d083207dc36887490c8e1b041cb8c6f0732151464091f90c5618bc26685ab0aa217245eb8d448a8b1b0439f93bd0f6d0e5e360873f0e521fbc1cb82d1282e1edc3148b0a8a7b191c360873f1aee33346378b9b284a1f94391915718ea35b431487b68a0f073c323825b1906455c2838d77199a2c54637450784b6073c1cb8ade87332d44697439788321f94394872516c237243178d2e83ef073c4fb874b0e7e0e840fb832f06ee455c89e816500e608dc0da840f082234520fbc73f0d820e843dc81f700ca08dc11683990da61b2415e82bb00720e8436486d10da61d2c3608681073a04141cb924e87331cfc36083a10f7227dc369874b0d020ba61fc839883ef27dc39f83a10e9605741ba86c10f721b4c34092f50739073e369874b0d821cfc0e787b903ee0ba4a49911285d308ec3548791266e518c98b90c70c8e19248c5919d13ee073c0fb85071b36363c2a085450a7a364c39f86c10f721d24369874b29263acc1ce856d19ce155c6228b9f16f6312c3bc82e907961aba283c73f0d821ee42a841f78e7e1aa436081cf0f7208ec4fb931706ea0c0432386492316123c234933728c6431c3c8864d0d0e1d2c84481eb0aa247340e6873f0d82)) (q (ReplayFast.packedGroup 6 0x1b443a486470c9219542d8929b0cb2205a137c0c3013a11046e586470c922894340826f0af212b49a7929b00ce16746e78dd31b92370466e85431536250c3c2844d0552142468888b1103e023a4a1c543270a4e1c07d81d51a21205e56b8a9b0b7e2aca2ceca25102d09be2ce929f0b3a049c3a586d3162a0c7c1ce86c10e7e1efc180896b013a110451286810186192432689431a22342c67b8cff2642053c01994db06e2083467c804304de0ecc1d28a6c928702742208a250186372c0d686470c92250c31993329287027401e864d0c96289c0248103128600b40448cc2962b027451280c3007a1934325873f0f322c5499080490206344401680890306330a58ad321144f361c061459d8b3a0272512c109013927de06f80d91925278602280431aad268e0a7814d1b05250e0c180c290df038499547859b9e4ddc6e041f7955a16fc55240c3813a07dc9b680c286c734bc323864d0e7e07ac9b182331a2a34643ca872506c515a611d909e86c71e1456d41f7813a07dc86b934e83ef027443794330d921b443a486470c9607dc8af80070212455c222929b223e15a42798362924f1c8c998486fa6da02721b1c6470c920d8c3e98bff1b9a37543c181cf18f1209e3c18ada902f1cfc3c993208fab1f5c4bc476981ea06d2357c3490b91030ea1981090185167603c934e8af3191c32584448883191c3258487088115460b190828857457c003432982aa489a154c04902160752084c6470c964f32061cd2f1a4e349439f8816813b04240618d05013a4e9c66940c38ed236dc0618db5008e027466983291a0a167436086d1055213343a485b12762468453a42a9808e027466983291a0a04242a8862f08563482084cdb301861d2404e8cd31d6633a408485790da20aa408285b11a0a36d46db856b27b915e62a785570af10aa604e8cd31d6633a496f87d51a41042606181090c761542084c0c30d821b442668db5013a334c39f81090f6e450a061c09d19a60aa4690815b10de1abc081813327ca0d3c6bf8d551286030a357c6af1a0a36dc0cc8ce88d5f15441548d210c5618b46db809d19a61b243688655197213dc357815b0e92192432593ab0ad2118403a81b4855310ac1548d04902f1e4c3c1872315b510ae04e842b19a51f5604e8cd3030206246828655197106fe51281be8f8b1b0498847699b6e067465c46af834633a232ac047065115e66d786490c964302215c181085515466db81b91a4215440c38d048aa306e469082a9855236da215ceb319d10b162bd85790af90aa604e8cd3007206340c88ce91972012490541d58c9a192c01b8768822f08ac15490ce818710546b3409d813a030c690409d813a35fc324864d022e359c04e84151afd06f604180db0141045e4a18d55054e21ba061c09d082e35fa04ec09d1ace249c06180f52129027606193cb1b7206f408b874b0c8e193439f809d1936497cac88d3d1b1e0cbc1869338813b030c07b809d01b2289a04ec0c301ee06f404e88110d9207540508081197236dc8af80070f8a3694131c2ad2331075616280c2837b030c0de93cb0aa236e20dec1bd1a4202744088d0504c6326c0ea8d6702c203fc061881d023a052c2158db28aa302744088d0504c6326c0ea85511acd075606d81d5250115460de8d2106021a1c061816121b605848ab842b8c5e42aa162c2570a7d06f66828263193603fc061809d103a20440a392a5058a047412b81d51b1e0c046b3823701ee4f2c0de42639a0a098c06180f1013a2074006862f0c5a36cc9368db4858b03fc04e881d023a0c0418693271a79098e06180f11a0a03fc04e881d1a42051c08e8301264e34f41868d8f124e359c11b93cb04f606f616a842b247e0efa061c1bd1ace249c0b081bd1ace027441b80c31aaa0b1440882632106326a131c1d50142020465c80e721290756323864d04ae097c93f8d3c837b27840de8cb9031e36944fb818319d2525468241bd813a20dc0618d55058a207402385511a7a27346908147037a00dc04488ef01f6243c6c7830d023906f601880c31aaa027441b82c50aa234f410a81bd0086273469081c11936098c6c7865504ae096c97f81d506020f041c78da5032636da32ac0e9046e0b7a2a8c047046e027440886470c9a00ec99381eb24be0c0412b8c9b177a4a0409f8d05241633a2131c26324c10b166d886470c9a038c06b80dd1ace32e464d890f24be268c6c78d3d04ae49820dec4690aa1027604e80c38b920d241a28ce9037a369204ecd55018633a409f809d008600c41628075019e20142a880eb01ea32e40c48d208aa3191c3248b431b610b160618ce91b6e063451341bd834a36da061c6af102e055c3ea8da5162a030c6b381bd0aa2326c1628cb9055a031401081328aa3030c6b3823702ae1abc08b874b0c8e193492f88eb21110b1640b87d51b4a2c540618d67058a11a40ab86af28ee3554021803101a204e42c38db30296209a162c1bd046e51620dec6490c9601d407480f701de32e46d88c9b017a136426e85508187055c3578d55008600c436486d30c92192c1628217169a0af409c813300422d440de80750186039c07584611a4236c46d7814726dd06f635781570da61b241628b4d057a04e4099802116a2355410b8043006206f469081470caa20120dec1570d5e1b4c36482c5169a) (ReplayFast.packedGroup 6 0xa7ca2e427184e246f20e0c2a9038229aa154c765054f29b4137c7e514d107063f58a68822f1b9c50d40c38bb640ac2eb405780ae40e426e903680af138c26f903480a70364029805719160634651405781b2014c0618bed088a32940698c87022e32441378c9d0ce20704023920b00ad070600586470c9200ec4ea8653191d015e06c8053191a061c651405381860384067805310de243c0448d970af20fec6d340538c9a030c069864900a6015c1538cb703820aa40c28caa838332dc0c58ca880af034c0298057197e0e7c65d800b01861114661864d0c8e497c65686530c921cfc657867103821e4c63241c1888a1e0c661405781a6014c1cf8cbb0016030c2228cc30c9a191c92f8cad0ca600dc0678649091a015c65483e1195e19c44eb817b06a632cc19a8b7e80af12341f9800b01a6014c1cf8cbb083e030c2228cc30c9a191c92f8cad0ca600dc067804902b205ec03e8cb3045632bc3388055111e5364256852080ab070402b8055108e20f444481ff112e0d8434a43f380a60e7c36486d109f50f8602583f302f60d4a1cfc0d300a60e7c06980c300a6002c2228cc30c9a191c92f8cad0ca612046398cbf1986002c1f085471d66329a1f0c6470c92308c8ab8c20873f33040c68ca880a7014c137c4ef073d014e36080c304de564439f94130f7e002c02393190e921b442d582a9006e022447780fb022e1114326864724be19242b883e109b2167421d8053198a336c6648ccb19aa194c3388559188110ee677818d1ba1014e02980570016191c2a4811f10362084398888d0a8a304c61385c108751516005842f0a8a4e3c5ac459d99e606346ea43e181860224871426f8112030c13790e2873f19243258c0084df02240618445019e1b24137839f0af21f3c3458dac873f1934061864724be022426c84ef04de033c0c3811700161b24369874b0c9233e467b8d07271e07042bc867111361f3c1cf8d0114ce211c00383e125b915e615680c484df030c067826f1a19111624789f484df061406282ad1b51042620f844e8187037c4fb80c3031a35ca061cce3055233ec0c38d72813b11b4405400b813a50cc04e86470c964f342d8800b0186373c137821b1ab615e42e440c38016042410d85b1018611140058109044216c435785c9068a030c2bc8d3b0316337a2bcd36b26411116222869719c2060467c8189031632bc1318d52888b1abc34b86af1b7e501c6a883fb1aa6084c369874b0c9219341538907292a0d1c6df831d073a33e41f88183055a32ba084c4450016016402a82130b62027408486750d02030c36986470d8219344a98cdd0af24c9c0f58301063a095c6d1859d194a0a345de88c707f636b432a926b24ce153c3bf857c8cab33cc6c381891986098e07482628b3b030c2d8800b0af24c9c18e8da30c8e193492f840d1aed15e60618dbf0b920d141a48dad031633ca222c00b0b62030c4b5815d1b7e4a7c2e483491b0e25ac6df85c90692088466f818119ed09be6e782211a85002e2d8809d021219d434080c30c8e192c1378dc31b9e03842bc800b16ae05742228ca1253e12b468593bb0cb22052005c26f0b3a36f42d889510186027408486751b8603846e786810c8e192c98e8cd900624aec4028813103a111425684c900163282137c09d021219d406181ad26960274323864b04de12b4222426f813a042433a80c31286042404e86750d0216c4497859d13462544061814f06b627bc3c2826f13c2201402f881111664eec32a8cd52926341a32ac675144a05749e48654944b335c26d8cda93c32544061814f06b609bc02f88b313c11e163c2809c93df042404e86750d0216c4497859d12a2030c0a786470c9600c4402805f10222074459800b16ae278604e86752792327a005c5b1013a1cfc051800b023a0c049a787932625268e4a880c3029e0d6c04e8675007a191c325934f088a019c2648bed04de201402f8811116614246dd8c9f2776342405193d9000232f42ab920b19d909be0188033005e09bc644495193c21abc6754943819e21bc5f68089278d16762ce809c925f0274323929b0186027408486751b9203844a9814f0d02191c3258dc1008a24bc652802f100a017c40888b3269e111403a84ad01464f64284807f27b6330a497c09d02121e16323864b16ad16c604e81090c8e192c49785b10f0a2d5c6524785813a042449785b10e7e1e6406189a30cea1a04323864b088a4a6c25684c9193a328464f8c95008a1e2431180e112863acc64480310f09250e64e804519421d242b68c8b0aae270c9f1492f8da61d2c32386c10c921934109892f044a089c110821b1abe34d46a681eb280e27bc7598fa4925f084c324864d1b12088c10c821f1aee35746a4820d13de3acc1a945b18186268c04e81090cea1a042d880c301b20274323864b269e111494d807500f612b46e08045125e503c99a478580be196645993c88cab335c94f8d088b631cfc3cc93208b3b191c94d457981860274084867512a1042604e936d0211110611d90c6845b1b2436986490c9a08b4105820d21320d1407b91aa84df323c4b58c9482130274323864b0d82042436893748213030c04e874b0c8e193439f844104de038406f886f1b8a370c6b6808924be02bc6a08d97021215e466b832f0a860c3451c45798882304412d81171b8a))) (q (q (ReplayFast.packedGroup 6 0x1ebc29149f38e321c4410549f1a6f61ee24f7c013091a43ba0f1c07b09864e440f1844685530aa403b807b0242049c01481e508850276022809c93770b944dd49ed8e9a42824f5c6e729a127a63ad90568a471dd429149e58b6e3f5a4f1d4d515c927763d591c693b70ea49cd492789fa249a4ebc64d15fd24fe3af893e915b1c1c45649bf8dce562a4dec6e7206526561d48994936b1b9ca3e49b381d64d82084c46b021122361f4888c88b714cc22d49b1853e47424d5c29f2385269e14f92fa865f0a7c197432b853e0caa419c75f1065267e14f9452933b11c496c46bd8f421af24ccd34f21351e7e3cf8ef0932f1d8489549958ec24da238fc6e30e3d264e37094b89317004c24882392215261e330897d884e4f324afc29f2715255613b9418813b038404e494b876a29221acd215296d0d461ac8351021e5132497d20524960ee49d39176921f0ee48c146b78d761adc3d0852d1d2254fa46cc01302e61b3425294ee915f060c7194897831e068477b44358a9203f409f843490ab06cc85f44bb90b212ec833432d853e0cb240dc013216243623e5c08927851ab600989e28d2f410c562466987620ecc4fd465f883e11ac21c465984661d3c32f86ac8b9300bc06e88068b3b27a437c899489c301d403986aa86a7004c352907e85b300c40178de88537057c1a942678dc609041648266850f09141d2950281570094a4b406f8df60934055828a80db055cacb829f06e901ae1a38907053e565a034c29f05e60cba01ec5050a022e4201dc765235d00e6009807d02f608e43ca4037802603dc83f817b0f29006600980492229005e3ad85bf216a51a200ad1db229e523a009c69711b200f401b801310aa430c3f2803c802700e44f89053236a00f401b829f103600ec3ce80150026005c00c8247074e0f3403482cf135626f44f284e1217101a601e83a713e227bc4c5403b93e200f401b83b3058e1f943f0803915b621544d5829b13ad00e601e87e51362225c2e4828707d64c24009869700d2031416c8037053e00e401d906f076e4474035806d00de252c4af83d927dd0b6601b829f007200ec83783b70d2e2cbc4f98996850f00dc14f8039007641bc1db82870d2e0b64597898685b30a1c01b829f007200ec83783b7059e0b1c4cb4287a0a601ac00a8133006e01a414f8039007641bc0da80130d2e03141db911d00da01bc4a5895512be0f4c05d8e691c96388c1c781811c7500f62ce897c806f167434b8069002600ec036899313da032416c82dd006e1a1c143899f13d626fc4da892f007a0b3c4ee899903a602ec72f428785b20a1c3f289b2850f00f414387e5132d0a1e3f2803d006e1a1c497869700d201b416e89930b3a00ec4ed8b2f078e3f1201bc2d91326167450d803713d626cc01e8997224e22bc8614037943600dc03682d91326167403787e5136a00f44cc912713ba196434c89a6807b1a5c034806d05ba167448783c1050d00de01b869700d201b416e801313da03242ce82cf1cea1f9405d89be806f00f41e4869700d201b416e82d91326167401b803b13d626cc49789db0dca449c4cb890f0df60a2c4d8917d05ca16d44dd403d8d2e16744ce801700da1a5c4f887cb041600f403482dd002627b40648669059e39d47f882991fa119a634b806900da0b7416c89f1132600dc01d89b313b6449c4cb87cf0df6446a01ec03b007a439433449bb8eba0eac87542d993da0b644dd859d0fca26fa4cec99f0fca267216cc2d914371a5c46cc99d0b3a1a5c3f2899e85b3167450d82d9132e1f944cc42d980d21a5c0368a1b05b201bc4f684ad0a4227c400980c9003200f412091b508c2015c46c8a25058e401c2718ffc944b00dc01d8de51cc2097c73748d98dde124c4c9859d0a0212bc4f589e50f3a1d741da88d90f61286e4f889efa2be1afc4f749f7859250fa4f8c8970b9127b644b90530b9327b42ce85c89353063c0d08eec934f1fac4f84993934e16743f289a885774bdc0e982ba93171a5c4c3898b0536264a4f9c69713e527d626785d493e72cbc167898693df1a5c0348037007601b43678b5a93031edc37c83be92e31f243db429b848e0a6a4b2c7eb21f22b0a2cec59d12ca1fbc4b849778ec247fa02bc0571d163a3c26d8e888b3b225c4c089770b3a005400c806d00de55f48da86a720e214ec88487650f4a457c3e686bf0d921ee44f0c3410e9e0c4c89f490d8a0224324bbc9770fd625c24ebd1b513c919d6374867493ab1f5c62149a389663fd24a9c29f20dd250e3b287b8925f00ec01e94c0921f1a5c0348037007601b437d824b16b52406171886e915f276c4d98767007600f4379866c8d2f1a5c44bc7db12e120960208824911b48fc17a90d5040e2492437c63f1871206e36d86e50dbe53d44ed4815833a065477e47bf9cb606647104785874e558a357cf3d249a3bca34bd16b13011a2e0b58681a61a168233ac63f1202212c8a846738ebe45a2338c4610ae1196601d803d0de653d433487670d55195614f82ed0d0517263f289f28b8310cc82e45b18e6a19ca2cec76b2ad515e602580470dae1b341614545a7b21374457444f883e017c44e92a1089d10ee23f956087f703ac24084ef270211821f9c3db079e2c721f0c347073f425c8af83f486c3414c8da846486a7496414f8322855301dc03d81270242) (ReplayFast.packedGroup 6 0x1d943c980090d3207c63b28793090a1e5c11d93230f4a414c3e683610e0e451a004c7650f2612143cb91b52315000e6208765186e54543b287970f2608ec3d2831d264e000c9cc81ed0e9e00ac0138009120e1f32004c1b92afa507c29d400398ca0eec3b2879702c21e4c11d831d06ea245c19893270f4a22a40f889cd0efe193c34c866103ba082c0dc86032afa18b40bc87cd212a0f8406780e718d200247668ecf1d6e3aec70d8ec91d4a11d42aa84e3042e0514001400980123a4c82381a31e5500260a5854708ea313c46388cb110a10e432f80091fb23ff410b937c98d33d7479181951d1531963b28797063a05843c9823b14be1f320f8c7b7233e1eec37c831d03e131060768c40986f273461b4c638eca1e5c3c9816126365454629c3b92a55312e3b28970988b152425a8a7298831d9461dd0950f2d27363b289cd0f2d30e6a4d874e986f1d943cb8793047605848af87cd0d7e1b3c3dc828b14be0dac50b909694cb3c8c74581a32071297e1ba83eb077d00eea98803a85c31f5c56f403b85da2944170803b141a2a7489488770ffe25cc17882f30e9a297c55a85cd16b1297e3a1803b234e53f453c42e195820bb417787dd2a562b7a01dc2ef0076298c137c7ef14d100ee1778c3714de29a401d87eb14d500ee177905314b609bc5368743234e296453485012afa29841768a4b14be299452e87a105c216f4296803b0ef246d45334a5f85de09bc536874321020c4c3cb89590ae6160c533822d14bd30de17787db14d109be177826e854307e42fe844d054130d629791872b0d30ce2c1863890d70a7c32492f889d318d4318833f82c203d43564319853e0c62150c0bb0e1e0cfc150886b0d7613a25b0c04716c125ee244878f273225ec3a74c31883e220c44592bf08a12f8601080c4855700c45f0426d838a0aac025848b0cc23eac1368a07273930a60b18590902b060c40a4a058c8e19b4a6b8027039249da3d7c7af1409309e71d8f3703123b6251fc1d322a244948fe48338ebe1d8c51f403b8ebe18fc41988310ae6238401d9066825304a472c818103123912612c2470dc242ea611cf630c4e3d0a610c0e900f92fe6531816b15612e365fc8b8d187e17cc62843578092012c1ab4c1f809608bc03e443b887654942234ba7974e452a15dc3a90575304e3b287bb226e175222cc45d08b2464a5f8c5170a2a01f25b4c75f0ec62da25d3c56f17e21e4c22e918a971b17e461b46018bf2180454245f58be217d45414b398c4e18948234b25967214045924b8b8a0a13fc5454b89958229dc2808a8691cb25dc472905c807b00f45c68ba6807b00f45c585031711300e60187290e4a3da2601cf4f0e463d525ffc725200d2fe62f685e70bc630ea5f8d5170f251a06297868097db1ba48c04bdf896228d25ebc5eb0bce2fe25e7c5ed17e12f2e5e586250c4e40b25e5cf9d0c423e6a5decee90312391a03dc07b00ee16425dbc65308ee49a25d8c2b322b21b625cdd2b71f5627625c8c53121192e1e14f836b0f290e0e17283a307052dfe29681aa96cf1d9489b4b2380e20dd24efc3d505c61e84297812b1232219c91249d985da0dac19649a58d124832446c52d092a10cc8fe8fcd0586239c30488a5096d0b0e219916723f909463a1922c840f1c5412883e9040e48fc446946501220b0a4cdc07923a5264674781951ebd263e11a823b065921be172886e931b49d45b38763184925ee213844292eb130c21f496f805e036c405496985a20b1c59148d984a248fc1f4857911b1258e32387670e9d258625d921123352576018814701be1fe24acc699129f1d9c3ca47c78e0a1f1a4a3c63f061a0c14a3f865a914f52cca5348a18f425602430c0f10a4118ce04581748b3b199c319426584ca1f944b7426592f609944ba44b9805e00d42de84950dc212e45bf426584ca25849fc802f0066218437c86f10b3a26344c889bd131e55f44504861928e1d943dc95950b9a16d4a988a1912c60e84019803112b221844a748a18fb6266a132c96104ca4fe44ae4265805e00cc01a86ef13b216f44de923d1142229c45b885116fe1d8c4b483a104ca09a41688245135e0ee44d24969a10225a24ecc76513b22e443dd49d9805e00cc1d089d923fa23a44288b8693b32e44aca919f13b21f244ef4b918b9a258a4efc7db13bd2e1e13282d112dd2186172852d0ec6530c430831096ff14b4a614b77862244d41344b4787620e9c5a348a982ba49c2383c15700d506f606d8217183e06f2116c777089a1c1c2f784970a5e22a42724013802608b25b0c0131805200600988009397004c4e54b5b8026515a17ec01305f90956009825485f3004c17c4b598026511a5abc0132a712d4600994ec8a6f004c29b46b180261ac25a6c01321952d0e0099104965f004ca004b1d80264ff20bdc01302f52c56009907e95ff004c8964ab380264442494c0131251289e0098eca944b004c885491180262442253c013094d286e00990c8940f004c86248ef802623ba491c0131245268e00990989183004c849402d802600b203ec01300f922b63d587a902f121e643c88ad200a12c47fb48ad896a268a43cce051c0612bc70047af9402282c4568a068e8f018c0da444f88d6113a126c28d049a092c0ba420f841e4754117879a8a471d243a3874111810f8e0b583e310f2)) (q (ReplayFast.packedGroup 6 0x300c0c18d0a9a231ca46134d0d882a3e32685ce6f0e4a3a52683c723201934168028725209534060c181810e5238ba67dc72919dd33e6073914497b71f945ed4cf781d200e2679d349124d33861dc83e119c133be77b8e55032a3d02660c3c7078653244d582ef0c9233ba457c1811e6104a66608129115e3962677c927131e1a9a493d331124e1c946b64c7b9f6e31ea676c1e713b133ae0899540998b3d940c08f2c989f313c6628e3699d351148354ce79ec206347714ce383be331a65dc48929f652048db942112c632eca6491ac99c30fc44ec82ed2a8d337ea198cdc94230f1ca188e990e4247641678a110521337636086d1099933661918f151db9135636086d109a928463348a11075e291a66ac38f0785334e334915a91df1d2c3a488ee965f2cbc1954ccd9dfe3efc0cc8f4882a7040c0a94ccb9cfa40840d18f189993019c0318590807f010401f4cc7922e4ca2662c18d1d35330e03a80710b291aae24886ab00ee1652660c1291dcd32fe95c92410b2932f6244842727ad32eea2280aa93e707144f94c9b993606340c08f52997315245324cb7a366134213ec27d22610dee0b2837a996705645ba4caf8472308263ec7e515892e963c28ba518cf0ec45194b898d821b4c1474b758f4e4ed2058d3eb01612d7e35f953a939b31f44e64ac997122e2c2818a7088cb2b2499f428389061192139c27305052d7637d84d2969303e49d141c7838e07ba5a3d15b10f22dd259ecf59205e06747424307860e32bc761830b1f950c1e6578309060e3ad259bcb47074e2d22346c68d290e319a598cb5316d62d7c1168b5c96532ca45988b3d045a2cda5d2ca67173a2e541168ba4995f3f24760830d202132b613a82d68fe345d424887f0995300c401a802f1bd5324698292a71921036606c8ca89957062c0c48e84807f011401f49cd939a3a7c0a18eac81b3037c06c4ca981b2038c06d8dfa994f329c0c081871e69329e775818d1ed920567a08fb503323bda231c4f50906118a0d0c8150341320e6418e5491df04544774ca5891a4b32651cc4f1d051abe3578181030e3cba650ce4103123b8264fcee9112f064470f47f18d561a8c11a94f68e2f38bc44b8f1e88c71c5c27b84f50946118a357cf67031a3b920d0c6af0fe238e40d08ed6993b1acc16b4c9b9db2061c7884c958302062c0c68f5a98fb051c63e4c9399263fec2359000992711dc2388ff2992319343a7404b809608ac03e440988123852647cf831e9e06047854b398c262ce24e6c149028e04fc7774991939a2642646c473087130860238c20902b1fc440a818f0316387a645c7231e25322673787231ce9321e4d3952a98e7381c3918e0281b331cc06c80e11c0531ce6fb80dd1f0503466398e4b01a237da069c0d31912321a640cc811ca9322606e80d71bb9321e6fd80d11ca9034e06c80e101a63792590c3231641320e77b81a31f69320644b8f9a98ff06240c68e7298fb05340a08ea281cb011c072807c984f0c8c6134c7b9f061c8c7c44c799d7e1c8c75d40b3890e02ca63ace4b1dda068c7c34c7381b2034c6ef4ae985a20b3c57440b381e202ca361c6c30daa134a573c2d1059e2b9a638c40f1f152c963ed93d29643384c75481891d3928be5178b25164131ae026847f00f931a67218c6583123b92053c25f014d318e48b91d8807f00fc7164c5381aa036c6ee412d81fa04b2627c19103123cd24c4c2d1059e2622059d3a3016531063948e0e98771ca47684c378ece41b25e0c163277d2efe36086d109a10c6e14f831b0e9d198e33184468e0f1c1c3d587a707e9297e52f8bbf044a085c7e94bbf94be3f3c10d8fe294bf086411382231fa1273610d82271ee926467bb82191f21261e56d85050a062efa4a2c02b28a922a692e8a33074a27ea40acedf1e7a062471f47f18fe2066c0c281971c411fc63578183030238a23dfc79506aa478c0e2866c8cbf158c9d94323801a20540c081871c6909966f68ddb034637d20f8c6c90eca0ee41f090970f2a27644c3951e801b003440a87be801b38e476b81a31e8d00263b28003234e06e2001c1b920a645ac3e692510eca1e94004879702c2457c36483230f2608ec38386bf0f721dfc8da826503e255f462089cd001a000c8e781b507c2478c9cf837514be193c3a78c39066254341a282570a521fc432f8de11bae37646f192b11bcd197e258865e8fe3195c5388a59035629d232fce8d1cd63a247208e191cc611e40a58045037915be7388ddf1c2e3114735400d801200321f0c36b232900363b287970f2608ec0b0800d04ae457c3e686bf0f72297c1b58c52801b1d940dc87a507c21e5c0b0915f0d920c8c35f87b9236a07c43e687932afa00340da91cf23c64e7c631864f18720cc405c81a3032a26447558f6125623daa1f0c7650c5625c2006c76507c2312c2b7800d265915be3b2862b18750f863b283e112e112167878f071be2311475043e187c203cc076807300ea000c3b2877f0f821eb43d281b90c06414cabe862b22be1f348da879718c607c43648707064a0d042b791b7090a1ca47838ea10a8e3c32242c7f1128a204424284df17e617cc5fe44859e4a4acc6f943e18006002403a87650f2e1e4c99180f300e61e9482987cd236a1c1c0f8856f153a1ca47868f0917823c42001c00300134ef462540038006) (ReplayFast.packedGroup 6 0x7b60f68c7491df309c3dfc2cf0e4105f60e4905322be000c06992c702fa31a2068c8ef01a10cd63309152855741e48d941c98f4e056409a8029021e04346ab417da2be1b243e687a7071e0f04a898765193602ac0be945e81a71b3435f803f20f22f0465b403f8c5618bc96340038006072482987bf22d648ac8da8283257249042c887cd04c6414c2b7915f0cd21b243d38b2b007e54ac0bc85a92afa3c0c73d84091c9e37f46418309166e291a01fd15f0d9e45ac16b86bf051e08c44f987a70f9a1b2495c833504ae490413190530ade19a4a8683951432230c2ec85a924ca102473d89cd01a600fc7d18e4f1bde37f44c8830905552cae174957d239d0cd68db94fb29020cd44b194a1071a4de219ad27b06691efe0e4916b20a61874334c16328e1187695c9241206218dc2c8456f8c5214720f6cc7f29163c420e4c1c9000648ac829916b03da1e448bf8e7b082a105c63a417d8226258c0be85a928b5121669f8f8a866b1224a7d876718ca1e52148d22b20a645ac83c851d1a0e466463d8d050fde18745ed8c3b19722caa0f6c00322be1b2436786bf0f9a1e9c0f687652b2a1ee48848113071e0efc14582331a8209962d4923283db07243e6800322be1b2436786bf22d61e9c174828d03da176c2ec86290b5228441f88f031a9507b68af86cf0d7e1f3400182e9051a072491590530dea162c31b852101d6284445482911c9e1c9465141c983da1244614862b0006457c36487a70f16044c82980090f9a48ac35f91b522d61e2c3c893e70a3e058c0da82e9049a33a48f1948129ae19b40e481c50f7e09946658669168e456c19a84850346401a132c729090a15bc0d1900b1ff2340475e41eda0a6147c620800327ce00240b187cd2456457c36686cf0d7e1e9c0dc81b505d218ac039828d1a0a32ec8a185ab0e8244f461d9431188a22a46ac8a648007457c366905304ca1d043b285b3000607b468c858b2062176431b4d3b830e060c74d4d1983da45ac03d907905b907b682982650eca1e2c8af86cd0e8216cc2e9858d0b16000c3b386cf0d7e46d4141916b0bb2450c31b852122ba04a4039813523b2009c90e81ed07820a2c6b345d38a3a174a001d15f0d9a09943a087650b661e2c0b1947120a6147c001862b19b3450c6824b298fca0b3c5944c658f2246dca7d834122a509968af86cd0d9e1afc82987cd1a32162c2c68d3b0c5618a46af87b90bb216cc29c874d236e04d41ce8d6d055a09943c88bdf801a31943918ca684cb414c3e682ad164200341918c65194239ec66c826506122f7a6b6d15f0d7e1b3c14688a91f1635963c888ae9abf346469d86290c56457c364916b1abe00e40748cb3001a31943918417194e1e4473d4d5f9abe45ac68c86571a7618ac8af86c9196635926afcd191a7618ac2c6858b22be1b342ec85b30a7246dc09a91b522be1afc8b583c1078e48746af8d698e423596167820c9abf1634461827500721e5433691e29a7734642c6858b22be1b2436686cf0d7e46d4829828322d616bcaca91431abe34ec31b852101ee03ac1468d651acf22a473f9025203a3f9c2718ae69a77414c8b592510a3e357c8af86bf2b2a1b342d791431a32163436486cf196651c41468d3522b61ca43348d3a807316342c580389abf457c35f95950d9a16bc8a18d190b1a162c36490531abe18dc29080eb078235963d3921d25ca04a26afd15f0d7e565436685af228634642c686c920a645ac3d392510782487497294710e420b3c69a4d19a0a6147483c807b22be1b24366916b1ab6176c0048d191966032c6344d5da246498a6add15f0d7e565437a4c9b872a05e2106cc9b1df1082e1068917041534466888f0a9ab31c8c3948fea9a97352c63d4d5792c6517a6aad293228603bc6824d539a4e33ec43c4d4da39e42026a0c795062a350217dc2fb005902c631980b10ece044a150c3e5054102c604580b12942517a30eca2f0c3a2f6a4f0c9e10f29352e2088f8a89a7132c37b919f09a6127422141f783ee2a4a1d9d4a313fe0ecc5364cef89221e52629c5d718a52d7629d89628df7132c96a86fb16ba0a2caca849d2532314e2dd8d0491df037c6294089808e4b8404488ee95e33e2c3f78af098fb1afcaaf46f58fde31f213bc2770de931966778d4b030631926a5ce43030238ba19ace2f1cf20cd47324d4984323f526a1c765242d341e24484470b221d9c88045458e461ca43138ffb2002151473a40039852000c24885d38ba6341a67dc41919f535063ca8341227934fe208840b1ef100e601c806505b934f63b287ba9a773c6473e81951ead34d67388f0f032a3d42156c2ad20bd322e3f587e515c122be63d8c03030222bc639c729191522be63d8c8f0e4a22ba346c7e50d1931066398725188134463928f3098f334447d94c3b98f21c9461d4d339ae21c946e94d2f853e0c7c3ca4d278e5221e2683cbc31a0b341c6824bdb8a3a0b3c43c8bda9a231ca47c24d0d8f4e457c364829a9943394c6508183030238aa680c549095e29ca634cc271a2231a267dcc7b1f061e446864c6999f63404634454589621512692c27b28f5322660181831911341e3948d069a4312342934d1985be0b7438c9202915f22bc6014d158e9e1e54189913c998b192432391f7124d1a5e564851d1a161e2c6598cef198a187c34b4d0b98f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe48b589cf098e4bac077894f05ba08e411b85450e46102464140398162109c058800301de4a4c01c915f0d7e000c03d80b11a4a250c2ed407b929e102c2cb84cd081646d42cb86ab095a000c058894f05060ab403d84c302525644482854501de46d444982770d1904a60948b21064600346508ce7086a327a2cbc40b000602c44a7905301de46d415684630c6e165c9498bde8817000c058894f20a601ec246930b00725644943916b01de0b7411b8e7b0812102c72740398b1a45ac07782d705ba09ec11b803880f7000c8b580b101de253c31b807b05b902c682980030162253c8da92870d561872266d39303e318dc16d40b1a0a6000c943915f0d921f344a787a701620cd40f8861d01161e2c089863302ee0e542d49264866b131c2b741f1a0a6000c943894f18d102c68af86cd20a6000c94387cd129e02c42c6858b03e20cd426685ab0a7223ec30e879104c91336449808b22be1afc3e6817702f2473c9d294430466099219ac003129e02c431b905309fa457c35f95950d9a46d4943916b0ae616bc5948c268163414c0018ca50d2e457c35f86c90d9a414c00192870f9a253c3d384cd18d233a40f8945f112602c43b6950d071e0cd4a214697a2be1afcaca86c920a6000c943894f03e24a4c34b494f8aa2000a01cd16b22be162c01c86cf00961d0c1aa839d2a55241643882da91e70f0c1e0828106590c1e18387e5166123be2ca848928f2457a461c48d0c5e4b32242ca81151e16fc54241f183e241e2132cc71090907c6078863681b318ac95e4003800603640f8815922be414c2ca848911dd07c60f88003084d07c600180d903e2230c16d41f183e2000c8da80d90d56099431b85110c3a45ac8ae48c38ba2322a334cfbf1cba138c7d7461d83da1c942a2cc4f294914ee2f985f71505118e246903081b3000c06c8427a2d632fa156c2ad22da417a1f0cbb101290aae6538ccc81b3414c00180d9052312346618520851b07b420c800c81b3036414691d9122e414c482428da0a6000c8da86ab03e203640018cc322e222ba132c00305b503660f880d9000646d4231828304ca056491594370d56165463d8c4108d215146854265a36a000c35581f118f610640f641f18006058c66181b483bf077c3928ff483cf3c2c80381a31cdd0796829852083bf3fec394903a82fb03ac29040d393020f02001c7a720a645ac8af86cf0d9a1b24001829f196605f48bb81e52a5626ac4a982ef073a512408981f101a623bc0f3842712f60b5c29d81df20e62c744c481ec83e3000c14f915f0d921e9c0be917703ca54ac36782ef073a044c8b590532892254c4d583710f221afc65991b5050607c413282d723c200ac29d85a9051a1c8416781ec851b147c6208c3b1a0a311402b8a651a4e29c2132d15f0d7e1e9c3648003053e05f48bb952b0d9e0bbc1ce811322d6414c4d5828d0cd2099430e41e79456079c4bd41f18f2212248db94fb062a50820f2c17d000645dc3e689b12a51078618c8427055505f6829915f0f9a1b24001817d11de1224069916b236a078416b81f10b1a4fe41e18cd52a1a26ac1778a1f084e14eca2f8027003a008410880cd03ca1ac407c93a483cb263c1b881e5047907c68b581e105ae414c8af87cd0d92000c14f8cb302fa23bc06990792366032c0f88cd518d10786829915f0f9a000c0be88ef09121b3c35f91b522d60edc0f08cad13b20fc20bec00322d61f340be8cad05ae27641db83f082fb000c8af86cf0d7e1f348da817d0522162c0f083c32afa473c1f047af8e5233ea1f0d15f0d92000c14f82910b1a2dd40be91b50d7e1b3c2c581e10786002482995950ade359414f879522be54ac4ec82ed06aa08d44f941e1853e0a2c18e81e103ce1a9c3ca429182fa000c8af86c90d7e0f841489595169616a4643429187c241e48a2807b02fa000c8af86cf0d7e46d41e185db05220a2c24888f287c301ec664817d00060a7c8af86c922d61f348da8d5b0bb61754a988b4d19660f84a958ce119c60cb20bec003053e457c364916b0f9a0e3c1dc83b7196605f46b4800322be1b2414f8cb30d9a46d4829916b0a3e494431585af2286341434387210f5e0b2469a417d80060ee42ed8d5a800705f4829915f000623bc0e4848901a61b3c35f916b24820b5c2c888c3145608c416e8c210a364e2496383350cc2172ca18817917bd230e829817d0f9a000c8af88ef091245ac920859127f20f04156950d11860ba40e480d31cf6105c00642aba8be4a644a7417da0a645ac155915d0006457c96382ab0d9e1afc0be828d20a623bc06986c922d61f343d38991019654ac0669079004a008445485cb28be14ec7c5876706810aae8af86cf0d7e05f4146800316ce1f3482988ef0912034c36487a7139a0aac28d8a11115254ac7c587910f1e0d04513836d197a007c0f449cd9322000c8af92c720a623bc0e480d3139a172c0bc8c68939b457c36786bf02fa0a340018b6720a623bc24480d30b22059457849918006457c36786bf02fa0a345b3905301a628420bed05322be000c477916b02fa26448ae92c6932345ac82987cd1322273483c93f907812736829916b019526463d3838d0196033483c80250042172c5ae945e91df1b3435f8c7d09a218a4155417da0a6457c00180d30d7e1f348b581c902fa1304aca82e911dd) (ReplayFast.packedGroup 6 0x36c3928eb11f5e3ea4084844f112a05244088f91014e08cc7b9400182fa15942b180390556000405bcd210a3a01cc07584fb0bb61d94884929d1a2900062c3803905564c940be85650f1e153c25684c5098230dc654841919260f8400080d1016e05fc3ca829f036218740d7900f032239d20d7c1af072518760a3814d1d710e4e022880500be221444e839283633fe40c88e6a835f08841138a5f215e3f0a000c565192616245b082130ba613642b283e10b0e153c0d781b1008a32a40008805089e20440518e0087c335ac7ff8191032639b41f08fec889f011422743e18ba603ac27883e08727107c95f8452855705f436a88ad02fe442437a417d807205f4155839318f50aae0be803905560e4e37d861d115a13142e984f1012213ac4d983930ae21d0467546fb8a3a17542ed87a90a621d943da85710226165c276954085571bec0c684c682fb05f4155481b8e4a37fa3c7cd2f24b11c1e2ea905b0a391bee6398d108997158c2b2842d118509de13b8d2d19ea067c68f44b5896a132a01cc03912c91abe10687290d5d1b5663d8c03030e131a362c7a70d5705642b0465f8cbe2a1c2fb8ab08cbf178c2f58a848beb17d456385f9156117d62f185ed15751586971865f02650d463a683508a6f389c72740a781b6029a191c167064513de1a38706895f17b45eb449d842a4a2a094c0ed025104b609f812c88bb121c4ba445b842a508a21ec49d087908a611489f2886b128c22d435786ae206a205c02716a100de246803687d30fa429b42bf87a6240a142cc050a022f7213bc277030e064c68142779b56061468741df9e0a26a4711818b1c9507262cb8178816f345c65881911ae900e605b88fb00721e440e480b718a5072605b858711e602dc0e484af0da907262c492f10392414c2e980390f4e05fc3c8861c839302dc592417f8f1e1624ac983432b2d02de01c878f0f8a565436280b70d06519c18980d2816f00e44e487c50f2202dc0bf85512762102c0e4417f807202dc35581df016e00e4aca86c50d7e05fc67c84f682ff565436286bf0f8a1e943c7879109e613dc2b2856102fe22ba05bc0390f1e2724aca86c50d7e1f143d287910b0e149c03980b70e9e3454189921501a502de2b092ec807306e498f80b7007202dc3558b24816f23bc05b82bf011609dc05a9293050a01ccaca8cc511f6102e05a82852b2a2a24456808b1aaa4abca1c8ab324c909de45689c92a6609dc3c58c52857f02dc2a888ef215210d415f8bc318f21b2c943840b030e064472242bf886a02dc2a888ef0b121e943b287c52b2a44249d886bf050a11748af8c690ac61b0c97782bf07e62cf42fa8860886b272437a427799be54cca3540b7816e23ec05b8531180e56520f0c7db04ed02de37a81e111de5654884919f0d8a10d422e91bb19f2478c05b417f8226165c0bf443591de0784aca86bf22be467c21a41e1aa660782361d2152b2d07864e488ef09961b0c66f85870df633041e3874d03c20cb247dd521164923ce36592cc91df1bd42c389c90a4e1474075845c9187162446143f387b20fca430c8611fdd230e02495970ac6272a449c7a50b12565c2b1951e854b0f3c1524861a93e3df23b6c9c90b7a29da0efc7911a0a314c25a89c903bd1b5628e86cba0a62c92355c7c50d2f1e9414d44fb8d961b5427d44afa866135205bc573016e341434384af152e2ac453b8abd0a5a19ca257cc790c26102a0efc4af1592077a346caef0fb22baa2facaeb0a062b9a299d45f253614cc2b845e98fde178656187d722e51176884919f2b2a272435f86c509ee13ec968845d23c510d626984348ba703ac8d945978f5647ca269cb6309a62a442f08a8489a7177c2f48aba899b0b3c51740b78b76467caca86f70df253ec05b8d5314e629dc2db8a74898f42dc5ff904c896b467c24484d329f512be61d8c45188110d6a7d8307084f1f6c53f440ba0161ca48244307860e412470884b1207d07ae140908b00e607aa160c2c10bea2a142fd8aa488134a1c97593b11822126caab43358c96192436886c91d890c1e1838e0b095e3832183c4b3096a40e2156c2ad01c2037c80342ad9f0e038c7da427798b62c2c5be8c5d1f822d92116ce49052e3d2a0f8c0eb233105f6392820c82534d9496f40b18f921ef2057c48d02f901ee0af90a28007457c00186c900731e9c14d4003a0a600e463180af197e46d4001807b0072253c05786ab2456318c49d8335039102be03d8003007205644a78135021a043c01080272456318c49d8335236a01243d3857322be258c36686c912464ba4659829f0eca1e3c8ec950d039202bc92f81c101621e1409441c998f6300c6858c890e4e34ea094cf97082e404a058c723060d01ee01c8c6300f632fc058807b007205640248003236a15cc829916b22be04d491589cf0d7e1b3401380210f7a248c0e4947909fa1f945568ad7151e08b455c40b1800601ec077803902b24d9409a407b80720564058930700f602c401c815911dd02c603d803902b2000c8da87a70ae6414c8af813524561afc36686c90052043c08692e32b2a16bc4b1829f0f1e517ca3c84fd11864764a868ba511e63e2a03dc03902b201ec983807b129e07c203dc03902b2000c3d3905322be04d491586bf0d9a1b24aca85af25d2174c2c5886119b100e600180b100f6)) (q (ReplayFast.packedGroup 6 0x2fe00686c9000202dc62f87d3085502de9a2800c8153457c586406f83ae3e82006c06f015202dc1dd800d05ae3a64000925a816f00043f38adc815302dc2c380c320a61d9406880a90a6254b42b891b52ab502a605b80c30eca003406885890b0e02a400480be818702dc0068001143a0f040d980c30a62321a061c5d702f216ec0618f44819705d40d0400d801a01be0008ac0801b02dc03780e52a5e414c00080db03661d940688e990772002482985890f9a0e3c1f58089001a0dd403980ca81cb01bc05b80012a5e039403780b700023a64829950d236a1f3452883c901f21f9c62a40f98f4214b43f38c0b167e31dca7881f90c821de446b910310ae2db491183b71621036e2f185eb17f901be0378001153901be05b806f0eca414c2c380db0a6254b48da80d1294219c206dc0b700de1e9c14d876500020344004876520a6153c4b891b522d654ac2da81790662036c55a85e310a9036e4d78ba31726299c58c85e3036608346368f471d5e3bf416582cd089605a409f8824811345347f084171f0d01be04480b700de443406d4089816e1f9c1d0800120a645ac04440e58fce30ba06dc53101c901be24f85310f5216cc1e083c3053e0c6403780da81cb176c2d540cd879a55a2064c37100f902de05b8001246d030e534816b156902de0008ade811330bc59f8c5f175e302c62a824707be16dc0b588a68047008caa7400180021b248af8089000100de15783f68003000401b80b722d617a201bc0370dea0004052916b271a565201bc001006e02dc8b580370bd103068aa86b2816f490495c8598806f1bd43d987a5006e000405b910911d608dc052916b22be1f3465689e10a6232f44fa40bf82f2029a05bc5870dea1ed43d98001016e175434180a522d646d43e6952d195a43d41c6866d294210fa05bc6f50f66458c00085890b0e02a43d28a1d014a1f348e786ab014d02a60238cf68137128406440998562417a01bc001091a4b3c985849b01321e9437b803709e209f464e40378002123498592cf0936026405480f7016e123404d80370b3102de032804d20ee0b72056c2a3055e1b62054c6a52aae490201bc589006d026e3b285988133000424686cb2615025e0ce8e5080030004364915f01131f6c003407b8fde0a12000c1b90002259201cc41f08d6114a000c0010f16162401c807b011222b406d81130baa176c01280990122025c0b985310f6a1b6404d80d10ac246e415c83f310c21fbc3ed8b3a814b1fbc3ed8ac6813714c424885710cf6500c2309053295e0fdc3d781de811301ec000878b0b1200e404480490ac617543d486830b66565c049c4ab16ad022603d80390baa1c1c82d87af1592323a03dc0010f161624248803901520224262807b0d4e2d8404988ad01b6502438a867b0136158c9c186c3039221ac072409ba36a02942e791cf02f2437405640938112162403d8b610072130425e80010f16024c2b18565085a0302049c589011201ec5b080a680f700e4000878b00f6022426280a90f22162411a92c120a6024c45680db00de5024276809b0ac64e0c36189d9077d026e11782350d3a15c43a6898f06aa026a056c68d03d9026e3f781e0812700e404484c12582000403980650f1601ec25e84c509224c9482d85d70f4a024c05b80a6812715942658093282a026a049c4eb0126132a053c323001a2ef40c68896811300043c585890922022408480a90002124404486a70f16162401c81150092158c2b2807d018647b43d288930d86565c3a792a7077e06ec056806f019a03e2044c03900021e2c03d82350112158c05380db270607242cb806f13b2458c1e240a780021e2c04480d10aca158c11a807300ca00e4054858901861e943da889325d2158436195970e9e0efc17b806f140e132c26480bf0516031c12483f3167a1ca44304089800200e43c5807b02fa029c0448c68814f022c06d408981121024053417d800200e43c580a9022a036c2998099099e13448af87b5164901ee03d8697014d02fe27a849b09e6133c38d9179279902a6000878b0f22162424880390d421a64379817d0ac61594068843d015202fc2608b610cda030445681c90b2e0c64072d163078102a62c4804900fa039405480db018105f637980010d421e2c01c817d098219b40bf88ad01b600940119409280602942e78d4d02f2552486e81e882ff00040be86a10b122d84146417d80021a843c58589092205f4634810981b6022c084417d80021e2c2c4849101ca042408ac6af041a1ca440a40c18ac6162406187a511261b0c46193ed077d02fe2c4804900fa158c08480f901861e9446180c1017d042606d80911691036e456811302ee05d41c88682817f158c2c485612b2e230c4eb80bf01261c741ab40d18d8a1f3205ec7e90fb22b8a05bc4f1098210d4262849b20b6175c3d284eb012a024c95189dd049e2acc01683bf05e60452053c7a90bad00060008964814b15c429885d6800306e42c485870072153c0be85630aca000463d80b70f1e31ec99284ad098a12f42608c37213a029c0528df71f123e1c7c08f7f1c96138c618881327b1029640d87251f5e3ea472e86690212225444188111032029416480bc814f31ec2e98b6109e213640538d171f123e047bf84eb083e042444a888529b23dbc18c8273038d029e10982d91036) (ReplayFast.packedGroup 6 0x14c005842f19ba0494aca89270135030e068812500a636040298dd3001610bc323873f0f2a030c0b98d4518b1026e08a809b183903460688012824b1cfc0ae84fb00260494364915f00a61b04aca815d274e4384324864b001a38243c8817f1b0905760098053001a1b243609595024a457c068815c82ff19248a1881703ee144416091330909057636887490b56002c0ae8511058237446ea8cdb0a924cea0aec123228634ca092c0530026162c005842f19ba33cc091c00b0c8e036e54e8acb086629e2029c013001a1cfc029815f0a0e4e9c06d80130d921b443a4862922be0cd42d98122801b160c00640db99de164204dc00b0c8e036a029c09b00a615da091c2c11a45026e98f80538026048c009879102e6191c0298121024a026c5654125801610bc1cc93510ca64d52029c0130f221b240b9877f0c92192c2c1915f1c120cd4003895100a60b042e68532824718a4006848d02c90486560809b80020292029c00b006a34ac6e38dd519b6351c029872302fd004e689809b02ba4a7c04d815d024a441c009896b0e7e1e4c2228121024606f436087b917121b4c3a583b28247057418f8123003a1cfc3c994630d5906f600580351b3633fc2c38c991a72358c6a8847504be010c0de41258136524c292812526960754369874b073a1b0439f87b9013625ac5c4800b085e1b4436084d114ee2bd481441d5a696002c21786d10d820494268809b12d61494323831f147a29dc55e934d03a6282412d83c6824b026c292934b024a1bd45604173801610bc3a487450c8e1cfc119831d1921026e2c4934b013614942b8840d0e96259c2d3831912aa0754a0c832f01f6096c0b98578881b1494005842f152e259c2d3853d13a60c6420681d501f615e22b8c09b0a4a002c2178a970b4e14f418c95910832274a04dd34b0b2e14943bf800b085e1b44369874b0c8e1b04326809b073a250c2b88b09065e497c26885a68137165c292809b0b4f002c3239527152d026e39f809b0631165e9a585250efe002c2178a971582274c3948dc319ae4d9c68445898c8e192439f93710f2504868ab80f102ba048435643b3873a0eca2c3cd1d029e366a2bcc77f0016366c7e38cd08ae3002c6cd8cd126ce33fa2b0c9430a6514f6005842f0a7914fe00385338fb6566a27dc5070f290f1e39f8793047618f418f83c721fa48fc27d41258d821cfc12d8125063e1ee2292c6390c8e192439f879326e21e5a1e3c929078d13eea3182dc824300740318120816f02dc27d8e4d032a3bba27dc18303023892279c46d08a246c4286428d851a308a276c725104d0006000800289b7183c7c344cf8ba21bdca4c44cb8b06481a214c765128600343cb4127a1f21782077c2271a910236077827101190496093812500e24f4216cc7410ad509ee76a90510a8e410201ec03d07a201ea04dc27b11d60b64ac640758cfa026c26880750851026ea80809b09a1132626d8e6c898b11e428488c9094112fe1638b02833b1a6461b407b80f60672097c127024a496409744a188f215f224dd0230aae3c72138c0ef04e212fa227c073164505960b2859088972f4c27f8bfc86771de4384833a885710ac60a443f8a3a0aaa21ec4930dc24d6221dc5530ab23c6a21ac96915ed10162028f8687a72ba459a433b83f20f4c171835d067510b63bd890085c31d9c170442b8fb6306a204c77507a21024aae441f8fd62dc2204c1b112790d8e3b2836283bb07740e543e78c7e24221f2c3c104c9032614f80c887c3109421d40c981921e5a1efc7770a560f163d182e50ec649ca1dbd57718910eb680f901b0aaa3c5a1c9d205053645da1b9c3730b4d00b625584a90af200b21c6c75f022d06c629581b086e71e8c48d436381a634f21abc76726010cb68da8abe83631d8c0d84285a96a21d20bfc14702fd076e1e083c305e2076c1964197832e0a147d0432b85463cf40d28ed6864745ac9654319801610bc5df42f7a81a14fc16cc2390f310aae15582d885c32514502428d8c4a0a32155cb3905550b6659c8fbb0c1e3ec2166c487236d0b2e4d18712832f0a140cb42c98916307a15cc2ed0655061615c81851d0d0ae67ad818f1c8d0a161428c951dd2064c76f42b18f1a1d3a130cdfb1f2609847c142ab8c42182c7da42a38332067c779428d8c423d0209dc10d069604ea142c18503023c8213ecbcf187e17f460241979e8e065c77e427394d22b741d68a0c81f32b2407c424f8e420f9c1f28a56845f2b944a58a128443290c56e83ab14d10396078929280f701ec07241e9853e4be20f0c3ad076a28ca0ebc75f20f907269978ac6838f1f6c54e41bfa87a28e20ddc765242906c617283a329c506be3d1886e833b01ec630417d82fa41120b9d505158905a60b4817281930dcc064417382e6182c3098fb882ff08845db417d8c36187c30b8fb082d3181c0b44173a09e18947de41698c2e187c7dd4115822a17142e38bc6822b2f8c2e18c2e82270b8456d4109953e16dc55b40f9971629e2072cbe509fe303205fc0eb0a4902de76d8e3d03123ce2006c0bf001a1f1400680bf016e1b2400085cf22be001c00586470fba039205bc0bf001a1f142c4800d0d821b442c3934f017e17540df825b0c8e000405b8c59269247d41b1839881cb307406dcc5908662f62068c791263d030e6e286271a51))) (q (q (ReplayFast.packedGroup 6 0x174474c81bf14f212043f58a7a837f17342e88273034e54340df840f08760ebc32b82d709020ddc24d836906ba294a24dc2c707b23f6c7ee91cf1e9912062e685d104e654340d3876520a61e5c3c9844f0d524c6c2908f3e887728c421d86ef092a1e8415f91b51481103e13989fb13fa1d8c171835d081e10ee74c8656881f0f5429687a1290a46d450541bf84e6069c54e8a73152a1b8424a87a11d3206fc50182d1149a28e432b870304820afc33a8a9b153208241f2c7eb153d0e6682a8a1286a7481458242f78fae2ada170d06b287247020f7c07903de0b8403c85cd0ba20ba43ed8a9d14f229a48b29055148654c450642e18ba217345378a7f15762a8c8b290552ac907be03c85d103de0b8417ac7db14f10b862e682e105d31f6c55a42e187b617e44ea876505c21ffc4a087c70fb62a74569896124761e4a170c859038d07be56f81ef05771fac57141ef80f217342e88273034e29fc5518a1314922b7c3708abb092a16d431c84fd03de2b44219930320b907be03c85cd0ba209cc0d38adf14fe2a8c5098a49075e07bc3d9863905a21b8455d87a505762484a46885902ce2a4413f85150a2e41c42658a2705ee1a84036820c857718e427e80790b9a174413981a714fe2a8c5098a49075e07bc3d987b5157612543d285b511ae23544518869096e0aec2178aaf28aa45d4265802728c250e41a993e504190aee524854f2462295c17a87930afe0b820f7ca4914262aec961908115a207bc0e98f71136a061c7e64273877609ca0d3c3b92586069a139d2c30df2092c92b937913e201cc1189116834f42044cf924a827712041b04135945a1f945144079826a01e431c81f7027603243e683232a5648141a383e48277414c8b5915d014d04d60fb86391d3201e43e6950d236a04d409d905304e654b42ec85190876069c15d856708c2141c01483770266490404485f70fd62a2a15dd0ad2482055c04485f705762a3a139d26b0272199c92085cb011210ec29d81a683c31fac55441a7956a1f7c55c413b8c7207dc03c91b5026a1f34a8687a720a604eca9685d90a32069c856815727ed069e230839900524f9209ace99014e414c8ae40c99916430c56e407980f205e42e5863903ee0324a508179236a414c60086670269032631c81f7282601e40bc85cb0b52032482981a6819352840bc91b520a61f348af916b0646161c1388c010cce0ba409a81ed16be14dc0f08aed04e501e631c81f720a63a64a8691b500f2103c0f880c90a32126a207d0b323221f34920838f04c903260f884e080f318e40fb915f0f9a0e3ca09832316be1afc8298e9903e254348da840f00f201c433380c90982172ca1c94d7262a1e6c8c8853719a607b2207d0b30a6e103c0f6449b8a8a10ee6458ada875b0eb421d849a834f09c48da916b034d138633390b3034f069c2708521091e4ae4276432381ee0c8a270c0f709c213b627681ec8277148c397813902761e6c4b193148a8b069c2d38783231215122d6d4a105b1169e0d387871cf50ade8ae82b70af1165e14f8797062614f2276c4ed0a8909c60759170800f001c138408d800e02321c9c00707250ac600382b08b23001c9d9431b800e0c6a0f4c00703d106ee00381ba815b001c0564589800e4ed22c3c007190d15fe0038c3889ef001c27b4579800e2ec22bbc007172109b6003826c80db001c036406b800e01aa2b8c00713b9158600386588abf001c94e4359800e0d6229fc0070ca90a6e003829a8a7b001c3414533800e564a205c0070815149600392a28a23001ca574507800e26aa275c00709d50c5600383148683001c1a044fb800e4e52083c007020d1356003920889a3001c9714445800e4b82214c00725cd103600392c487d3001c4d343e3800e4bba04ac00701290f1e00386d88767001c3a74399a10e434a19aca130dda2922197c917243e48741f582f50e2250e449294751a621e6a195c2ef0cd64b0c4cf4325800e1eaca9b431f8dbe1bac53c431988f215fc88792a885fb22649f042d9804a00ac25489228127024c813413582161cb409a42c3894a52aa15dc7e11519034639d80d083c307844ff83ab13f50a8e1ed87c684ff09fc55785f3157509fe2fc85ff1549096e74c87208183417c00380e9018106a61ea81a8834f069c72b8191031a38c20d3cf331f75066e1e88a4a82cb065c0b2832b192a3b7a0c9c007064906160c9832a812f025c0c2819f0326069c71c4185812e06147a3819b1cb5025e12d827f012e3cf213fc187032238fa12dc1851f41024e04985b283ef14cc8e68ae483ab1d0c3cb41bd84fe51ea0bfc43300ad04562db811482e7132c2144165830e0a8a0aec6e90575049616c8ba682471d844a341218ef6277a08ac75f111903463bb855e81871dd41f140a985fa16b204dc53907d1014e3b587f0802717bc61a400b8ebe0b0a003c6c922be001c4ea86c922be001c00586c10ac1002e009800b25e6014a005c053001a002c36480130c5602a4090400b8d825654005842f19ba1b248af833501a1014e8ab873f0f2e2744009c6c90d82004c39f87b922be14fa009c09b00a6004c005842f0e7e030c66f84d5088a23ac3ca40d18da21d242d5914305823742061c05300261b04aca800d0246000c29f409b8026026c2468125001a1cfc06881650f29026e06186c101a2) (ReplayFast.packedGroup 6 0xb6673984dd200d0afe1638a0c850b2b4c3908a0d05ea0afa13bc689071904d619185cb06760a148af952d0f9a1bf40b383c914da414c8b591b50f4609dc172838510ea04d453e8ad7151e2b7412384930dc252d213bc7a316d62d3c5a98b6d162e09dc320849318490a1655683c106760a148da905305b22b5c547844d0bfa407a16cc04d05b2119a142c167236a0c8c2e5833b20a61f348b583c9070629b43d1838716a62dac58b8b4f04ee124c12386e105090e1e172838510e62b5c17287a3070e2fbc5e4843d16590e1e3b194e487072ebc5b68c77185e2cfc32083de86470e1c0b391b520a65114a90846706760c8c1d6915f0f9a1b341e485ab04ee14a44398383138a311c00186350c62452419f93e887071e8c8da838300062db463b8c2f05ca1d8ca5443ad86460e1c8da9053288a5484233833b076e0e0c0018b6d18ee19043bb915f0f9a1b3438c83c90b562cfc617852907890e0e1c18634870f44342d7438386520f041d64323975e54845ce9053172a46d4533844d288a119c00187eb0c622ecc8b5832316360b3c2fe8ffe84ef0e14922838704ed0cee3c28a6d074e319a196c95f07650a0e14192c90f2509de5a28917162d083629684952351082e6408cab0e2d08263b591a70de2067434d8699236e546c8a941b18366082a0aecc4315c503361de8aa70412298c1e7820b147a0334527877b2462219c0d88a96819b0824531820b147a0b94a8383bd079e2a9c0ae83bf0df22f341b185b5041a2a5c13b82e50706033411f8a230a22245c5438409158d09de1048a6310ea215c56087db158e245c3909053048e0b3ca638a86841b298c5588bf90be61a020aecbcd21022af41048a63041628f417283cf0eca350c0ae8a0884170ef43d29531041a2f341b582ed053e48145c3839305360d544ec898f1f5607144ac8ac104160292106c2092a560722104c2091d320722104c20914460834aa48a170f920fe2106cbcd1432282416382410412293c51e82e306ba0cec13b8abf157a1a643789152841308241de8bcd0eca458c53b8a19141206e44b387a509da24bc0dd8a23147a0e4c12082c7152e0ebc51f8abd233e16a416b820c84134cbc563950d265e2b1c74c8a4f041229dc1398a090dde2ac424a932f158e1e8439082bf065908269978ac7077a2a9c37b8a17179a304c51e87650f9a286474c83a104b60fac5048241058e293c19d923105c62afc4328bed04122af227dc00d0b2d0ef60e49053150e2a5c5e68765063e2ac432f8c130a5a125c27d859f11ae236c42b90ed077a48b412d922314110ef65fc8a63079e0ef218fc7650f9a15dca968395063d13ee2da876c877b49148e48a3d077a2822276c09b037512ce08591ca863719844be831a826f040c259813689c329d40b58a58899b180455d85f71521132e9d0800d20f112fe19090de8967158c27d446d891e307a08fc4b30a1253ac08f444b8476230221ac77b097d015e02b8e1d0a8e3a5a208c5430af50f3626890f6871705ac2fb8497071506f62c18002811b01e431a4007811a001c0de4393a2821622195c3bb10e209ca18fc74d0e861e9c8af87cd2a561afc1a0817285d70f346ae80cc84ef0ebca20913512ed08863ed8c4c83b728644878a1707721bc469e85cd0655065e03c863a826b195c09a4185889614142818bb8823b1334583843509fe2bec1638b2681c3538453740c381c2076c3f2807901c204741b587ad032e0bac2c180c2823b1f9403c87ad0b06163407082eb032e05e40c280c38b6a08840618adf20a61f341e48a29155229a455a84e1023906160c287a707ee09da0c2c29b0309030e0618ab4832f03840cb81db8fca5434914419781c201e42e582eb0b0616d418f836b03b6065a18fc58d0f520a6c2e585830f5a16d43e98185239a076e3e68003079228a418f8a691376290a0c2c29f05da2e1c0c283930b12263c1fb81db236a331a175c0e10fa6245c8e6411d848e168a061caa914d228a438680c281c31f9403c841109961eac2c191d914a2162c2c186290ae61eb430185d9095a48a482991b506c20a6c54e91e70f3a1d6c554852b0256138477e8cf11e5e15747938ea701c222f42368147123220e428782eb1162207c08e44e18be617f45fe4411899601e41c083ed0b96160c2b985b523b248a48da8aa9153a29448f3852b14a204ac77e855d117a1fec53c841123d10f2e53783cb14ad132ea9581978f5a07da0c2c29f0b1242920b2c197030a0592009c44d0025048631f8761024112fe8f892308937190440744818a02264c48a872a853b02ec42b88ab23b61ca414e43ab8be617dc5f5401782d61d6c17283ab0f62005c49586bb24010ba61748aba87a72ba425f83d2863b420418e94f888770f9454e440f8fb6290a1a9c9d5050d0bd637086ef14190a1eaba8ae283df1f6c56541bf85ea29fa03cc07903de06fc2e885cd081e298455a8a750f461b841e7952b20a6245c54286570e02124c12382cf23ba214c830837907061ce451d82870fd654c41a9440f8ba2103c52c8a730a5a54ac829891714e206ac32b440f887614b4207916520aa54ac82989170cae06ac5009531146d103e534840f2a5510ee54e8a5d0dc254ac82989171502195c0d587371059103e829891714b6243432b41bf80f207bc2e681bf156a12043f58ab6837f)) (q (ReplayFast.packedGroup 6 0x2c0458791ef0fc62c2a042c3250009005e5b780050fde2d9400b93f9083d005e3f28b7280172a8c0028a4915be1b741c6859b15ca278c00b4005954602145378a7f0b7a10cc24a852d001629243b0824b000a235c46a87ff223222dc49a91fd0a9a0c341ee80a115c9001653f8005013e2162050c3bb0df2234a04fc6870b36133413f920f15b21a2456f408594fe027c45a889f000a028c3298a4903a2194401982e50016095c3b08495154614b42de923d127e0fbc2a584b701ba0c3423e8983100a204494080a1010a50b2051c09f11c229fc8fe8aa2813f29fc46894fd1545002e0028a490ec218fc3d0819f154614b400589b9136e2be45c786e903a60b941d4824503ea05bc8a8921304d2089408c809f0146046c4098311132a211442f885b02da446483a88310cb64bdc21887f7101a0cdc14a820082df0ea417281d30dd214b43438761109a213c448885d035e24cc32d8311061e15241ad87810dda2f9c8848be8823309141d482e503a61ba4296876110121fe4409884103f604641218269109a212c448885d035e41d4187838925ee05bc19988030402196c0e184310fe5080633782008487027c05141fb848a0ea417281d30dd21d844ca8b7702de028a0fac69117c9027e1d4808309320f7a005c19f1546001452481f50c06284c04f89830015027e112822713b629ba005c5c111ce22ec3b083ef0dce12542de8433114a12dc29681d3001611f44de809f005e23847e6805f11660fe4286868f0be6539a0fac76103ea1b9c0e9811517560ea41f241f5875a2bf458583870c1e27920cfca490ec22a8c53f8a1303a617044da88e902ce214443183af288249f4390923f14ad00160028a7e824716dc4854005954612ec2f98aa314922b7c3f587a10a5a26fc25d85bd0ce61d8424a811701ba141423c906711c2234449088e7117624fc1f784330232020c47488510a0212e431f857d119a231446388cf0e62204405094c5033e06640e9812304ce001441882e305ce0c0c0fa845508421fcc4e089c713ce268486a89ac83eb419c474888111c21b749fa8259083500160e9906711d22144133857d119a211c46588e111be1b7439a899703ea1df437f93f504860d9c00281fb0ced07d61af898327c5048e39888650dba0974091830506124fd43be84550672108402187f303ea017a1fecc2b0dd90fe6468948c87df14b42de8433127e052c2a5401f8b7a18d431b857309fa007a1f2c24505ca10cc2e08a3f11ca23841fe94ba87bf14b412282e5132a0e2443a887722321ffc82e85490b490ede3f780cc870b178c7c3432f953a09ce19783bb0df21ef419783bb04e617441bc8a96865f069c1db83e5065e0e121dbc7db15450cbe9fc905300120bac0de8079065e481c91786a9076d0f163aa87570ea62d521ded259185a01e21dbc44f263614840b0863a875b16e42de8a96872f1fac522438d8fb60e341cb439d87ee48821c6c38d27f227521c6d3f90575019e0339556867b0b8c3b1852d092a1b843d086410dfe1de48ef849b0e7a235435b886d067a24821c3c9e50c16007a1c1c689022d0de66a190f885d7457c35f8583001201e4aca42c7892602ec38782470f460b1c377922305d6214c39c837885eb10ac60a82f507050e163f78a9687071f9460c42f585ea305c3f58c1485eb3054004838305ea2a5a1c1c7ef18290dfe19d846086fb160c21d40958d9e1b1c0758094855f05641574369a9ba45da031c06308190bd60de808c800f001c17a4197800e065a19fc00709d90236003808c8677001c2d640c3800e030a03cc00700f1024e00380928647001c19f42f9800e554a16fc007165d0b7600384e885b3001c5f842d5800e1102157c00713dd0a26003898a84cb001c2b44261800e2d6a054c007015109560038254845b001c17c420d800e2d6204dc0070135077e00386b08363001c5a641a1800e2c720bdc00702f505d60038b148197001c86340b7800e2bfa05ac007144901f6003891080cf001c2534065800e286a031c007140d0186003909e809b001c03e404987760e72023c22d1ea9007e373820c803b0b647ff400780c601840da8006803723f42ca4007809a0c8c4bf87a500c2007c0328047003a1be400d89f10f7a099416e824905120a3c15780068037007400d832312fe018c032953106e900760d880650036018c00e837d008e018416f8264803b1a14023832312fe0184032806712e60b7c132908123161fbc91781bd12cd006e023804d064625fc00e801b00921d940d0898507d60fbc0ba92170195012602689790092256c1f580b480930e044bc8047009a0c8c4bf801d00361f544c283ef02ea02dc90c80ca808f013400e801b210a011c02480a68197252403080470092019439082d5058e309a05bc77f00c60184023804900ca019c4a6837f06d202da026c33b009a007400d80470092032a0d8c98503431f6c4b940b58fae2612026c04700920cec0d08973064625fc0318061008e01240328067036a01344a680b50d3e255c1ba835d1cf502d60308063036a011c024806503bd01360308063036a44ec191897f009a011c0328067053e0ee49f891bf214e547405a85cd12920b7ca0a8527159206c413041df92920b7c16881de867701843a343238fca25ca17dc34709a2463a158c2b117050bd608882fb02e9) (ReplayFast.packedGroup 6 0x3346a781ff10922274321854f0ac615946cf8d912772115c6ca84d909c632d48ac827122ba16cc48b84cc81a30cc43228641019a353c0ff8849113a190c068854f0aca01646cf8d911b424ee422b84911b2a1364271862f017e32d2068c3310c8a19040668d4f03fe210c0218eb3199e00c46428643065233f407f81070fe903361a4834f1af20ffc6c540bd845602d205cc5651b220114027805908e24aaa02dcc850432089c10f8d4f1b4234dc1a6832c80b3190c320854f0aca3644238845280a3085c10d8d6105123682027c6450c8201640278d1b028e05340a08ccf1af233940288331069241ec6a7928d017901460278d1b028233940a38ccf029a35e40a78d99027a321409b404f8172013c2598ce5027e50d4667404f8172013c6bc81490286333c4768ce4809f33f4028804f190a191432180cd199e052c07f8d9901a2016c47b810b8fe6041e0438083196a111464b40d1827e33940a58d990172321414f83cc80b702e49e78da100b60164320863f0d2a1a4c3bf80d106f5033605c805b190a190c32080cd112a041c672815320f6153c14f831708a613546c8410780a2013c02d8059027a1914321863f028a04046cc8107017a20d441f87f310f6021c0418cb5192e039c9d884ad086e363424492d305520132083c0cd11f202e402d8059190a190431f9185279e041c6d0837b0d26034611b9578819b016441b933d017b191431f80bc8173016432286410c7e0cc405c8d99029605140a88ccf19ca35e41a48d4f03fe210c41b907b017b0c0419080bc817302e4672813f199e031e642829a817b076469b40b98662014402780590c8a190c32080b9196a02f407d810b020633f4667808702921fd46bc8843069207fc6a740bd8662016c02c8c850c8a190c3208a1509ae153c2b18d9103d2114c44d884703fe031a05cc05b00b23214321864101ce02f450a84d70a9e158c6c881e908a6226c42380b9018f353c1a48d7920f6052466740bd80b6016409e86450c861904014802102622f8408180c70526333c26c81491af20d246a781fd109222742288d910906112c16540b98c8a19040fe81ff05260cc4062802121ed028656080cd0de90006000800b03ed01f6150812b0bfa1134068400b8002322c25680010016176c8b5872122be1afc08d862d037a04640b685b5014246d43d384930fca2b5c167807d04ee2b3a03ec7010dc21d9c33287930f2e10a4343807d1d7612042a3900281431f94550400b8fca1fac00084ad15c2002c0de86310c6a199c3b4400b8dea00063f580570002002c0b6849302320edcabe8ab721022b3454f875f0b7a0e0c8da8ad480a71fac0ae400180161eb425680530f6602e428e80a1017a1eb40508001037205f205cc0530ed61d44005816d0926046402b957d0fd62b3454f8ab70b7a045c8da846480af1fac005815c80a7002c0b68119095a048c3da87eb076e05bc0ae8a9f0b9a2adc2da84930e021b848da85f721e6235c45188ab27f627ac27384e5085e2b3405c844929f2014c02b8327077905be2b7934100f1048e3d6819f00d70e84005816d09261c043f589d515c655f43db919f156e1be456687a1141e18fc168806b14d60ee452286750482096a035c2452a9a21d4873400b8eca002c3db800b02da046425685b5024605fc0b785cd099a1d943d284930e021b843ed8aa31576216446b88a31156238c9fd89eb09ce13942178ad1017211248ba8b1f033a1a1c56c872b089a10542018419155e405c77d8fb5283e0584035416f814a048e3d68122815f002408d400b8d7e457c057816d023202942da86f90b9a05bc0d787a10de21be438086e10fb62b44551800b07ce09141208a6f03b61c820bfc51d0ade005a057c765095a05fc057851f01ea14842478792815f0edc0bf84ad0f921d943dd86f10df2070c006858b015e118ca7f81af02da1f6c1688ad115461d7c219801f1ff239ac0b784e3288a117c7f941c38c6a0eda0bfc3b702fe00240de863a835f1f6c509417f8df21bc41db8637095a495431887650f7605b4256800d0b1653ec18382c10fb645bca228ad115464f9c22f817e833f1fbc050416f8fb62aea0b6c7e5151e1fac54687650fb62a444b887eb151a1f9454787db1522048e00487ef0142046e0de807882331f9428084ad159213f454787eb151a04643ed8a90823300240de819681430334562409f95a2001455d4085955202140508aaf03c22aac04f8aa70fde2aa204fc09f1551028e001808c81431f6c554409f8006481c917800900f20b72042c7e51559005e3168078800b2b7c3f28ae5000a027c143400b810a0a1c00293f91426002c00b8aa30b36278c3908adf15ca08bc19a893713ed002e143800b000a027e9fc8085814a2b7a005c00b14de0214548801715462b9437283b113d102165728085002e2a8c296864f16d200143d085bf013e1bb44998931223202840518a57085a2b648f78aae81471e843278aa316d214b400b8085000a027c2df86ed126224cc88c80a107fa1a1c0518c5d16fa483c2168c3e81471e843278aa316d214b400b8085000a027c2df86ed126224cc88c80a11256234442e884f07fa1a1c1da81d301461dbc5c0920f0e3e2dec35d8122814749f45c240a1934a49245c2409f8b7e1eac292852d0c9e2da43d08b1315e60cd4498842d2492)))) (q (q (q (ReplayFast.packedGroup 6 0x35c0718cb51ac232bc025817b046236846a78d7900aa34da01cc163111e211c03488870e6222240078ce50c8218fc07a848d0c5e01342cc8c2904261dfc2a78695007236846c88323183e016a034c00f19ca190423a847308ee11ac6cc8d951b4236440b180f508da0c8c02dc9131a9e35e424e8d3680b321ec411800f19ca01649548cce80b3221c01a800f19ca010464286450c864b7c07d81050fe6041c67e4045910e003c6728041190a191432181010215010e2aa8d9e801f010c0078ccf02064b7a007c05b0086367c0aa800f1b1a013c32092530a9e011444a88c7007236442b28d9908ea151c2bd86030c124bc46ca404580b6010c2598cfd01fe003c6c680350c8a190c31f8885024636642b28d91008a11ac3fa8437010e020c2568cb50f96325a021cd1b00b6010c6cc938319fa061c6cf404380b2016c4768ccf001e363402784750a8e0344442887b118e208c2bd808f0a9e163c67e40198c1a367a007c0191b2a02740078d1b0c22367a007c04319fa016c4768ccf001e3584642815524a6472c01480270042043405a8da100d203146bc82df1076507441080bc816b016c929809d11da333c018800f1ac200646ca80e3044a02e46cc86091b3d027602d88ed003236540078d610c8218fc04e815524a6472c08680b5113220ec0628da1044a11ec3938692818b00840138029199e32140348d7905be088c08b941d1a6d02d602d809d2396043401080270052494c0aa804319fa23b46678c85104202d46d080691af20b7ca0e80bd84d634da034c53505620c5403440b59196016c04e92530a9e23b46678031001e358400c8d9501c6013c11280b91b321e0c250409d801e358420c8d1a8087016c4768ccf0062003c6b080191b2a038c02784b323224e0c2c78d1b1af236642a78623044611e405e88cd119620f4444809d1016045c0878d91008634dc6d08d4f038a19fa00cc0191b3202d468d862f090e06dc5a140b5801e10646b040598c26367a00cc487001e358405a8d1b003203140ab8058818b346c02d804d216603ac67e8183196901de015831b283901662098d788033084c03b8073016a346c243800f1ac2016c3228643216604cc09c88ed19fa008407d810d0a9e333c00c80311af20b544d18da11a9e11f4021805912ba32d404387f2816b121c0078d6100b6013c322864302aa2d0c25980f5042633f492991cb11da153c01080fb021a333c01880191af20b544d18da11a9e11f40218059196a03540438ef480b319144d9899d1b21006666780210426190431f80191b4208d42368d371a9e0c2c9568293052e031465a4019999e00842a78cfd090e3214321864108fa043c47b88f90e62207441b845324da045c6c88d9d1a6e102c2608662801f016c0078487003235e405a8d1b02aa2d0c0ba82130462368469b80591b32043c47c8837022e23b4667405980b601648ec40b5801e006405a8d7880b303dc0ac82af02ea012c10982311b42353c02c8d36803308dc00c40bd8ae6013c162841100f2367205ac1ad016902ce3c4847d05fa043a007c0b31af2003c05ac4171a35003e0598d7900b6003c6cc8489051202d405e8da101de08c46a78d3723b2016601986410c7e016405c80551135003e0798155016635e46ca804f0c8a190423c800f009601346a78213047208c40218da11a6e043c01988f711ba222402f88410b92035c0fe8c97196a0a4c96d400f8c86122c23f8da11b22043c47b8731001e367a059c05b190a08dc036405b819a353c08c8157068e362c09b8d8d00b6084c10d82171b42358406580f301d2346c0c78cb480b704f46678031026e363408c8157019a353c021805b1b320cc402786450c8619040ff88491082211c44e80b3046604fc6b080191b2a11e496b8807192e033c06b8c6b196a364494384d908a1006624380f7003104fe08c80b304660cc43228641019a353c0ff8841027a333c01881371b1a0d1c6c5804300b6366402794271b2a121c5a184011a3502ce19886450c8203346a781ff108620dc09b8d8d0232055c02d8d990c7e34dc22d8257027e11e423e8d951b4205d411d8d610166097c64b413f8662191432080cd1a9e07fc31f8119027a212446e8847199e00c409b8d8d02ae010c02d8d99009e201c06782d51b421e0c34a413d823203346a783310c8a190431f810320f613e41808d37042a4a3a09bc1371d66333a09bc05b1b3211d408c83471b1603346a78331009e1914320854701a2223c43d8847104607fc101821705260a646b08cb501d2466494a8cfc823303346a7805b1b320cc432286411af208640ff8843110a3acc66781191b1a048e23a80d082330cc46bc80cd1a9e0864322864103fe210c02d8d99109223740878da11d66333c15c8837022e34dc2458661283a00ac22141178c8a18fc18581d8821f190431f8789044e11f434a40d18c8618fc2a3843880b732140ac8eb301a2045c6a783491af20ae402d8227043e088c3a0810f0ac6368469b8d610922307c85790df038a09b42ca82d30cba0674868411781a2321410c82150436045c6bc8d371b42158c1a185330922158208bc219043635e49e28da081a3034468d8117196a06446cf4117822e0cc43228641019a353c0ff884300863acc66780310c8648ac67e80ff0fea020c64b8c850889045e19886450c82) (ReplayFast.packedGroup 6 0x54f41dc805d233e2b2c5e28a0d00b229441d086db251229e4534803b225221d40358a8b20a62b7c43b87ff048a18fc45087c310b22a72035c2450c7e1e8c249879f296a2b7c569957d00ea423a02cd53d07720a7c3db806914d22f145068245233e2b2c31f928914f2017436d83a100b22a2c0358adf2afa0fa403acab50a5224b2035c3a1053e27541e8870b06d617ec018808480b301a4a9e83b9178a467c3d2905315be01644ea406980ea017414f953d07724a245e28301233e1e943ed806915a255945378a7f0c7e01ac03f8abb09f6418c0428aa30a521d7c83e8a5700b301dc02c407faa7a4a240348a7f060255941dc8a6f20aa2a8a03ac05d053e54f494489d50fd62b8c53d905300d5017602e953d0772467c03a8bcd00d201de3d283f507ee0bb41b58b87240a0a6c8cb83e3131e52b43534075a68e01a614f897080c31c843df82be80bf0b6c0b4405d853e1edc35f87cf0392029492d405ba1f2028202cd20505362e6a01cc161007101561d282c680a355f409a404f8f820a92021c3fb0085012e3738114808b0f144c640178c52005a021c93b00e9010645683588073058c80c40358e821d3405b839b0b5248d2019c4f10af202542754031801a1e5a017c491183d0096073935e803313dc03990948023123c289804c801f003c01c81b91a35003e30180191b32010c0088ccf0096003c672804f0072346c3168d9f1b3a068c0cc8543196a33f401880911366364200cc019006632d401a8d8d0096121c01c80bf0c5e346a00cc04b006632d407580251b22006464b800f19ca004466780fd005e00d46c6848700821914321864109b2367c2ac8457112a226c3fa88470106063467e81a51a3607c46c5816305260ad4026957b1a9d00ce007805919c900960078ce51b3e00940258d9f0066003c672819904e233f2019c00f19ca012c2778025834632d200cc0351b1a012c22e8025009600d49d78d8c8023031c02580351b1a003c672804f1b32010c0198c97002236749ff92971b2200a4237804525be1cc468d88c500f200641624033809600d46c6800f19ca130c09480e500aa346a008c0331a6e01440198d37006a36346428d790022016c6d080772531016e021804f0166186496f8d1a802300bc01a8d8d001e339402086450c8600a407d8105253233f46d080830022043a028c321267900ce01a8d8d0096121c019821d043e35846bc80f705f100ce01986051b3d00ce021804f0066368423e80b31af201444658f7a80a300bc01a8d8d0096121c0078ce50082013c405896f019e0be46b04033805e012c01a8d8d001e339402086450c8619040198d790072346c07a815b286a0b2467e8d4f0202020ca5e849c8067012c1918050806311bc4148044805f00d46c6804b0062333c0198d37005e325c02d8d9901e2130c320896d090e003c672940b03c60b34223927b1b2201842b68da10aae35e41ab87891385016e078848702be078c026404b8096014202ac18119f9012e025805b19f9012e0258d99277a00d46c6804b1b3212240078ce5190a367c0d181a5196a362c07393e714420acc38d899927be108c5ea404b801e339401c8d1b009603f40808055199d012e0078ce5009632d402cc1a31b3d012e01c8d1b0096180c0dc404b9b2a00e468d804300b633f4027805d199e32142228c9727ce13640348d9d01ba288402c8479006a36340078ce5008201fc415805f025a020426283650095020638d84ad27820b0c1f090810bb101fe23c80351b1a003c67288b3113a142402284ad27823642034c0dd08f218542a1811e80b7003c02d8ce480bb003c672943519fa016e0cc8d9e80b3003c6728c85006200bc6678c97088a32d40ca80548087003c0218ce480ab50d467e404b8f0635e49698da0808b190c320855708a500d60078ce50c8618fc01a80451b3211d40918437199e12b40258d950962325c9d88129196a062468d404b806a01146cc8123199e012c0ad863f0c8611d421c85411b3a10dc25680791335012e0228d990c7e190c01a8475087215046ce804b00a300e468d404b8c5a4bc2022c0350c8618fc0228d95091a00e468d862f009610dc2569404809701146ca848d0072346c0b180f5009a084c0638ccf08ee11ac0348da11b22210c1918913106e35e408b8d368073003c01c8ce4808b190c31f803508e610dc2588c97018e333c64685491b3a011406c8d1a808b190c31f803508e610dc2588c97095a003c67293b1008900e60c68d9e806b00d40078ce5111e221c42380391a36012c234805d08ea11cc23b846b1b3236546d08d9100aa333c02880eb008901560078ce50082191432180fd0fe6062403f89b3196901460078ce50c8a19040af8265183e35e447a8d4e809700d443d80391a36003c6728041009e06040c4818b19fa32d46c582631ac2037c02f8223042e089410e8d791a9e368469b81c5068a0ad48d14045831232d201cc03500b200e46cc8547199e056c94f804519f900e6447884700d2222c409887b110e00d40078ce50082013c32286430072365402580cf01e6039c076805f1ac232d464b80510446087495980811a9e35e469b82570fe612fc07e8cce809700e46ca8163111e211c03488870e6200d40078ce5009636449d68d9e809721ec447800f19ca010402786410c7e120c400821300be)) (q (ReplayFast.packedGroup 6 0x1f6c02b88d722324fe4027801300fe036c506905d03dd015e00087db009e166c195807f22ca29a2027c8b92a6200042cd80e300ae00042cd80e3002617e4027859b02f227543ed807714d205ac7ad405794de29fc02b8aa2800300041744005801630f4002408f85ee2aea000c0010026544c04780950b9a00ec0e388330fb6071c5658a79141a036c82e83db075e074c1f288e111d229a41f6893910a2218c3e3944124fa2b4c390820714a102562e6803b00fd023e2e686f92b2a002c2e686f92b2a30f2000c5cd15be000453f89c90575000656f801315a218fc2e6803b00fe1d840009065094a458455180d5123e2abca8885290742034c37c8a1305a2170451f88e10d7209044fc8721011e295a009c0130103071c551401380261bc450b9531233e17342e8808114de015c53f4081a33e17442e680132a621bc450b808114f2467c84083a10b9a2ad42fc885911b643b435a8a688103109c06187db00af0e6455d4013a33e17342e885b50ed642043788095013a0efc17082730102004c213923f00ae15c425191c104a60f243ed8abb14ae55d41ae833d15c6082456c409d812a42041dd809d01871f6c537409d812a467c2e685d100fe1f6c55d8a7f22ca2a8a04dc1dd00cd004e16b87bf0025025604a919f0b9a17445348a9d156a01fc8b28a78812b2b7c61e919f0b9a082419785d1156a29e456987050ee60f6c2fc917a811f026c46c85aa81131fb4084404d83660282012c2fb072644e42c840198fba038200bc7ef1569004e00c80890c56004c1a987650f26004c00c85d10b9a005c01283530fb61a1c54e8a79156a216425d87ff1596250434c82a315a5009600985cd002e1f6c2fc8ab4802f00640fb801915be002c044862b0eca1e5c00c8adf0ba229fc02b800b0eca173455180890c5606b400b835b018e023c04a804d024a116401284f4809b41c411d8687018e05841ad8a7f00ae1d9455181ad0de2420434c866507422b6447f804d08361bfc18e866d01ce21fc43e807f039a13d4478885d0ec60c3c22485b0811f2aec53f900710b21c8c46d808f1102486c840409580320252044c017003201e40778adf0016030c57280890f220272044c01901de2b7c00580c315ca173400b8c3304fe0222077c079002e00642da8603002617442e68353186603bc9e287db156a2aa42f8808881df1f6c55a8a9d155217c480382ad010e17c43ba8a790ae614ac897919b11aa1ffc56588bf128245d42ad87c72aba520420e84f2802700640fb4003a0a646d400b85b50186065c61985730006311c63b8c550026302a074cc55175e30bc59f8b7f1815006600c80c90032028e00585d12afa2a7453c8ab50a5a028c8298a8a814755f40058ab5092a1e848da916b0f9a1c84051832b07d60a1452840a3801606ac5344019a36a16d4829801900120bac9fc957d00f2046c00ec0cf0ae62a2c5698aa900271ddc00940198032030c08d8adc8033005c31587cd20a60074051801901d245ac9288721236a2d040f3914706c202ec26440e9951e03363f28a8a814746d43d380a2803b46d43d39009003a028e3cd914903aa258c05c803903690076803916b0f9a414c928877f236a1e9c301819300323af4788814b0632151c7fc867d283e3ffc00e8557016d014e02980a280171fac64587ef158603c407787ef15860334645835309b22adc07c80e901f6467c2e8800a81f703ec31f8acc81f71b8c35e825a81d329141d786e304ae0efc00780e881f3136445c800a81df1fbc56180cd191603bc55b87ef1586322c078d57d06a503be0779531141d03be0778a45079e05ac92288770ffe52fc54f40ef8b36283c1958a6a81d31af4072d16b0e41002e0058a7a81c70cac0d340cd819a414c54640cd8fb62b8a039c07310ea235c1c54073848e0a7202ec27b00ba40f42a48ed280bb150c066405380ba49e4039862b2a420174a6f8052819b1504763407380ba537ca1d808d0b021614071801720ca5484290807313aa0332071c6370b9a0174a6f8c8a80bb50ec29880e50b9a038c941952d000203a402e40eb8002109a074c7d114fd0396a1d9065215212cc9c1859d2165038e25993830119037e01d836281bb0b5c030887914f1036616b806103d9035e14f8313076503563a0876b22c2027a025c1d30095034607c80a0819f29d40008ab4819717942ee8a84818f031c06583c9018a093ca2583b903ed031e06382a501960dac4878e7681970f2415280c707b64d740678adf0002032a067c1610e3651c484a80e70ff9033616c81df15be000453f40cb94fe4fe40fb40c787b21c82062c3cb07ae066a002cc57000a31ba05fd1cf0f9902f63cb879b0ece02e68da91e2816f2fdc3f28bf2816b0eac17a40b3a0e606842d49444815b11949ad8ada813b131c0de8583012b173413f408f95a229fc25d8aba810f100c202408394a22a2c5548acb234a50440958ad3039e3ca2040c06b0fb6292203fc06b081e292203ac7dd014101ae521839700ea290c8298001146a272403540759486414c0008a3500d21744035c7e5148d01a63f780a080bb29f40008adc80b302b416b403b80ba0a7c3db86db2a7a0e841dc9289178a467c0348a7914d22b2c506803b0c7e0164528912910ea01ac5459053022601d455a84fb20c6021454e852903ad01d6034829f0f6e) (ReplayFast.packedGroup 6 0x7c7cf40198022008c01b804f07ea00641fb401f89c20eb404740198492000400385d50df21e943de80192aae1c6c04d8067084a072c102828104ea0af401985f5060e06fa00cc0010372001c26980348023008c01b804f000206e400387a500220fdc29284d3005a3d1a008c0230052006401b804f000206e437c80070f4a049c3b2894302e60ecc006836f06da4fa400f852500220fcc1ce8bcb17f1007e00081b9000e134c043801e803300dc02780010372001c00c403d8eca0eca014c023006e013c00081b9000e00a400cc3f5018a028400c8f3c806f092c02440298046000400387a524ae00a401b83f700c6072c13a8c13024d00a692b804f000206e400387a5005214941f9839d005b03843ee8bf8805300040dc86f90f4a030404b40238df2001c0bc9439252205dc1dd808b049a0a3c11889f0803f001c00081b909a601347d04007803600a400f8013000e17ac2f6831f1521001e00f8007002604bc3b2853d0a62000402681b9005a1e947d08eaf007a04441ca802305fe01fc1a583410ad63e3c00683091f2900f63b2809301520e7a00fc01b0052007c01e85e70bd600545fa403d800206e400f801b007a173c020403d802a007c00d8001009a06e4014851d130e3ed200fc01b000201340dc8029008e007c9f98034803f00a400d8047005a00040dc804d007a1d943d280430eb245bc3da801f0726029a00fc001009a06e43d282b7003d010e000804d037200a4016803d071e528402b83f7238a4ad40214057805200b400081b9009a00f41c791b50085011e2f385eb0fde2fca01ec0010f9a00f47d040438eca458c00d8001009a06e400380290f4a0efca50825708ce147415580432902132c94991711bde320c3f7860f1f5a3e9c2858e5a800f001c14f87a500ae0fa4176853900261f341b5804722be00941aa822913b1015e000800703720134a95829f005200041dc82ef29e654c4a18825527e615dc16b94490b1e14740f6811d1905001e14f800705de14f40008029000e0ee49f9851d009a06e401e801e800f000402681b90052001c1fa853f007a542400080358a3a007e0688fb4800f0cec00081b9005a00a47d0803d0a6214fc00f803503620bcc17880070c6627b410680911bf2173c728851d27823e6c7cc807b09be12c42f68bba808f1e949bf8193240d00f6257827c806b1d9429e402d800200d48f58029005a4fcc01e80c50a3a0f240dc8057008e016c16d8369009e3e4c1bc88a880b700040dc802927e610fa02bc001037200d4014802d27e647ac01e80c50a3a14fc0278f9311520de4023403587921f34016825502e20f247f28065016608340008057006a049a02bc02d00524fcc07583d514a100b6000802d00b5013e000804c8083000402f402d879200a400087a50eca1f3402783f3018a00b402b85ab0b6606e402085cf0122147401e820b0726157c0184057818a0fcc1e480290e9a14c41a8944f03e60f6c02b83cf172d015e00083cf1732299c5d58b9f089a1ddc48e84af217a15d2016c6d70d9a12ac2549535045a00b429c83b2809f1d941e48261072214f400081b907761f3401487a5009e0cfc8bf839301b1013e1ed83d514ad011e00081c8808b06e40b2404382b2162201ac035037500a682980290057000491c40298002414c0524027802a0f6c1e78bb48043095c1808021004e1fbcaa28bac804f3a640138021001200a482980010a3a095c16b804d00560b4408e83ed1f6900ae000851d09b63e0a014c0010baa467c9a940278e66005c180825700022d9c1df8e9905ae0024030804d070900863f7838104ae0c041df90811595007e0008126803b0e846a188a8803700040504015800255c2009c00100b500163f68ab680030004abe80130b6a17448da80150012414c1758005003a01e200ac0010146004e00d8001002a469c8298013007630b443883a10ea20024035919f2afa46d431885190a364d7c35180ad228e007c015844300ba02d4014401f8026000401d8009003600548d386310a364d7c28c91b520a6451c09d93d526ba467c3a18cc70016020a00dc015234e00040098009233e18bc0b184b522be03b4a3c935f2536122400d40158002414c8cf80010026002400a91b5015a1a8c05894fb02c618bcabe80cf0aa251c40da80e722d61f348af89710e42473c35f86cf003e0cac14581c1045205ac023401f8016037200ac01300022d0431880f503c9004e00f80430002469c829803b002621c49fc919f2afa46d431a863722be4a1c35184fd0e32029c4e7815925fa077c983837d002a009c010813103d608441bb823c808721c4000957d017d004e8cf80012afa004c00f86f710e2457c3e686cd071e02aca4e40138026007e31b801f0c6900a6000957d05ea2a041978a5d15262a7c0b5852f092e0b943b88372803f0004625800120a600ec8cf8045000255f4148837d019e002c53c801f1595004e00984b50c75004e8d384cf233e4fe437b80012afa13f4009804322be09e431a86cd06fa1594a4e8029002b457c38c87210cf2543400581c1156a2a2c0b580148087029c8d393f90dee00048da915f04f21c6402188fc8027146c8af86350d9a1c640ac949d2702029a002c0af0003004c02780570002166c002405780ae4fe40df4057809e00042cd8013013e020400085f910b2))) (q (q (ReplayFast.packedGroup 5 0x1c48c691ca801700248da905322d6002c3968b4106fd002e000800b001a2b6a008cb4126be451a006c7e101d100260b190830002003431595210b06414c8b5925122be00fc8618009167d00362c1800a801300046178be3181631542de8592800f520c0294005a2ba494431d4001805200040088a0c8003007c00280170022001c00087a501422a4c17a832f14ba2a8c00a8a9f0eca414c06f8c13150216d41df80310bbe0dac06b8a4d0a5244a487890e8800b009c00080a100121fbc3ee80171552004c00286f7142e01fc3b287b9001a1e4c3438adf00020284010912704b500260098005000214b437b87650f720e840dc80a12b2a005c00880070f4a0efc0428179001a05cc902837100da1fbc00c8009097a29a40b5828c8033001c0bc8001008900263d283f5212e414c1e38a8b14d208fc4964005800e000400d8009000a0282004c01b000e2ad400d80090fde001c0008bd1174231343ed8c5120a62fec02a916b1665002600d8001003202840088e99000e000416b83d30012414c0c2851d03663e0a00cc01b0032001c000822100361f7400cc00700020064628401b8036000400380228037006c3ee807f0052006c00e804b0056008456f402b803a006c0258015159a001c0008ba88047175401d401d800202843f78a7880331fbc62b4017802e008c00c83c9000206e400e4023800202842a78007171a414c0654019802e0f24008802322da0b5a00bc0230f9a007c00080a1000e005c0158019005a0004050816b04dd00b60b383eb249601ac00080a100221fbc87c8a0d14a20484010402b8056000405085b7005a16d4003803b06c60222016c007065d00ae015852f000202842ee85a111b643b400080a100221fbc921402b8a5e000405085dd0b42236c417802900460fac000804d03522942011c02900550076043806e802300a400980012a6201fc0088a19010a02841b185b5003a001c55a8a69181e17740114029800201a200fc00100e900460088743245a007c00080a1004e013c00385f500521f745374029800e05e400081b9217d009e00080a1000e005a00fc001037254c402780a1000e009c0bc802d00fe007c014402d800e05e400080150142013c0dc8ab714d6178c85f4029802a001c6a18ab714d60e8c0b58f3a804f0944008401f801a48bc82987650f4a54ac3e691b50556009424791468023004400080a12a62004c00f90530a5200040038a1906c616d400e807f0cbe09bc011c00705ca005c1e7868a802300040088535024e007e3d2803c80332b7c00080a480231be40038001004600dc00885d50032565400080070baa013c0dc80271e7a) (ReplayFast.packedGroup 4 0x460088ade803302840048adb0fc2005a008c7d3002d003e00e812b003d00363b3829f011a00e49ea8b4106ea4052000c00b006a00a4006801700021f348298009037a0f2400c8085001e007c902891700a21c840398020801f414c00c916b236a1c84203801a801b00a4a95800b0fce02843e687a7001a0a7c011836b05da48145c3802506aa1634686802f19da02e2006c01100020e9c3f380a100161f9403f875d0066008c0148009010a00342958a9c801b17f400782e509b21e8c21a8a51122e1c8405d915f001a3a02019c0cd20a600a2011c02900020e9c3f28035001628348298a8b0012008c53c805501c900263e685830011008e8298a8b0002283412287cd07921e9c01180850bfa00cc55a915f093e1afc38c805900c23fa201ac0a100d21f9c00b403195162b4c55480310e410016002925100f100ce297942e80130024046403183f21c2403e402d81e64b2a000c001054d000e00080028057000405b4029800207da013c0010909008e00083c28043000455c401f8002295200ec0011559006e0008ad680330004547401780022b7200ac00116f1004e0008c08802300041e0400da50e02645af400b80020322004c009236a414c8b5800d07e2002c9028b4127aa00448a389070179003600491b520a654345a08011228e)) (q (ReplayFast.packedGroup 3 0x412d8011059e0a4c0058035037a001c3f290530f9a001400483eb000602ec0068e4b082e399c007926b1c450036005803520a60a4c3e68011037a001400180bb059e001c3f2800907d6494c0078e22800f00b496580f7032d000e01a800b20a600240158011059e00d400590530f9a0fac14980070006003409587e50029000e82980090272494c39792410006009c7ef400d8f9a0fac00881bd20a600248da808d001a0a0c0168f091e1a154c788400780220b3c0058035037a414c00487cd07d60a4c0298007236a494c10787e5002a3c040094011802e1f9c00880010032543474c905314a246d401840198032) (ReplayFast.packedGroup 0 0x52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27380 : (runProg 6 (evenMask 217) (s27380,get4 s27380 0) p27380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h96 h106 h111 h120 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27380 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3339,Z7671,(R u1 Z4 1)⟩,⟨Z942,(R (R Z4757 u14 14) u78 78),Z942,Z942⟩,⟨(R u32 Z1614 32),Z5731,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u15 Z2421 15),Z6821,(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨(R u1 Z176 1),Z3619,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1119,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1119,Z1119⟩,⟨(R u68 Z1851 68),(R Z5871 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2660 u123 123),(R Z6998 u111 111),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u1 Z398 1),Z3801,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,Z5164,Z1288,Z1288⟩,⟨Z2033,Z6258,Z2033,Z2033⟩,⟨(R u53 Z2809 53),Z7215,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4046 u14 14) u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1447,Z5502,Z1447,Z1447⟩,⟨Z2273,Z6510,Z2273,Z2273⟩,⟨Z3061,Z7427,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,(R Z7756 u111 111),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R (R Z4776 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1680,(R Z5774 u106 106),Z1680,Z1680⟩,⟨(R u64 Z2471 64),Z6902,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R Z249 u14 14),Z3674,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1155,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1155,Z1155⟩,⟨(R u117 Z1907 117),Z6010,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2707,Z7041,Z2707,Z2707⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3854,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1328,Z5251,Z1328,Z1328⟩,⟨(R Z2079 u120 120),Z6318,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u64 Z2867 64),(R Z7262 u111 111),(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4251,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1500,Z5559,Z1500,Z1500⟩,⟨Z2318,Z6561,Z2318,Z2318⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7458 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3498,Z7813,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4794 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1761,Z5802,Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6924,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z311,Z3721,Z311,Z311⟩,⟨Z1180,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1180,Z1180⟩,⟨Z1961,(R Z6090 u111 111),Z1961,Z1961⟩,⟨(R u117 Z2738 117),Z7122,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3885,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1368,(R Z5309 u120 120),Z1368,Z1368⟩,⟨Z2147,Z6378,Z2147,Z2147⟩,⟨(R u121 Z2933 121),Z7301,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4551,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5662,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2356,Z6646,Z2356,Z2356⟩,⟨Z3211,Z7490,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3569,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1090,(R (R Z4818 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1814,(R Z5849 u120 120),Z1814,Z1814⟩,⟨Z2602,Z6953,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z352 4),Z3775,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1235,(R (R Z4901 u14 14) u78 78),Z1235,Z1235⟩,⟨Z1990,Z6182,Z1990,Z1990⟩,⟨(R u53 Z2756 53),Z7180,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1398,(R Z5399 u120 120),Z1398,Z1398⟩,⟨Z2217,Z6453,Z2217,Z2217⟩,⟨(R u57 Z2955 57),(R Z7380 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z901,Z4690,Z901,Z901⟩,⟨Z1568,(R Z5702 u120 120),Z1568,Z1568⟩,⟨Z2404,Z6723,Z2404,Z2404⟩,⟨(R u64 (R u32 Z3277 32) 64),(R Z7640 u111 111),(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3353,(R Z7679 u111 111),(R u1 Z11 1)⟩,⟨Z964,(R (R Z4761 u14 14) u78 78),Z964,Z964⟩,⟨(R u32 Z1618 32),Z5745,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2459,(R Z6853 u111 111),Z2459,Z2459⟩⟩,⟨⟨(R u65 Z202 65),Z3633,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,(R (R Z4853 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u68 Z1859 68),Z5958,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2667,Z7009,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z422 65),Z3808,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,Z5176,Z1300,Z1300⟩,⟨Z2052,Z6270,Z2052,Z2052⟩,⟨(R u53 Z2819 53),Z7231,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z710 15),Z4124,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1472,Z5521,Z1472,Z1472⟩,⟨Z2278,Z6526,Z2278,Z2278⟩,⟨Z3072,Z7432,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,(R Z7773 u111 111),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1698 65),(R Z5778 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,Z6908,Z2491,Z2491⟩⟩,⟨⟨Z258,Z3683,Z258,Z258⟩,⟨Z1161,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1161,Z1161⟩,⟨(R u117 Z1914 117),Z6034,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2716,Z7053,Z2716,Z2716⟩⟩,⟨⟨Z493,Z3868,Z493,Z493⟩,⟨Z1336,Z5266,Z1336,Z1336⟩,⟨Z2083,Z6334,Z2083,Z2083⟩,⟨(R u64 Z2879 64),Z7276,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u15 Z728 15),Z4306,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1505,Z5570,Z1505,Z1505⟩,⟨Z2328,(R Z6590 u111 111),Z2328,Z2328⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7466,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3506,(R Z7837 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4798 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1765,Z5814,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6930,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z330,Z3727,Z330,Z330⟩,⟨Z1186,(R (R Z4889 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1968,Z6114,Z1968,Z1968⟩,⟨(R u117 Z2742 117),Z7152,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z3980 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1375,Z5329,Z1375,Z1375⟩,⟨Z2154,Z6394,Z2154,Z2154⟩,⟨(R u121 Z2942 121),Z7305,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4658 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1553,(R Z5670 u106 106),Z1553,Z1553⟩,⟨Z2365,Z6666,Z2365,Z2365⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z7516,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3575,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1101,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1101,Z1101⟩,⟨Z1818,Z5856,Z1818,Z1818⟩,⟨Z2609,Z6973,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z366 68),Z3783,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),Z5065,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2003,Z6202,Z2003,Z2003⟩,⟨(R u53 Z2760 53),(R Z7185 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4025 u14 14) u78 78),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u32 Z1407 32),Z5407,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6466,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u121 Z2976 121),Z7386,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z911,(R Z4713 u120 120),Z911,Z911⟩,⟨Z1590,Z5707,Z1590,Z1590⟩,⟨Z2409,Z6733,Z2409,Z2409⟩,⟨(R u64 Z3281 64),(R Z7649 u111 111),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7691,(R u1 Z18 1)⟩,⟨Z969,(R (R Z4766 u14 14) u78 78),Z969,Z969⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z5761 u106 106),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2463,(R Z6878 u111 111),Z2463,Z2463⟩⟩,⟨⟨(R u65 Z212 65),Z3641,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1128,(R (R Z4858 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u68 Z1864 68),Z5978,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2678,Z7014,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z430 65),Z3829,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1313,(R Z5188 u120 120),Z1313,Z1313⟩,⟨Z2058,Z6286,Z2058,Z2058⟩,⟨(R u117 Z2843 117),(R Z7235 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z714 15),Z4165,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1479,Z5535,Z1479,Z1479⟩,⟨(R Z2290 u106 106),Z6541,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3098,Z7442,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3477,(R Z7788 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4784 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1720,(R (R Z5785 u106 106) u120 120),Z1720,Z1720⟩,⟨(R (R Z2501 u111 111) u128 128),Z6912,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R Z276 u78 78),Z3691,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1165,(R (R Z4876 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1937,Z6056,Z1937,Z1937⟩,⟨(R u53 Z2724 53),Z7080,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z535,Z3876,Z535,Z535⟩,⟨Z1341,Z5283,Z1341,Z1341⟩,⟨(R u121 Z2121 121),Z6350,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2917 57),Z7281,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4406 u120 120),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1513 32),(R Z5583 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2346,Z6606,Z2346,Z2346⟩,⟨Z3183,Z7474,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3534,Z7844,(R u4 Z149 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4809 u14 14) u78 78) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1788,Z5822,Z1788,Z1788⟩,⟨Z2573,Z6937,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z335 4),Z3733,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1197 32),(R (R Z4893 u14 14) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1973,Z6130,Z1973,Z1973⟩,⟨(R u117 Z2747 117),Z7161,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z3986 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1389 u123 123),Z5362,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2191,Z6410,Z2191,Z2191⟩,⟨Z2946,Z7339,Z2946,Z2946⟩⟩,⟨⟨Z879,Z4671,Z879,Z879⟩,⟨(R u32 Z1557 32),Z5680,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2388,(R Z6690 u111 111),Z2388,Z2388⟩,⟨(R u64 Z3266 64),Z7576,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3591,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1105,(R (R Z4838 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u4 Z1828 4),Z5860,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,Z6978,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z373 68),Z3789,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),Z5081,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2013,(R Z6221 u111 111),Z2013,Z2013⟩,⟨(R u117 Z2784 117),Z7192,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z644,(R (R (R Z4034 u14 14) u78 78) u120 120),Z644,Z644⟩,⟨Z1435,Z5416,Z1435,Z1435⟩,⟨(R (R Z2241 u111 111) u123 123),Z6478,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 Z3002 57),Z7401,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z916,Z4722,Z916,Z916⟩,⟨(R (R Z1600 u79 79) u96 96),Z5718,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2413,Z6752,Z2413,Z2413⟩,⟨(R u64 Z3285 64),Z7658,(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R Z7738 u111 111),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R (R Z4772 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5766 u106 106),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2467,Z6893,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z219 65),Z3647,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1146,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1146,Z1146⟩,⟨(R u53 Z1891 53),Z5990,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2694,(R Z7031 u111 111),Z2694,Z2694⟩⟩,⟨⟨Z450,Z3835,Z450,Z450⟩,⟨Z1319,(R Z5231 u120 120),Z1319,Z1319⟩,⟨Z2067,Z6306,Z2067,Z2067⟩,⟨(R u117 Z2847 117),Z7251,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z718 15),Z4182,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1495,(R Z5550 u106 106),Z1495,Z1495⟩,⟨(R Z2294 u106 106),Z6549,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3102 u123 123),Z7453,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3491,(R Z7805 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1736,Z5794,Z1736,Z1736⟩,⟨(R (R Z2505 u111 111) u128 128),Z6917,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨Z281,Z3712,Z281,Z281⟩,⟨Z1176,(R (R Z4881 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1949,Z6070,Z1949,Z1949⟩,⟨(R u53 Z2734 53),Z7107,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R Z544 u79 79),Z3880,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1362,(R Z5294 u120 120),Z1362,Z1362⟩,⟨(R u121 Z2128 121),Z6362,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),Z7296,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4511,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1533,Z5655,Z1533,Z1533⟩,⟨Z2350,Z6622,Z2350,Z2350⟩,⟨(R Z3206 u128 128),Z7479,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3543,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1079,(R (R Z4814 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1796,(R Z5839 u120 120),Z1796,Z1796⟩,⟨Z2582,Z6942,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z345 4),Z3739,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1231 u120 120),(R (R Z4897 u14 14) u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1977,Z6150,Z1977,Z1977⟩,⟨(R u117 Z2752 117),Z7176,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z3993 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1393 u123 123),(R Z5381 u106 106),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2207,Z6426,Z2207,Z2207⟩,⟨(R u57 Z2951 57),Z7364,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z888,(R Z4677 u120 120),Z888,Z888⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5689 u120 120),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6714,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u64 Z3272 64),Z7612,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3596,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1115,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1115,Z1115⟩,⟨(R u4 Z1836 4),Z5866,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,Z6986,Z2639,Z2639⟩⟩,⟨⟨Z384,Z3794,Z384,Z384⟩,⟨(R u121 Z1277 121),Z5137,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2028 u111 111),Z6242,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2788 117),Z7197,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4040 u14 14) u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R Z1443 u96 96),Z5462,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2254,Z6493,Z2254,Z2254⟩,⟨(R u57 Z3014 57),Z7423,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z935,(R (R Z4751 u14 14) u78 78),Z935,Z935⟩,⟨(R (R Z1604 u79 79) u96 96),Z5724,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u15 Z2417 15),Z6784,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3325,(R Z7664 u111 111),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,Z7673,(R u1 Z5 1)⟩,⟨Z943,(R (R (R Z4758 u14 14) u78 78) u106 106),Z943,Z943⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5734 u120 120),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2454,Z6823,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z180 1),Z3620,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1120,(R (R Z4850 u14 14) u78 78),Z1120,Z1120⟩,⟨(R u68 Z1853 68),Z5872,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2661 u123 123),Z6999,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z415 65),Z3803,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1291,(R Z5168 u120 120),Z1291,Z1291⟩,⟨Z2038,Z6260,Z2038,Z2038⟩,⟨(R u53 Z2810 53),Z7228,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4047 u14 14) u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1469,(R Z5504 u120 120),Z1469,Z1469⟩,⟨Z2274,Z6514,Z2274,Z2274⟩,⟨(R u64 Z3069 64),Z7428,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,(R Z7760 u111 111),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R (R Z4777 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1689 65),(R (R Z5775 u106 106) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z6905,Z2472,Z2472⟩⟩,⟨⟨(R Z250 u14 14),Z3675,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1157,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1157,Z1157⟩,⟨(R u117 Z1909 117),(R Z6018 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2713 u120 120),Z7042,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z490 u106 106),Z3856,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1329,(R Z5254 u120 120),Z1329,Z1329⟩,⟨(R Z2080 u120 120),Z6322,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u64 Z2876 64),Z7266,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4252,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 Z1501 32),(R Z5562 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2319,Z6562,Z2319,Z2319⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7461,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3500,(R Z7824 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1030 53),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1762 u106 106),(R Z5807 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6926,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z317,Z3722,Z317,Z317⟩,⟨Z1181,(R (R Z4886 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1963,Z6094,Z1963,Z1963⟩,⟨(R u117 Z2739 117),Z7131,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3886,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1370,Z5324,Z1370,Z1370⟩,⟨Z2149,Z6382,Z2149,Z2149⟩,⟨(R u121 Z2934 121),Z7302,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z833,Z4609,Z833,Z833⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5664 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2359,Z6654,Z2359,Z2359⟩,⟨(R u64 Z3219 64),Z7501,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3570,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,(R (R Z4819 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1815,Z5852,Z1815,Z1815⟩,⟨Z2606,Z6963,Z2606,Z2606⟩⟩,⟨⟨(R u4 Z353 4),Z3778,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),(R (R Z4902 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1995,Z6186,Z1995,Z1995⟩,⟨(R u53 Z2757 53),Z7181,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4017 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1401 32),Z5401,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2219,Z6454,Z2219,Z2219⟩,⟨(R u57 Z2956 57),Z7383,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z903,Z4692,Z903,Z903⟩,⟨(R u15 Z1569 15),(R Z5703 u120 120),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2405 15),Z6724,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u64 Z3278 64),Z7641,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3355,(R Z7682 u111 111),(R u1 Z12 1)⟩,⟨Z966,(R (R Z4763 u14 14) u78 78),Z966,Z966⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5748 u120 120),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u64 Z2460 64),(R Z6860 u111 111),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3635,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1125,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1125,Z1125⟩,⟨(R u68 Z1860 68),Z5962,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2668,Z7010,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z424 65),Z3809,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,Z5177,Z1302,Z1302⟩,⟨Z2053,Z6274,Z2053,Z2053⟩,⟨(R u53 Z2820 53),Z7232,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z711 15),Z4130,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1473,Z5525,Z1473,Z1473⟩,⟨Z2285,Z6533,Z2285,Z2285⟩,⟨Z3092,Z7434,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3430,(R Z7779 u111 111),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R (R Z4781 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1700 65),(R Z5780 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z6909,Z2493,Z2493⟩⟩,⟨⟨Z264,Z3684,Z264,Z264⟩,⟨Z1162,(R (R Z4873 u14 14) u78 78),Z1162,Z1162⟩,⟨(R u117 Z1917 117),Z6038,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2717 u120 120),(R Z7065 u111 111),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u15 Z512 15),Z3873,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1337,(R Z5270 u106 106),Z1337,Z1337⟩,⟨(R u57 Z2086 57),(R Z6338 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2882,Z7278,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z729 15),(R Z4354 u120 120),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1507,Z5571,Z1507,Z1507⟩,⟨(R Z2342 u111 111),(R Z6592 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7468,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3527,Z7838,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4799 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1771,Z5816,Z1771,Z1771⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6934,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z332 u79 79),Z3729,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u32 Z1187 32),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1970,Z6118,Z1970,Z1970⟩,⟨(R u117 Z2743 117),(R Z7155 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z3982 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1379,Z5333,Z1379,Z1379⟩,⟨Z2157,Z6402,Z2157,Z2157⟩,⟨(R u121 Z2943 121),Z7330,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z859,(R Z4660 u120 120),Z859,Z859⟩,⟨(R u32 Z1554 32),(R Z5671 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2376,Z6674,Z2376,Z2376⟩,⟨(R (R Z3259 u123 123) u128 128),Z7525,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3577,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1102,(R (R Z4823 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u4 Z1822 4),(R Z5857 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2610,Z6974,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z367 68),Z3784,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1251 57),Z5066,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2007,Z6206,Z2007,Z2007⟩,⟨(R u53 Z2761 53),Z7186,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4026 u14 14) u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1424,Z5410,Z1424,Z1424⟩,⟨(R (R Z2238 u111 111) u123 123),Z6468,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u121 Z2977 121),(R Z7389 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z913,(R Z4714 u120 120),Z913,Z913⟩,⟨Z1592,(R Z5708 u106 106),Z1592,Z1592⟩,⟨(R u15 Z2410 15),Z6740,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u64 (R u32 Z3282 32) 64),Z7650,(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z7695,(R u65 Z20 65)⟩,⟨Z970,(R (R Z4767 u14 14) u78 78),Z970,Z970⟩,⟨(R u32 Z1623 32),(R Z5762 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u64 Z2464 64),Z6885,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3642,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1129,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1129,Z1129⟩,⟨(R u53 Z1874 53),Z5982,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2689,Z7022,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z431 65),Z3830,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1315,(R Z5189 u120 120),Z1315,Z1315⟩,⟨Z2060,Z6294,Z2060,Z2060⟩,⟨(R u117 Z2844 117),Z7236,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z715 15),Z4170,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1481,(R Z5538 u120 120),Z1481,Z1481⟩,⟨(R Z2291 u106 106),Z6542,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3099 u123 123) u128 128),Z7447,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3481,(R Z7794 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4785 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1729,(R Z5787 u106 106),Z1729,Z1729⟩,⟨(R Z2502 u111 111),Z6913,(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨Z277,Z3696,Z277,Z277⟩,⟨Z1169,(R (R Z4878 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1939,Z6058,Z1939,Z1939⟩,⟨(R u53 Z2725 53),Z7087,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z540 u79 79),Z3877,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1348,Z5285,Z1348,Z1348⟩,⟨(R u121 Z2123 121),Z6354,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),(R Z7284 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4498 u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1515 32),Z5584,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2347 u111 111),Z6610,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3203,Z7475,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3538,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R (R Z4810 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1789,(R Z5824 u120 120),Z1789,Z1789⟩,⟨Z2576,Z6938,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z339 4),Z3735,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1211,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1211,Z1211⟩,⟨Z1974,Z6138,Z1974,Z1974⟩,⟨(R u117 Z2748 117),Z7165,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z3988 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1390 u123 123),Z5371,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2194,Z6414,Z2194,Z2194⟩,⟨(R u57 Z2948 57),(R Z7340 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z882,Z4672,Z882,Z882⟩,⟨(R u32 Z1558 32),(R Z5683 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2395 u106 106),Z6694,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u64 (R u32 Z3268 32) 64),Z7586,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3593,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1107,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1107,Z1107⟩,⟨(R u4 Z1831 4),Z5861,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2634,(R Z6979 u111 111),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z377 68),Z3791,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),Z5101,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2024 u111 111),Z6226,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2785 117),Z7193,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z645,(R (R (R Z4036 u14 14) u78 78) u120 120),Z645,Z645⟩,⟨Z1436,Z5417,Z1436,Z1436⟩,⟨Z2242,(R Z6482 u111 111),Z2242,Z2242⟩,⟨(R u57 Z3010 57),Z7409,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z917,Z4730,Z917,Z917⟩,⟨(R Z1601 u96 96),(R Z5721 u120 120),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u15 Z2414 15),(R Z6761 u111 111),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3317,Z7660,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,Z7749,(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R (R Z4773 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u32 Z1627 32),(R Z5767 u106 106),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u64 Z2468 64),Z6895,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z225,Z3649,Z225,Z225⟩,⟨Z1151,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1151,Z1151⟩,⟨(R u117 Z1900 117),Z5998,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2700,(R Z7034 u111 111),Z2700,Z2700⟩⟩,⟨⟨Z456,Z3837,Z456,Z456⟩,⟨Z1322,Z5233,Z1322,Z1322⟩,⟨Z2071,Z6309,Z2071,Z2071⟩,⟨(R u117 Z2848 117),Z7252,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z719 15),Z4185,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1496,(R Z5555 u120 120),Z1496,Z1496⟩,⟨Z2295,Z6550,Z2295,Z2295⟩,⟨(R (R Z3103 u123 123) u128 128),Z7455,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3493,Z7806,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4791 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1738,Z5795,Z1738,Z1738⟩,⟨(R Z2506 u128 128),Z6920,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u15 Z301 15),Z3713,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1177,(R (R Z4882 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1950,Z6074,Z1950,Z1950⟩,⟨(R u53 Z2735 53),Z7112,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3881,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1363,Z5297,Z1363,Z1363⟩,⟨(R Z2131 u106 106),Z6366,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2928 57),Z7297,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4538 u120 120),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1535,Z5656,Z1535,Z1535⟩,⟨Z2351,Z6630,Z2351,Z2351⟩,⟨(R Z3207 u128 128),(R Z7480 u111 111),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3563,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1081,(R (R Z4815 u14 14) u78 78),Z1081,Z1081⟩,⟨Z1802,Z5842,Z1802,Z1802⟩,⟨Z2585,(R Z6943 u111 111),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z346 4),Z3741,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z4898 u14 14) u78 78) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1982,(R Z6158 u111 111),Z1982,Z1982⟩,⟨Z2753,Z7177,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z3996 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,(R Z5386 u120 120),Z1394,Z1394⟩,⟨Z2210,Z6430,Z2210,Z2210⟩,⟨(R u57 Z2952 57),(R Z7367 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z895,(R Z4678 u120 120),Z895,Z895⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5691,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6715,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 (R u32 Z3273 32) 64),Z7633,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3613,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,(R (R Z4846 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u4 Z1837 4),Z5867,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2645,(R Z6989 u111 111),Z2645,Z2645⟩⟩,⟨⟨Z387,Z3797,Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5144 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2029 u111 111),Z6246,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2789 117),Z7198,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4041 u14 14) u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1444,Z5480,Z1444,Z1444⟩,⟨Z2264,Z6494,Z2264,Z2264⟩,⟨(R u57 Z3015 57),Z7424,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z938,(R (R Z4752 u14 14) u78 78),Z938,Z938⟩,⟨(R u32 Z1609 32),Z5725,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2418,Z6787,Z2418,Z2418⟩,⟨Z3331,Z7665,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,Z7674,(R u1 Z7 1)⟩,⟨Z954,(R (R Z4759 u14 14) u78 78),Z954,Z954⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5737,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2455,Z6825,Z2455,Z2455⟩⟩,⟨⟨(R u1 Z181 1),Z3629,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1122,(R (R Z4851 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u68 Z1854 68),Z5914,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2665 u123 123),Z7003,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z418 65),Z3805,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1294,Z5169,Z1294,Z1294⟩,⟨Z2044,Z6262,Z2044,Z2044⟩,⟨(R u53 Z2817 53),Z7229,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4048 u14 14) u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1470,(R Z5505 u120 120),Z1470,Z1470⟩,⟨Z2275,Z6518,Z2275,Z2275⟩,⟨(R u64 Z3070 64),Z7430,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,(R Z7763 u111 111),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R (R Z4778 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1692 65),(R Z5776 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2473 64),Z6906,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z251,Z3677,Z251,Z251⟩,⟨Z1158,(R (R Z4868 u14 14) u78 78),Z1158,Z1158⟩,⟨(R u117 Z1911 117),Z6022,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2714 u120 120),Z7047,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3861,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1330,Z5261,Z1330,Z1330⟩,⟨(R Z2081 u120 120),Z6326,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u64 Z2877 64),(R Z7269 u111 111),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4297 u120 120),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u32 Z1502 32),Z5564,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2320,Z6570,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7462,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3501,Z7833,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4796 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1763 u106 106),Z5810,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6928,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z328 u79 79),Z3725,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1182,(R (R Z4887 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1964,Z6102,Z1964,Z1964⟩,⟨(R u117 Z2740 117),(R Z7142 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3888,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1372,Z5325,Z1372,Z1372⟩,⟨Z2150,Z6386,Z2150,Z2150⟩,⟨(R u121 Z2939 121),Z7303,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4616,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1551 u78 78),(R Z5665 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2360,Z6658,Z2360,Z2360⟩,⟨(R u64 Z3221 64),Z7502,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3572,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1097,(R (R Z4820 u14 14) u78 78),Z1097,Z1097⟩,⟨Z1816,Z5854,Z1816,Z1816⟩,⟨Z2607,Z6965,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z361 68),Z3780,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R (R Z4903 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1998,Z6193,Z1998,Z1998⟩,⟨(R u53 Z2758 53),Z7182,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4022 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1403,Z5402,Z1403,Z1403⟩,⟨Z2224,Z6458,Z2224,Z2224⟩,⟨(R u121 Z2973 121),Z7384,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z905,(R Z4694 u120 120),Z905,Z905⟩,⟨(R u15 Z1570 15),(R Z5704 u120 120),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2406,Z6725,Z2406,Z2406⟩,⟨(R u64 (R u32 Z3279 32) 64),Z7644,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3357,Z7683,(R u1 Z14 1)⟩,⟨Z967,(R (R (R Z4764 u14 14) u78 78) u120 120),Z967,Z967⟩,⟨(R u32 Z1620 32),(R Z5749 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2461,(R Z6871 u111 111),Z2461,Z2461⟩⟩,⟨⟨(R u65 Z207 65),Z3637,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1126,(R (R Z4856 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u68 Z1862 68),Z5966,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2671,Z7011,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z427 65),Z3823,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,Z5182,Z1305,Z1305⟩,⟨Z2055,(R Z6282 u111 111),Z2055,Z2055⟩,⟨(R u53 Z2821 53),Z7233,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z712 15),Z4141,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1474,(R Z5528 u120 120),Z1474,Z1474⟩,⟨Z2287,Z6537,Z2287,Z2287⟩,⟨Z3093,Z7438,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,Z7782,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R (R Z4782 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1706,(R (R Z5783 u106 106) u120 120),Z1706,Z1706⟩,⟨Z2495,Z6910,Z2495,Z2495⟩⟩,⟨⟨Z270,Z3686,Z270,Z270⟩,⟨Z1163,(R (R Z4874 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1924,Z6046,Z1924,Z1924⟩,⟨(R Z2718 u120 120),Z7071,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z517,Z3874,Z517,Z517⟩,⟨Z1338,(R Z5275 u106 106),Z1338,Z1338⟩,⟨(R u57 Z2089 57),(R Z6340 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2915 57),Z7279,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z758,Z4367,Z758,Z758⟩,⟨Z1509,(R Z5573 u120 120),Z1509,Z1509⟩,⟨(R Z2344 u111 111),Z6594,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3158,(R Z7471 u111 111),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3530,(R Z7840 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4803 u14 14) u78 78) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1782,(R Z5819 u120 120),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6935,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z333 u79 79),Z3730,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u32 Z1190 32),(R (R Z4891 u14 14) u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1971,Z6122,Z1971,Z1971⟩,⟨(R u117 Z2744 117),Z7158,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z3984 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1381,Z5360,Z1381,Z1381⟩,⟨Z2161,Z6406,Z2161,Z2161⟩,⟨(R u121 Z2944 121),Z7332,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z864,Z4669,Z864,Z864⟩,⟨(R u32 Z1555 32),(R Z5676 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2377,(R Z6678 u111 111),Z2377,Z2377⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z7536 u111 111),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3579,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1103,(R (R Z4824 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u4 Z1825 4),(R Z5858 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2611,Z6975,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z371 68),Z3786,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1265 121),Z5071,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2009,Z6210,Z2009,Z2009⟩,⟨(R u53 Z2762 53),Z7190,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z618,(R (R Z4029 u14 14) u78 78),Z618,Z618⟩,⟨Z1429,(R Z5413 u120 120),Z1429,Z1429⟩,⟨(R Z2239 u123 123),Z6470,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 Z2979 121),(R Z7395 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z914,(R Z4718 u120 120),Z914,Z914⟩,⟨Z1594,(R (R Z5713 u106 106) u120 120),Z1594,Z1594⟩,⟨(R u15 Z2411 15),Z6748,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u64 (R u32 Z3283 32) 64),Z7653,(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R Z7702 u111 111),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R (R Z4768 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R (R Z5764 u106 106) u120 120),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2465,Z6886,Z2465,Z2465⟩⟩,⟨⟨(R u65 Z214 65),Z3644,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1134,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1134,Z1134⟩,⟨(R u53 Z1879 53),Z5986,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2690,Z7025,Z2690,Z2690⟩⟩,⟨⟨Z436,Z3831,Z436,Z436⟩,⟨Z1316,Z5192,Z1316,Z1316⟩,⟨Z2061,Z6302,Z2061,Z2061⟩,⟨(R u117 Z2845 117),(R Z7245 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4173 u120 120),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1485,Z5540,Z1485,Z1485⟩,⟨(R Z2292 u106 106),Z6545,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3100 u123 123) u128 128),(R Z7450 u111 111),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3488,Z7797,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4787 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1734,(R Z5788 u106 106),Z1734,Z1734⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z6914 u111 111),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R Z279 u78 78),Z3707,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1172,(R (R (R Z4879 u14 14) u78 78) u120 120),Z1172,Z1172⟩,⟨Z1942,Z6061,Z1942,Z1942⟩,⟨(R u53 Z2729 53),Z7089,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3878,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1349,(R Z5288 u120 120),Z1349,Z1349⟩,⟨(R u121 Z2125 121),Z6358,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),(R Z7290 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4506,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1518,Z5585,Z1518,Z1518⟩,⟨Z2348,Z6614,Z2348,Z2348⟩,⟨Z3204,(R Z7476 u111 111),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3539,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R (R Z4811 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1790,(R Z5833 u120 120),Z1790,Z1790⟩,⟨Z2580,Z6940,Z2580,Z2580⟩⟩,⟨⟨(R u4 Z340 4),Z3737,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1229 u96 96),(R (R Z4895 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1975,Z6142,Z1975,Z1975⟩,⟨(R u117 Z2749 117),Z7168,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z3990 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1391 u123 123),(R Z5376 u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2196,Z6418,Z2196,Z2196⟩,⟨(R u57 Z2949 57),Z7341,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z885,Z4674,Z885,Z885⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5685,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6702 u111 111),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u64 Z3269 64),Z7595,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3594,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1113,(R (R Z4841 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u4 Z1833 4),Z5862,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2635,Z6980,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z378 68),Z3792,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1274 121),Z5108,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2025 u111 111),Z6236,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2786 117),Z7194,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4037 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1441 u96 96),Z5452,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2243,(R Z6484 u111 111),Z2243,Z2243⟩,⟨(R u57 Z3011 57),Z7412,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z919,Z4731,Z919,Z919⟩,⟨(R (R Z1602 u79 79) u96 96),Z5722,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2415,(R Z6776 u111 111),Z2415,Z2415⟩,⟨Z3319,Z7661,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,Z7750,(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1659,(R (R Z5770 u106 106) u120 120),Z1659,Z1659⟩,⟨Z2469,(R Z6898 u111 111),Z2469,Z2469⟩⟩,⟨⟨Z228,Z3651,Z228,Z228⟩,⟨Z1153,(R (R (R (R Z4864 u14 14) u78 78) u106 106) u120 120),Z1153,Z1153⟩,⟨(R u117 Z1903 117),Z6002,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2701,Z7037,Z2701,Z2701⟩⟩,⟨⟨(R Z461 u14 14),Z3840,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1325,Z5234,Z1325,Z1325⟩,⟨(R Z2077 u120 120),Z6310,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z2857 u120 120),(R Z7254 u111 111),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4238 u120 120),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1498,Z5557,Z1498,Z1498⟩,⟨Z2299,Z6553,Z2299,Z2299⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7456,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3495,Z7810,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1018,(R (R Z4792 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1744,(R Z5798 u120 120),Z1744,Z1744⟩,⟨Z2507,Z6921,Z2507,Z2507⟩⟩,⟨⟨Z304,Z3718,Z304,Z304⟩,⟨Z1178,(R (R Z4883 u14 14) u78 78),Z1178,Z1178⟩,⟨Z1952,Z6078,Z1952,Z1952⟩,⟨(R u53 Z2736 53),(R Z7115 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z546,Z3882,Z546,Z546⟩,⟨Z1364,Z5305,Z1364,Z1364⟩,⟨Z2138,Z6370,Z2138,Z2138⟩,⟨(R u57 Z2929 57),Z7298,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4540 u120 120),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1544,(R Z5659 u120 120),Z1544,Z1544⟩,⟨Z2353,Z6634,Z2353,Z2353⟩,⟨(R Z3208 u128 128),(R Z7483 u111 111),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3566,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1084,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1084,Z1084⟩,⟨Z1808,Z5846,Z1808,Z1808⟩,⟨Z2599,Z6944,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z347 4),Z3756,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z4899 u14 14) u78 78) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z1984,Z6162,Z1984,Z1984⟩,⟨(R u53 Z2754 53),Z7178,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4001 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1395 32),Z5388,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2212,Z6442,Z2212,Z2212⟩,⟨(R u57 Z2953 57),Z7371,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z897,Z4686,Z897,Z897⟩,⟨Z1564,Z5692,Z1564,Z1564⟩,⟨Z2402,Z6716,Z2402,Z2402⟩,⟨(R u64 (R u32 Z3274 32) 64),Z7634,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3616,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1117,(R (R Z4847 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u4 Z1838 4),Z5868,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2646,Z6995,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z389 1),Z3799,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5156 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,Z6253,Z2030,Z2030⟩,⟨Z2806,(R Z7199 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4042 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1445 u96 96),Z5493,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2267,Z6498,Z2267,Z2267⟩,⟨Z3024,Z7425,Z3024,Z3024⟩⟩,⟨⟨Z940,(R (R Z4753 u14 14) u78 78),Z940,Z940⟩,⟨(R u32 Z1611 32),(R Z5728 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u15 Z2419 15),(R Z6790 u111 111),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3335,Z7667,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,(R Z7675 u111 111),(R u1 Z8 1)⟩,⟨Z961,(R (R Z4760 u14 14) u78 78),Z961,Z961⟩,⟨(R u32 Z1617 32),(R Z5739 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u64 Z2457 64),Z6827,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3632,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1123,(R (R Z4852 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u68 Z1857 68),Z5954,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2666,(R Z7006 u111 111),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z421 65),Z3806,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,(R Z5174 u120 120),Z1299,Z1299⟩,⟨Z2046,Z6266,Z2046,Z2046⟩,⟨(R u53 Z2818 53),Z7230,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z709 15),Z4122,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1471,Z5508,Z1471,Z1471⟩,⟨Z2276,(R Z6522 u111 111),Z2276,Z2276⟩,⟨(R u64 Z3071 64),(R Z7431 u111 111),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3424,(R Z7766 u111 111),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R (R Z4779 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1694 65),(R Z5777 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2474 64),Z6907,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z254 u14 14),Z3679,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1160,(R (R Z4869 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u117 Z1913 117),Z6030,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2715 u120 120),(R Z7050 u111 111),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3866,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1331,(R Z5264 u120 120),Z1331,Z1331⟩,⟨(R Z2082 u120 120),Z6330,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2878,(R Z7275 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z725 15),(R Z4298 u120 120),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 Z1504 32),(R Z5568 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2321,Z6578,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7465 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3505,(R Z7834 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4797 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1764 u106 106),(R Z5812 u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6929 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z329 u79 79),Z3726,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1184 32),(R (R Z4888 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1965,Z6110,Z1965,Z1965⟩,⟨(R u117 Z2741 117),Z7150,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z3977 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1373,Z5328,Z1373,Z1373⟩,⟨Z2151,(R Z6390 u111 111),Z2151,Z2151⟩,⟨(R u121 Z2940 121),(R Z7304 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4619,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5668 u106 106) u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2362,(R Z6662 u111 111),Z2362,Z2362⟩,⟨Z3237,Z7515,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3574,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1098,(R (R Z4821 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1817,Z5855,Z1817,Z1817⟩,⟨Z2608,Z6971,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z365 68),Z3782,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1244 57),Z5062,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2001,Z6194,Z2001,Z2001⟩,⟨(R u53 Z2759 53),Z7184,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z599,(R (R Z4024 u14 14) u78 78),Z599,Z599⟩,⟨(R u32 Z1405 32),Z5405,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2230,Z6462,Z2230,Z2230⟩,⟨(R u121 Z2974 121),(R Z7385 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z908,Z4707,Z908,Z908⟩,⟨(R u15 Z1573 15),Z5706,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2408 15),Z6726,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u64 (R u32 Z3280 32) 64),Z7648,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3359,(R Z7685 u111 111),(R u1 Z16 1)⟩,⟨Z968,(R (R Z4765 u14 14) u78 78),Z968,Z968⟩,⟨(R u64 (R u32 Z1621 32) 64),(R (R Z5757 u106 106) u120 120),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u64 Z2462 64),Z6872,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3639,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1127,(R (R Z4857 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u68 Z1863 68),Z5974,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,(R Z7013 u111 111),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z428 65),Z3828,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,Z5186,Z1310,Z1310⟩,⟨Z2056,(R Z6284 u111 111),Z2056,Z2056⟩,⟨(R u53 Z2822 53),Z7234,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z713 15),Z4157,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1476,Z5531,Z1476,Z1476⟩,⟨(R Z2289 u106 106),Z6538,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3094,(R Z7441 u111 111),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3467,(R Z7784 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4783 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1712,(R (R Z5784 u106 106) u120 120),Z1712,Z1712⟩,⟨Z2498,Z6911,Z2498,Z2498⟩⟩,⟨⟨(R Z275 u78 78),Z3690,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1164,(R (R Z4875 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1935,Z6050,Z1935,Z1935⟩,⟨(R u53 Z2722 53),(R Z7079 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z523,Z3875,Z523,Z523⟩,⟨Z1339,(R Z5281 u120 120),Z1339,Z1339⟩,⟨(R u57 Z2095 57),Z6342,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2916 57),(R Z7280 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4405 u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1511 32),(R Z5582 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2345 u111 111),Z6602,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u64 Z3174 64),Z7472,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3531,(R Z7843 u111 111),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),(R (R Z4806 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1787,Z5821,Z1787,Z1787⟩,⟨Z2560,Z6936,Z2560,Z2560⟩⟩,⟨⟨Z334,Z3732,Z334,Z334⟩,⟨(R u32 Z1191 32),(R (R Z4892 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1972,Z6129,Z1972,Z1972⟩,⟨(R u117 Z2745 117),(R Z7160 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z3985 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1384,Z5361,Z1384,Z1384⟩,⟨Z2189,Z6409,Z2189,Z2189⟩,⟨(R (R u121 Z2945 121) u123 123),Z7337,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z877,Z4670,Z877,Z877⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5679,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2382,Z6682,Z2382,Z2382⟩,⟨(R (R Z3263 u111 111) u123 123),Z7567,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3589,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1104,(R (R Z4825 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u4 Z1827 4),(R Z5859 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2622,Z6976,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z372 68),Z3787,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),Z5072,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2010,Z6218,Z2010,Z2010⟩,⟨(R u53 Z2763 53),Z7191,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z619,(R (R (R Z4033 u14 14) u78 78) u120 120),Z619,Z619⟩,⟨Z1430,(R Z5414 u120 120),Z1430,Z1430⟩,⟨(R (R Z2240 u111 111) u123 123),Z6474,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u121 Z2981 121),Z7399,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z915,(R Z4720 u120 120),Z915,Z915⟩,⟨Z1597,(R Z5715 u106 106),Z1597,Z1597⟩,⟨Z2412,Z6749,Z2412,Z2412⟩,⟨(R u64 (R u32 Z3284 32) 64),(R Z7657 u111 111),(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R Z7720 u111 111),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R (R Z4770 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5765 u106 106),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u64 Z2466 64),Z6889,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u65 Z218 65),Z3645,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1135,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1135,Z1135⟩,⟨(R u53 Z1885 53),Z5989,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2692,(R Z7028 u111 111),Z2692,Z2692⟩⟩,⟨⟨Z440,Z3833,Z440,Z440⟩,⟨Z1317,Z5206,Z1317,Z1317⟩,⟨Z2065,Z6304,Z2065,Z2065⟩,⟨(R u117 Z2846 117),Z7250,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4174 u120 120),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1487,Z5541,Z1487,Z1487⟩,⟨Z2293,Z6546,Z2293,Z2293⟩,⟨(R (R Z3101 u123 123) u128 128),Z7451,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3489,(R Z7800 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4788 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1735,Z5789,Z1735,Z1735⟩,⟨(R (R Z2504 u111 111) u128 128),Z6915,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R Z280 u78 78),Z3710,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1175,(R (R Z4880 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1945,Z6066,Z1945,Z1945⟩,⟨(R u53 Z2732 53),Z7101,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z543,Z3879,Z543,Z543⟩,⟨Z1359,Z5290,Z1359,Z1359⟩,⟨(R u121 Z2126 121),Z6361,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),Z7295,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4509,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1531,Z5586,Z1531,Z1531⟩,⟨Z2349,(R Z6618 u111 111),Z2349,Z2349⟩,⟨(R Z3205 u128 128),Z7477,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3540,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1076,(R (R Z4812 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1791,(R Z5834 u120 120),Z1791,Z1791⟩,⟨Z2581,Z6941,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z341 4),Z3738,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z4896 u14 14) u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1976,Z6146,Z1976,Z1976⟩,⟨(R u117 Z2751 117),Z7173,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z3992 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1392 u123 123),(R Z5379 u106 106),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2198,Z6422,Z2198,Z2198⟩,⟨(R u57 Z2950 57),Z7356,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z887,Z4676,Z887,Z887⟩,⟨(R u32 Z1560 32),Z5686,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6713,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u64 (R u32 Z3271 32) 64),(R Z7602 u111 111),(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3595,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,(R (R Z4842 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u4 Z1834 4),(R Z5864 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2636,Z6982,Z2636,Z2636⟩⟩,⟨⟨(R u68 Z379 68),Z3793,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1276 121),(R Z5134 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2027 u111 111),Z6238,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2787 117),Z7196,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4038 u14 14) u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1442 u96 96),Z5453,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2245,Z6486,Z2245,Z2245⟩,⟨(R u57 Z3013 57),Z7421,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z926,Z4732,Z926,Z926⟩,⟨(R (R Z1603 u79 79) u96 96),Z5723,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u15 Z2416 15),Z6781,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3321,Z7663,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3415,(R Z7751 u111 111),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R (R Z4775 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u1 Z1663 1),(R Z5772 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2470 64),Z6901,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z244,Z3671,Z244,Z244⟩,⟨Z1154,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1154,Z1154⟩,⟨(R u117 Z1905 117),Z6006,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2706,Z7038,Z2706,Z2706⟩⟩,⟨⟨(R Z462 u14 14),Z3841,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1326,Z5247,Z1326,Z1326⟩,⟨Z2078,Z6316,Z2078,Z2078⟩,⟨(R u64 Z2864 64),Z7259,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4246,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1499,Z5558,Z1499,Z1499⟩,⟨Z2316,(R Z6557 u111 111),Z2316,Z2316⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7457,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3496,(R Z7812 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R (R Z4793 u14 14) u78 78),Z1023,Z1023⟩,⟨(R Z1760 u106 106),Z5801,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6923,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z310,Z3719,Z310,Z310⟩,⟨Z1179,(R (R Z4884 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1959,Z6082,Z1959,Z1959⟩,⟨(R u117 Z2737 117),Z7116,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3884,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1367,(R Z5308 u120 120),Z1367,Z1367⟩,⟨Z2145,Z6374,Z2145,Z2145⟩,⟨(R u121 Z2932 121),Z7299,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4546,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5660,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2354,(R Z6642 u111 111),Z2354,Z2354⟩,⟨Z3209,(R Z7486 u111 111),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3568,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,(R (R Z4817 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1813,(R Z5848 u120 120),Z1813,Z1813⟩,⟨Z2601,Z6947,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z351 4),Z3763,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z4900 u14 14) u78 78) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1986,Z6178,Z1986,Z1986⟩,⟨(R u53 Z2755 53),Z7179,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4006 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1396,Z5395,Z1396,Z1396⟩,⟨Z2215,Z6450,Z2215,Z2215⟩,⟨(R u57 Z2954 57),(R Z7374 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z899,Z4689,Z899,Z899⟩,⟨(R u15 Z1567 15),Z5697,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2403,Z6719,Z2403,Z2403⟩,⟨(R u64 Z3275 64),Z7639,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨Z175,Z3617,Z175,Z175⟩,⟨Z1118,(R (R Z4848 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u68 Z1848 68),(R Z5870 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2649,Z6997,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z392 1),Z3800,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1282,(R Z5161 u120 120),Z1282,Z1282⟩,⟨Z2032,Z6254,Z2032,Z2032⟩,⟨(R u53 Z2807 53),Z7200,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4044 u14 14) u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1446 u96 96),Z5494,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2268,Z6502,Z2268,Z2268⟩,⟨Z3052,Z7426,Z3052,Z3052⟩⟩,⟨⟨Z941,(R (R Z4754 u14 14) u78 78),Z941,Z941⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5730,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u15 Z2420 15),Z6791,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3337,(R Z7670 u111 111),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27380 ok27380)
