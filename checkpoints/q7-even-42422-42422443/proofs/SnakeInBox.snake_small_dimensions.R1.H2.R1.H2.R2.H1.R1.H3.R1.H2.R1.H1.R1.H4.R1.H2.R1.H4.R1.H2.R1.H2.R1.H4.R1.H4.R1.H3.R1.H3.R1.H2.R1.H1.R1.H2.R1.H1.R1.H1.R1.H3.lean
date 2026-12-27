import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s38957 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408175) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 6715425585324827770924) (lf 100617059377319) (lf 100617059377319)) (node (lf 1144019321196298398) (lf 1144026463994773580) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892455) (lf 7674674281662374150170) (lf 1892455) (lf 1892455))) (node (node (lf 9887797105876965343236) (lf 3318163) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915460059277) (lf 9298122879135705120814) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107521091) (lf 1022407284896333838) (lf 6107521091) (lf 6107521091)) (node (lf 7584194605) (lf 127554355527716) (lf 7584194605) (lf 7584194605))) (node (node (lf 118209782161559) (lf 11677319173) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691405347) (lf 138550679928886) (lf 3691405347) (lf 3691405347)) (node (lf 14295916739) (lf 1022435875957178438) (lf 14295916739) (lf 14295916739)) (node (lf 8121131093) (lf 1153040264211398712) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014031999119) (lf 138547525812344) (lf 105014031999119) (lf 105014031999119)) (node (lf 11511025036863824265240) (lf 125358016593996) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8265118743802991411352) (lf 6124994650483552600078) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 14093884496544365527102))) (node (node (node (lf 1597587) (lf 3309881) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 119858310889516) (lf 7046766631) (lf 7046766631)) (node (lf 55531042086981) (lf 8486511197877514797142) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243881) (lf 91270202834976) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11745239183) (lf 3539303) (lf 11745239183) (lf 11745239183)) (node (lf 26941189349415) (lf 102266661453876) (lf 26941189349415) (lf 26941189349415)) (node (lf 12248998395249496195084) (lf 1044959918455324698) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523751535) (lf 1153040263003439142) (lf 8523751535) (lf 8523751535))) (node (node (lf 1253527) (lf 12483354682) (lf 1253527) (lf 1253527)) (node (lf 31339638579237) (lf 981884782378696758) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771141) (lf 15571116136) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523817079) (lf 17181425726) (lf 8523817079) (lf 8523817079))) (node (node (lf 15100813471) (lf 918834390145531958) (lf 15100813471) (lf 15100813471)) (node (lf 94905178115550791936065562) (lf 123159664394326) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 137453652033690) (lf 1153049057485979662) (lf 137453652033690) (lf 137453652033690)) (lf 3162371))) (node (node (node (lf 598033) (lf 3211591) (lf 598033) (lf 598033)) (node (lf 15637881001) (lf 1144008871808729132) (lf 15637881001) (lf 15637881001)) (node (lf 12027664485213765386246) (lf 9371981937213971415130) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 909421) (lf 7674728328156437577760) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 3473779) (lf 5436219409) (lf 5436219409)) (node (lf 131403519221903) (lf 918833287546896436) (lf 131403519221903) (lf 131403519221903)) (node (lf 13624729743) (lf 1044959919126413348) (lf 13624729743) (lf 13624729743)) (node (lf 13577312605488510795824) (lf 7674692308155511570480) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550660251) (lf 15301640199) (lf 12550660251) (lf 12550660251)) (node (lf 31339772796951) (lf 1144014369366933558) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 7674539165976971395084) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 118761215164496) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8338730055520019054755) (lf 15436333158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570810925) (lf 15033303136) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401457315872) (lf 6789194535126662774806) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244301))) (node (node (node (lf 1006739467) (lf 3359063) (lf 1006739467) (lf 1006739467)) (node (lf 12550758539) (lf 117659421818926) (lf 12550758539) (lf 12550758539)) (node (lf 7047028805) (lf 1144040757645934694) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 7231916400593078714404) (lf 1941707) (lf 1941707))) (node (node (lf 1728659) (lf 3441021) (lf 1728659) (lf 1728659)) (node (lf 62125695672337) (lf 1144013269855240244) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027432137) (lf 1022435875017654328) (lf 14027432137) (lf 14027432137)) (node (lf 2007267) (lf 17181311024) (lf 2007267) (lf 2007267))) (node (node (lf 1269901) (lf 117656804786262) (lf 1269901) (lf 1269901)) (node (lf 105015642841255) (lf 9371900854828492554298) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882121) (lf 1153018271025725452) (lf 66526426882121) (lf 66526426882121)) (lf 14020088513050675347516)) (node (node (lf 1026915284316102818) (lf 1035951070201561184) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216705583) (lf 16912449656) (lf 69823216705583) (lf 69823216705583)) (node (lf 811043) (lf 107762206408726) (lf 811043) (lf 811043)) (lf 3244321)))) (node (node (node (node (lf 155659) (lf 3260721) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 100067101294636) (lf 127005338427555) (lf 127005338427555)) (node (lf 4765294659) (lf 981901274516242516) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 7674728324857902694426) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13758472331) (lf 3473761) (lf 13758472331) (lf 13758472331)) (node (lf 130304812916909) (lf 9298140893534214635566) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698520779) (lf 1022431474152505358) (lf 14698520779) (lf 14698520779)) (node (lf 8389501005) (lf 7674674288259443916838) (lf 8389501005) (lf 8389501005))) (node (node (lf 118209782210711) (lf 12080021509) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282405043) (lf 8412634131997808754742) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1022435876628267088) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 140749837156408) (lf 8389566517) (lf 8389566517))) (node (node (lf 855771900802187406) (lf 1026915283644481580) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 101717040857240) (lf 138552156323916) (lf 101717040857240) (lf 101717040857240)) (node (lf 1008925627771322520) (lf 87970459942926) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 1153061709118619886))) (node (node (node (lf 303109) (lf 3440955) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 11543642156) (lf 3825606697) (lf 3825606697)) (node (lf 117111747289283) (lf 1026938370838528086) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500738633) (lf 7674638256163890004000) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11745353871) (lf 3441003) (lf 11745353871) (lf 11745353871)) (node (lf 34637770711055) (lf 119858847760436) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082829) (lf 828750299010629664) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 140748629196838) (lf 8523735087) (lf 8523735087))) (node (node (lf 1319065) (lf 14227767303) (lf 1319065) (lf 1319065)) (node (lf 11363716797751741530148) (lf 1008906380142968886) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1761367) (lf 127558583386206) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 8560226106682844512324) (lf 8523800679) (lf 8523800679))) (node (node (lf 15100813457) (lf 100066162311222) (lf 15100813457) (lf 15100813457)) (node (lf 103916399648923) (lf 14362280022) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034775) (lf 6936696430122569564182) (lf 53332690034775) (lf 53332690034775)) (lf 3416479))) (node (node (node (lf 1187975) (lf 3375437) (lf 1187975) (lf 1187975)) (node (lf 3959791659) (lf 100067235512366) (lf 3959791659) (lf 3959791659)) (node (lf 14430036163) (lf 1026943867859796064) (lf 14430036163) (lf 14430036163)) (node (lf 892971) (lf 108862389141536) (lf 892971) (lf 892971))) (node (node (lf 14026940559) (lf 3375481) (lf 14026940559) (lf 14026940559)) (node (lf 105015105872015) (lf 9371900851529957670964) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074081079438) (lf 1022435873809694758) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 958563) (lf 8560145030894435418160) (lf 958563) (lf 958563))) (node (node (lf 12550627467) (lf 1106032) (lf 12550627467) (lf 12550627467)) (node (lf 31339772698647) (lf 117660227125306) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270019068102) (lf 7674566187574735667212) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 113643491687329514818043960) (lf 17181573200) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 55528894341157) (lf 17046945918) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021045) (lf 126459138850916) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709622460577) (lf 8560081966206000955414) (lf 123709622460577) (lf 123709622460577)) (lf 3211535))) (node (node (node (lf 10403029131) (lf 3178841) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 126455514972206) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512069) (lf 1144052852273938544) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 1153018272636338212) (lf 1958091) (lf 1958091))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 97318524526761) (lf 8412553067204515938358) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101206673) (lf 1044959920468590648) (lf 15101206673) (lf 15101206673)) (node (lf 2023651) (lf 103366441533496) (lf 2023651) (lf 2023651))) (node (node (lf 1548449) (lf 1008926172358901850) (lf 1548449) (lf 1548449)) (node (lf 7010591510958326464662) (lf 8412697184591615311930) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 8560117989505461846028) (lf 66526426865689) (lf 66526426865689)) (lf 1711436585663037500)) (node (node (lf 1368103) (lf 125354929684580) (lf 1368103) (lf 1368103)) (node (lf 105015911309487) (lf 8265096220299510841420) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859747) (lf 8560262110191096102934) (lf 1859747) (lf 1859747)) (lf 3178789)))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 8264961094718503436332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161584323) (lf 1026937271326900308) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 127553684439066) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918828891648401546) (lf 3391845) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739076749) (lf 1026916380069101614) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 140754333843470) (lf 1663115) (lf 1663115)) (node (lf 15906676941) (lf 1153024869840420902) (lf 15906676941) (lf 15906676941))) (node (node (lf 7896026205551489900678) (lf 12214919222) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550856883) (lf 9371864823832450269238) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 140752723771472) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 8560172059089269456956) (lf 16980549861) (lf 16980549861))) (node (node (lf 158331889188880) (lf 954858789118050350) (lf 158331889188880) (lf 158331889188880)) (node (lf 34638710399027) (lf 123159530176596) (lf 34638710399027) (lf 34638710399027)) (node (lf 52232909840411) (lf 107761669537806) (lf 52232909840411) (lf 52232909840411)) (lf 1148555360443678910))) (node (node (node (lf 188423) (lf 3277117) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 8265060173910305767468) (lf 11879653543) (lf 11879653543)) (node (lf 125908377215173) (lf 9298194958719975735382) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807456308923179341512744) (lf 6936804522011184791584) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2214731791) (lf 3408241) (lf 2214731791) (lf 2214731791)) (node (lf 91277957943850287122137102) (lf 12080513076) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 936861435992506508) (lf 10738229280) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2089199) (lf 7305739412282139934768) (lf 2089199) (lf 2089199))) (node (node (lf 14563942553) (lf 14362402902) (lf 14563942553) (lf 14563942553)) (node (lf 134702859493557) (lf 1035927977370370102) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 5903597691702104670220) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 140750642462788) (lf 7986798647) (lf 7986798647))) (node (node (lf 2886000675) (lf 102265185501242) (lf 2886000675) (lf 2886000675)) (node (lf 9224227824150620029082) (lf 125358956118106) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1576329145255452758) (lf 6789140491931134230550) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3178761))) (node (node (node (lf 1253521) (lf 3211601) (lf 1253521) (lf 1253521)) (node (lf 11745468587) (lf 9297978763947629002798) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 123153356292192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 118757993938976) (lf 909355) (lf 909355))) (node (node (lf 14027071633) (lf 3473785) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715651726) (lf 8486529193584326639668) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 972874283179769904) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 1153029268558086192) (lf 974931) (lf 974931))) (node (node (lf 120407194820755) (lf 16912539772) (lf 120407194820755) (lf 120407194820755)) (node (lf 65424633159703) (lf 126456320278586) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004270018969750) (lf 7231862344203410636812) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1007707) (lf 17181638744) (lf 1007707) (lf 1007707))) (node (node (lf 99517413499043) (lf 116558836662356) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685058221) (lf 139653278580836) (lf 12685058221) (lf 12685058221)) (node (lf 123709555343520) (lf 101165136543766) (lf 123709555343520) (lf 123709555343520)) (lf 3162391))) (node (node (node (lf 11476787339) (lf 3359067) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 139649654702126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399365) (lf 1022407284762116108) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 7231970443788607258660) (lf 2056395) (lf 2056395))) (node (node (lf 1745049) (lf 3473791) (lf 1745049) (lf 1745049)) (node (lf 97318457409680) (lf 116560447045686) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728595) (lf 1044959920737026108) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 7674728341350577111096) (lf 2056371) (lf 2056371))) (node (node (lf 88521357615255) (lf 1135026961925505114) (lf 88521357615255) (lf 88521357615255)) (node (lf 9076653869361651826838) (lf 9371954898024021098554) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 107761535320076) (lf 123709622509781) (lf 123709622509781)) (lf 9445872513900345131196)) (node (node (lf 56628003266595) (lf 10604183664) (lf 56628003266595) (lf 56628003266595)) (node (lf 140200551866543) (lf 8265123241897275113548) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 1153049058022850582) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162407)))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 102266124582956) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 116556286525524) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 7674584212968361459744) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1215997189231337478) (lf 3359079) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 8707709976289488486540) (lf 9298194936729743179822) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921869) (lf 124804636852246) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 8560181054193896308774) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893719) (lf 100064618741814) (lf 5972893719) (lf 5972893719)) (node (lf 12550824083) (lf 963870383332311094) (lf 12550824083) (lf 12550824083)) (node (lf 1531287650685304900) (lf 1044959922616074328) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16443547829) (lf 17181409340) (lf 16443547829) (lf 16443547829))) (node (node (lf 1297089471455625232) (lf 1008905283181477940) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 34638576115739) (lf 14228062292) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696389844702937114) (lf 9530228750) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 141304291885280))) (node (node (node (lf 1237127) (lf 3195205) (lf 1237127) (lf 1237127)) (node (lf 12416524453) (lf 981879284283686956) (lf 12416524453) (lf 12416524453)) (node (lf 1026937276696404162) (lf 1135024762164019286) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108541542568) (lf 8560118000500578123808) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3288473613) (lf 3539313) (lf 3288473613) (lf 3288473613)) (node (lf 105015240155303) (lf 8043699249423435006004) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027415751) (lf 140748226584608) (lf 14027415751) (lf 14027415751)) (node (lf 62129856913457) (lf 828759094768107568) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50031738707979) (lf 15033171973) (lf 50031738707979) (lf 50031738707979)) (node (lf 9002857885867424759972) (lf 100063612108854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 6493929530858903093260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783927) (lf 1153040265150922822) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013838499) (lf 14362591318) (lf 12013838499) (lf 12013838499)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (node (lf 53332689952801) (lf 7231871356900223533078) (lf 53332689952801) (lf 53332689952801)) (lf 3293449))) (node (node (node (lf 1646745) (lf 3391829) (lf 1646745) (lf 1646745)) (node (lf 11745452195) (lf 8264979110216524578862) (lf 11745452195) (lf 11745452195)) (node (lf 5973286983) (lf 9371981942711529554020) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 17181179936) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688749) (lf 9371972909123995729972) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 140752723509296) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 118759067680816) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 116557293158484) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015777091763) (lf 139650460008506) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882133) (lf 6789194529629104635916) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056411) (lf 2097246) (lf 2056411) (lf 2056411))) (node (node (lf 125905692598437) (lf 1008926173902405722) (lf 125905692598437) (lf 125905692598437)) (node (lf 1135011022429913260) (lf 139653412798566) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1153045214162190496) (lf 7674692293861860409366) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3195163))) (node (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 954858786567913518) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638077641) (lf 9396051980) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 7674728330355460833316) (lf 1941613) (lf 1941613))) (node (node (lf 10256632912558071889926) (lf 1294343) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3691421747) (lf 125356540198966) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 1022431477776384068) (lf 5839151171) (lf 5839151171)) (node (lf 9224480056518695862450) (lf 1153030368606601272) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282391) (lf 1144039658738401380) (lf 105014166282391) (lf 105014166282391)) (node (lf 66524279136297) (lf 116561923440716) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709622509721) (lf 9396011020) (lf 123709622509721) (lf 123709622509721)) (lf 2089087)) (node (node (lf 88859811120682653817520134) (lf 95669054717996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551833759) (lf 1008918474234003532) (lf 140200551833759) (lf 140200551833759)) (node (lf 9003074085041039229092) (lf 7674584209669826576410) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440941))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 98967589650476) (lf 127005338443943) (lf 127005338443943)) (node (lf 1144019321196232862) (lf 1135019264605880396) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731273252903) (lf 8560117997202043240474) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797121270128132100) (lf 3375457) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103915728511141) (lf 9371909855430677545006) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107521035) (lf 1022408384407977998) (lf 6107521035) (lf 6107521035)) (node (lf 8389501029) (lf 6789194543922755797030) (lf 8389501029) (lf 8389501029))) (node (node (lf 100615985488019) (lf 11677319175) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691405331) (lf 139650191573046) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 15235334214) (lf 14295916691) (lf 14295916691)) (node (lf 8121131061) (lf 12348801080) (lf 8121131061) (lf 8121131061))) (node (node (lf 7010483411371519295630) (lf 819749700785061932) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11511308765289750265880) (lf 126457528238156) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1008925627905638552) (lf 6789077437138304417806) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 115457101795695841518534718))) (node (node (node (lf 1597603) (lf 3326265) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 123156845821996) (lf 3288670245) (lf 3288670245)) (node (lf 97926090784102505085681668) (lf 1008923971792142422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642341) (lf 8560036935707285307424) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 96217938911371) (lf 3342697) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189349391) (lf 112162266251316) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124497688531386380) (lf 140747823931418) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584210991) (lf 11140841510) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780631) (lf 13690830855) (lf 10805780631) (lf 10805780631)) (node (lf 33538930286629) (lf 9371927874227233570870) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564368581) (lf 2097251) (lf 14564368581) (lf 14564368581)) (node (lf 8121147495) (lf 1153049060707205182) (lf 8121147495) (lf 8121147495))) (node (node (lf 123705863954585) (lf 1008906382693105718) (lf 123705863954585) (lf 123705863954585)) (node (lf 94905178124557991190806554) (lf 125358687682646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 137453651968154) (lf 7674539171474529533974) (lf 137453651968154) (lf 137453651968154)) (lf 3195139))) (node (node (node (lf 335897) (lf 3227975) (lf 335897) (lf 335897)) (node (lf 8560118009301034123428) (lf 1144008871808794668) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12027736542807803314182) (lf 1144034160576168026) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 893027) (lf 107762877497376) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 3506547) (lf 9731956877) (lf 9731956877)) (node (lf 105015105904807) (lf 8412670159695316156468) (lf 105015105904807) (lf 105015105904807)) (node (lf 16040648847) (lf 140752723410980) (lf 16040648847) (lf 16040648847)) (node (lf 13577312605488242360368) (lf 103365904662576) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14698143899) (lf 15301927012) (lf 14698143899) (lf 14698143899)) (node (lf 34638441930791) (lf 9372080996614564446262) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 8559982881516640485388) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164312) (lf 1153040265822011472) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1351717) (lf 1294448) (lf 1351717) (lf 1351717)) (node (lf 1423205656064114732) (lf 15033368672) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1585320401457250336) (lf 7231916392896497319958) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293453))) (node (node (node (lf 1812045835) (lf 3408215) (lf 1812045835) (lf 1812045835)) (node (lf 6862972516324592599178) (lf 119858445107246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973352521) (lf 1135033558257041510) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 7674638258362913259556) (lf 1941675) (lf 1941675))) (node (node (lf 10403111059) (lf 3473789) (lf 10403111059) (lf 10403111059)) (node (lf 11215841098488869093392) (lf 102266795671606) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206733) (lf 12348842040) (lf 15101206733) (lf 15101206733)) (node (lf 2007251) (lf 1044931877553291312) (lf 2007251) (lf 2007251))) (node (node (lf 1548443) (lf 117656804851798) (lf 1548443) (lf 1548443)) (node (lf 105015642841239) (lf 8265105217603160948794) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882073) (lf 7231952416195958210572) (lf 66526426882073) (lf 66526426882073)) (lf 1711436586065756220)) (node (node (lf 1026919682362613922) (lf 123155906494560) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 69823216672815) (lf 17046683768) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876195) (lf 8560172038198548529174) (lf 1876195) (lf 1876195)) (lf 3277089)))) (node (node (node (node (lf 548875) (lf 3309873) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 7527091331768779194412) (lf 127005875298467) (lf 127005875298467)) (node (lf 5570601027) (lf 1008922872280514644) (lf 5570601027) (lf 5570601027)) (node (lf 128108608413863) (lf 8560172040397571784730) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11611021453) (lf 3490145) (lf 11611021453) (lf 11611021453)) (node (lf 130304007577741) (lf 1008901981559586862) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 1022435872199081998) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 101166210285606) (lf 8389500973) (lf 8389500973))) (node (node (lf 6715326495144419672198) (lf 12080021511) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550840499) (lf 8486421108292781178934) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 13959454800) (lf 14698569923) (lf 14698569923)) (node (lf 7852564565) (lf 1153049060304551992) (lf 7852564565) (lf 7852564565))) (node (node (lf 855771900802154638) (lf 94568604106796) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 101717040758936) (lf 139651667968076) (lf 101717040758936) (lf 101717040758936)) (node (lf 1794139) (lf 90169483231246) (lf 1794139) (lf 1794139)) (lf 9445881521099734106302))) (node (node (node (lf 565253) (lf 3473723) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 11543707692) (lf 7046832169) (lf 7046832169)) (node (lf 125907840311491) (lf 9298185951520720978006) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738601) (lf 7969786161343779700768) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 6420178585566483398790) (lf 3457387) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91276186993368266130636814) (lf 123157382692916) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724033677) (lf 1022425977802244128) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 1153049059096592422) (lf 17114718439) (lf 17114718439))) (node (node (lf 1515673) (lf 14228185172) (lf 1515673) (lf 1515673)) (node (lf 11363716799950764785700) (lf 9371954895824997842998) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48934106587207) (lf 17181728862) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 13154107460) (lf 8523800663) (lf 8523800663))) (node (node (lf 1008894837821472912) (lf 12483543098) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105015911276699) (lf 138552827412566) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 7674566193072293806102) (lf 69825498701915) (lf 69825498701915)) (lf 3514795))) (node (node (node (lf 1253511) (lf 3391821) (lf 1253511) (lf 1253511)) (node (lf 3154468899) (lf 8264961095818015064110) (lf 3154468899) (lf 3154468899)) (node (lf 15503777987) (lf 9298185957018279116896) (lf 15503777987) (lf 15503777987)) (node (lf 909411) (lf 114359947362336) (lf 909411) (lf 909411))) (node (node (lf 11879456909) (lf 3408249) (lf 11879456909) (lf 11879456909)) (node (lf 7010555477762724118670) (lf 963869283820683316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130855844003982) (lf 1044959919260631078) (lf 130855844003982) (lf 130855844003982)) (node (lf 958547) (lf 7674728336952530599984) (lf 958547) (lf 958547))) (node (node (lf 14698111115) (lf 1106040) (lf 14698111115) (lf 14698111115)) (node (lf 34638307680295) (lf 119859250413626) (lf 34638307680295) (lf 34638307680295)) (node (lf 972895731106496662) (lf 87970325725196) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872496542763149099064) (lf 1044949469739335760) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88253503491431971867082756) (lf 1008918477321011276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685107373) (lf 15301738596) (lf 12685107373) (lf 12685107373)) (node (lf 141302345441441) (lf 6936804516513626652694) (lf 141302345441441) (lf 141302345441441)) (lf 3244303))) (node (node (node (lf 11476770955) (lf 3227993) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 11677859886) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399367) (lf 1144052852273938552) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 7231952429390097743908) (lf 1958059) (lf 1958059))) (node (node (lf 1482899) (lf 3383707) (lf 1482899) (lf 1482899)) (node (lf 97318524526737) (lf 837769593765707830) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085556937) (lf 140752723574840) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 1153024871048380472) (lf 2023635) (lf 2023635))) (node (node (lf 12684894349) (lf 1035947770123173978) (lf 12684894349) (lf 12684894349)) (node (lf 9076653869361651925158) (lf 9298140900131284402234) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 7674692288364302270476) (lf 66526963769417) (lf 66526963769417)) (lf 141304224719037)) (node (node (lf 30239724216359) (lf 125354929750116) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911309471) (lf 954875279242330188) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 10067099670) (lf 1876069) (lf 1876069)) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 8412535047308448284716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161600707) (lf 1035944470044786772) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 17181130778) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1171471) (lf 3424613) (lf 1171471) (lf 1171471)) (node (lf 6936768500368374268044) (lf 1026916380605972526) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504387) (lf 792716004433461270) (lf 14698504387) (lf 14698504387)) (node (lf 15906676909) (lf 7674701309857208188966) (lf 15906676909) (lf 15906676909))) (node (node (lf 1253401) (lf 963870381587218437) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 954863184614424630) (lf 12282388643) (lf 12282388643)) (node (lf 48933972369477) (lf 14496325720) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549845) (lf 114361826410556) (lf 16980549845) (lf 16980549845))) (node (node (lf 1297089471455625232) (lf 1144009973467955246) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 34638710399003) (lf 125358553464916) (lf 34638710399003) (lf 34638710399003)) (node (lf 50033349713947) (lf 114358739402766) (lf 50033349713947) (lf 50033349713947)) (lf 141304359002337))) (node (node (node (lf 319495) (lf 3309887) (lf 319495) (lf 319495)) (node (lf 12416524455) (lf 918828889500385324) (lf 12416524455) (lf 12416524455)) (node (lf 125908377247941) (lf 9371981935014948159574) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608659657) (lf 7231952427191074488352) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288473615) (lf 3441009) (lf 3288473615) (lf 3288473615)) (node (lf 91277957943849737030778894) (lf 12080578612) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062963875027697804) (lf 15235022880) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718383) (lf 7674674293757002055728) (lf 17114718383) (lf 17114718383))) (node (node (lf 14564139161) (lf 14630469637) (lf 14564139161) (lf 14564139161)) (node (lf 12416622757) (lf 1035927977907241014) (lf 12416622757) (lf 12416622757)) (node (lf 52232641470535) (lf 6493893502061884063756) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986667575) (lf 114362497499206) (lf 7986667575) (lf 7986667575))) (node (node (lf 87650737709102135901454371) (lf 102265185566778) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 9224227824150619963546) (lf 126458467762266) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 7231862349700968775702) (lf 1843297) (lf 1843297)) (lf 3211529))) (node (node (node (lf 1384593) (lf 3244369) (lf 1384593) (lf 1384593)) (node (lf 11611234467) (lf 9371765740242601426990) (lf 11611234467) (lf 11611234467)) (node (lf 1646665) (lf 1144037459111051360) (lf 1646665) (lf 1646665)) (node (lf 811083) (lf 972865486751203360) (lf 811083) (lf 811083))) (node (node (lf 14027202705) (lf 3506553) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715618958) (lf 1026919678603984948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418185) (lf 11811971120) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 1153030368069730352) (lf 974899) (lf 974899))) (node (node (lf 102815008776331) (lf 17046683653) (lf 102815008776331) (lf 102815008776331)) (node (lf 93696104730989123407855654) (lf 12483166266) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 7674584201973245181964) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007675) (lf 140751984640088) (lf 1007675) (lf 1007675))) (node (node (lf 125905692565667) (lf 1026938373388664918) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100905971885) (lf 15435956326) (lf 139100905971885) (lf 139100905971885)) (node (lf 140752589619360) (lf 8560117995003019984918) (lf 140752589619360) (lf 140752589619360)) (lf 3227927))) (node (node (node (lf 13624270987) (lf 3391835) (lf 13624270987) (lf 13624270987)) (node (lf 90673421184014633310388236) (lf 9298077843139431333934) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564270277) (lf 1022413881831981068) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 7674692301558441803812) (lf 2056363) (lf 2056363))) (node (node (lf 1745077) (lf 3506559) (lf 1745077) (lf 1745077)) (node (lf 97318457376912) (lf 117659958689846) (lf 97318457376912) (lf 97318457376912)) (node (lf 5839167571) (lf 1022435875420307518) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 107764488110136) (lf 1859795) (lf 1859795))) (node (node (lf 88521357615247) (lf 1035951068658057312) (lf 88521357615247) (lf 88521357615247)) (node (lf 9076653868811560468630) (lf 8486529196882861523002) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 8560172032700990390284) (lf 119311441764553) (lf 119311441764553)) (lf 1153060609606975676)) (node (node (lf 56628540203047) (lf 139648580960368) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551866527) (lf 8412697194487219961932) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076771388835266596) (lf 7674566195271317061658) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227943)))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 112161729380396) (lf 2751782949) (lf 2751782949)) (node (lf 55531042021443) (lf 1135023662652391508) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500755045) (lf 90170691190816) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 96216999387275) (lf 3408231) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 9371981913024715604014) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 1022407285701640218) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413527748780) (lf 1153030367398641702) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3825475609) (lf 1135007170716205110) (lf 3825475609) (lf 3825475609)) (node (lf 6863008549520194945170) (lf 963870383869182006) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531287650886656068) (lf 140751984681048) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 16443416757) (lf 140750105591868) (lf 16443416757) (lf 16443416757))) (node (node (lf 1297089471455625232) (lf 98966650617908) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 32439015923739) (lf 138552693194836) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696388194831515674) (lf 127552879132686) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 141304291885280))) (node (node (node (lf 1368199) (lf 3227973) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 1026915280557473836) (lf 15637749925) (lf 15637749925)) (node (lf 1026937276964839618) (lf 1144031961552978006) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1049465172316979368) (lf 7231970441589584003104) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957261) (lf 3359091) (lf 5435957261) (lf 5435957261)) (node (lf 97318524477583) (lf 8265060178308352278580) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415695) (lf 1022408385884373028) (lf 14027415695) (lf 14027415695)) (node (lf 62129454063665) (lf 8560118009296671146032) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1270046982567772170) (lf 15033171975) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1499191) (lf 1135007169977909302) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 6789077436038792790028) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 127556637229126) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476983971) (lf 14631026778) (lf 11476983971) (lf 11476983971)) (node (lf 33539064504365) (lf 139652607492186) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287299617) (lf 7305658333195195957270) (lf 53332287299617) (lf 53332287299617)) (lf 3326217))) (node (node (node (lf 1646761) (lf 3424597) (lf 1646761) (lf 1646761)) (node (lf 12550791339) (lf 9297996778346138517550) (lf 12550791339) (lf 12550791339)) (node (lf 7047028807) (lf 1144039658134306916) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 140748226543648) (lf 1958125) (lf 1958125))) (node (node (lf 1237139) (lf 3375485) (lf 1237139) (lf 1237139)) (node (lf 62125695688745) (lf 1035926877858742324) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192721) (lf 855785090914435128) (lf 62128917192721) (lf 62128917192721)) (node (lf 111830139851395718072385586) (lf 972874282844225584) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1319067) (lf 1135023663390621780) (lf 1319067) (lf 1319067)) (node (lf 105015777091735) (lf 8412634134196832010298) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348809) (lf 7231916387398939181068) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056379) (lf 17181769832) (lf 2056379) (lf 2056379))) (node (node (lf 125906229469349) (lf 119857371545690) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 983152) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 103364159832086) (lf 827491) (lf 827491)) (lf 3244315))) (node (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 8265105211006091182126) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638143177) (lf 15234859020) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 8560172045895129923620) (lf 7584194661) (lf 7584194661))) (node (node (lf 10256777027746147745798) (lf 1294471) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3959857203) (lf 126456051843126) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 13154148420) (lf 6107586627) (lf 6107586627)) (node (lf 2007157) (lf 114361557975096) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282383) (lf 1144040757645852679) (lf 105014166282383) (lf 105014166282383)) (node (lf 66524279136281) (lf 117661435084876) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622493385) (lf 127552744914956) (lf 123709622493385) (lf 123709622493385)) (lf 14093884496544902529118)) (node (node (lf 96218610196643) (lf 7822203208151649861676) (lf 96218610196643) (lf 96218610196643)) (node (lf 140200551768223) (lf 9298185946023162839116) (lf 140200551768223) (lf 140200551768223)) (node (lf 8707908163813707907236) (lf 7674593216869081333786) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457325))))) (node (node (node (node (node (lf 286727) (lf 3522863) (lf 286727) (lf 286727)) (node (lf 127005875314855) (lf 8264952087519248678956) (lf 127005875314855) (lf 127005875314855)) (node (lf 1144019320927797406) (lf 963886876006727764) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 108203214782563847118798918) (lf 1153022670011826202) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797121270329483268) (lf 3408225) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318390243469) (lf 981880383795314734) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679563) (lf 1022418280012775438) (lf 1679563) (lf 1679563)) (node (lf 7315693645) (lf 96768163708966) (lf 7315693645) (lf 7315693645))) (node (node (lf 118208171532435) (lf 11678048302) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959840803) (lf 7896125297933001785398) (lf 3959840803) (lf 3959840803)) (node (lf 14698602707) (lf 124807858077766) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 127555697705016) (lf 8389566565) (lf 8389566565))) (node (node (lf 720663361889681550) (lf 11544018988) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 833265998702641304) (lf 13691125836) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 977398781112287384) (lf 6493974567954688507918) (lf 977398781112287384) (lf 977398781112287384)) (lf 141304358953151))) (node (node (node (lf 873787397950750854) (lf 3359035) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 3825541157) (lf 125355869110316) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115941660810297348) (lf 1008923972329013334) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227529) (lf 6789194540624220913696) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10671480971) (lf 3359083) (lf 10671480971) (lf 10671480971)) (node (lf 34637904994343) (lf 116560312827956) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124496039062568972) (lf 792721501991600160) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 17181229094) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 13691314252) (lf 12416393367) (lf 12416393367)) (node (lf 93091568025198314593337380) (lf 8486511180285328752694) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449557) (lf 2097379) (lf 16443449557) (lf 16443449557)) (node (lf 8121147479) (lf 8560181070686570725444) (lf 8121147479) (lf 8121147479))) (node (node (lf 123705863954577) (lf 1026920781202620470) (lf 123705863954577) (lf 123705863954577)) (node (lf 105016045559987) (lf 126458199326806) (lf 105016045559987) (lf 105016045559987)) (node (lf 1126020317460381850) (lf 8559982887014198624278) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227907))) (node (node (node (lf 598041) (lf 3260743) (lf 598041) (lf 598041)) (node (lf 1400875) (lf 98967723868206) (lf 1400875) (lf 1400875)) (node (lf 12027736550504451858438) (lf 1135026961187274842) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1007725) (lf 8560172043696106668064) (lf 1007725) (lf 1007725))) (node (node (lf 10805715087) (lf 3539315) (lf 10805715087) (lf 10805715087)) (node (lf 96218744414351) (lf 954862084565925940) (lf 96218744414351) (lf 96218744414351)) (node (lf 130855844004038) (lf 1022413883576811558) (lf 130855844004038) (lf 130855844004038)) (node (lf 13577312604388730732592) (lf 1153024870511509552) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627475) (lf 15435874311) (lf 12550627475) (lf 12550627475)) (node (lf 34638441930775) (lf 112162668904506) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 6493974566855176880140) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164280) (lf 13959413840) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 55528894275619) (lf 1294456) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399665325) (lf 138553498501216) (lf 103916399665325) (lf 103916399665325)) (node (lf 12986944728738332016672) (lf 7674638250666331865110) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3326221))) (node (node (node (lf 1812062219) (lf 3424599) (lf 1812062219) (lf 1812062219)) (node (lf 1417261) (lf 123156980039726) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 1144040757646000230) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 96768029491236) (lf 1958115) (lf 1958115))) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (node (lf 91882494582086001678942224) (lf 8043618185729653817398) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027432081) (lf 12349038648) (lf 14027432081) (lf 14027432081)) (node (lf 2007219) (lf 140749300285488) (lf 2007219) (lf 2007219))) (node (node (lf 12684845197) (lf 1135024762902249558) (lf 12684845197) (lf 12684845197)) (node (lf 105015642742935) (lf 8412679170193105797178) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 7674674273965792755724) (lf 66526963769429) (lf 66526963769429)) (lf 1711436586065690684)) (node (node (lf 1026919682631049378) (lf 1135030262003892320) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1432179320012849198) (lf 139654889193596) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1892579) (lf 114359276273686) (lf 1892579) (lf 1892579)) (lf 3359011)))) (node (node (node (node (lf 286739) (lf 3375413) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 7896026213243641315372) (lf 127005875364007) (lf 127005875364007)) (node (lf 13356277955) (lf 1008922872817385556) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 114359544709146) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13758505101) (lf 3514795) (lf 13758505101) (lf 13758505101)) (node (lf 103915460010125) (lf 9371954891426951331886) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663171) (lf 15234875406) (lf 1663171) (lf 1663171)) (node (lf 7315497005) (lf 8560118003799113007142) (lf 7315497005) (lf 7315497005))) (node (node (lf 7895918115861830975622) (lf 12080701492) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170915) (lf 918834387595395126) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 15235416144) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 7674728343549600366652) (lf 7852564533) (lf 7852564533))) (node (node (lf 855771350710796430) (lf 11678236718) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101716906541208) (lf 117661971955796) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232909905995) (lf 6789194530728616263694) (lf 52232909905995) (lf 52232909905995)) (lf 1153061709118619838))) (node (node (node (lf 1105927) (lf 3506491) (lf 1105927) (lf 1105927)) (node (lf 7046897705) (lf 138550008840236) (lf 7046897705) (lf 7046897705)) (node (lf 125908377182403) (lf 1035945569556414550) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642313) (lf 96767761055776) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 125356405981236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 936836690067718176) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958119) (lf 7010591507102250238000) (lf 1958119) (lf 1958119))) (node (node (lf 1777817) (lf 14362001413) (lf 1777817) (lf 1777817)) (node (lf 12685058227) (lf 8486529194683838267446) (lf 12685058227) (lf 12685058227)) (node (lf 52232775721031) (lf 140753059471464) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 127556503011396) (lf 8523800631) (lf 8523800631))) (node (node (lf 1335331) (lf 1008908581716361274) (lf 1335331) (lf 1335331)) (node (lf 105015911211163) (lf 139652339056726) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 87970996813846) (lf 69825498701911) (lf 69825498701911)) (lf 3547567))) (node (node (node (lf 1384583) (lf 3457357) (lf 1384583) (lf 1384583)) (node (lf 3959808043) (lf 819750797209681966) (lf 3959808043) (lf 3959808043)) (node (lf 127008023044291) (lf 1035951067651424352) (lf 127008023044291) (lf 127008023044291)) (node (lf 1007727) (lf 936836689732173856) (lf 1007727) (lf 1007727))) (node (node (lf 14026940557) (lf 3424633) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 981883682330198068) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130855843971214) (lf 140752723427366) (lf 130855843971214) (lf 130855843971214)) (node (lf 958515) (lf 107763951239216) (lf 958515) (lf 958515))) (node (node (lf 14698373275) (lf 16912449541) (lf 14698373275) (lf 14698373275)) (node (lf 30239992635415) (lf 123157785346106) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004270019068054) (lf 8560009903114404757516) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1024123) (lf 140751447769168) (lf 1024123) (lf 1024123))) (node (node (lf 88255274378863047984037892) (lf 1026932875830526028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021037) (lf 15301804132) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345375905) (lf 7231952421693516349462) (lf 141302345375905) (lf 141302345375905)) (lf 3260687))) (node (node (node (lf 13624254603) (lf 3277145) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350157) (lf 11677925422) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270279) (lf 1022395190134030348) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 7674674287159932289060) (lf 1859787) (lf 1859787))) (node (node (lf 1745043) (lf 3408255) (lf 1745043) (lf 1745043)) (node (lf 797232803100295312) (lf 837769594302578742) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085556881) (lf 12617277500) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 7674701319752812838968) (lf 2023603) (lf 2023603))) (node (node (lf 1548429) (lf 119855828041818) (lf 1548429) (lf 1548429)) (node (lf 9076653869361651925142) (lf 9371927876426256826426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769369) (lf 1153024868095590412) (lf 66526963769369) (lf 66526963769369)) (lf 141304224653501)) (node (node (lf 56628003282983) (lf 126454441377894) (lf 56628003282983) (lf 56628003282983)) (node (lf 140200551866551) (lf 8412679180088710447180) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731139018789) (lf 127553416003606) (lf 57731139018789) (lf 57731139018789)) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447494) (lf 8486322023603420708908) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14161633475) (lf 1035944470581657684) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 1153049058291286042) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1215980696489771014) (lf 3457381) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 8707709976289488486564) (lf 1035923579323858990) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504331) (lf 1022425977131155478) (lf 14698504331) (lf 14698504331)) (node (lf 16980484301) (lf 7969849215037097885734) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797335) (lf 963870384875814966) (lf 2214797335) (lf 2214797335)) (node (lf 12282388627) (lf 8043744286519220420662) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623812) (lf 15235481688) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549813) (lf 1153040264479834172) (lf 16980549813) (lf 16980549813))) (node (node (lf 158336117121048) (lf 819754098831573044) (lf 158336117121048) (lf 158336117121048)) (node (lf 33539064487963) (lf 126458065109076) (lf 33539064487963) (lf 33539064487963)) (node (lf 12765696389844703002698) (lf 8560226076996030562318) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 141304291885280))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 15637749927) (lf 9371900847131911159852) (lf 15637749927) (lf 15637749927)) (node (lf 954875284611965122) (lf 117655798153302) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 128108608659625) (lf 7674674284960909033504) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435957263) (lf 3457393) (lf 5435957263) (lf 5435957263)) (node (lf 105015240155307) (lf 138550545711156) (lf 105015240155307) (lf 105015240155307)) (node (lf 1062962225558880396) (lf 87967574769696) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958063) (lf 7969822198936891752496) (lf 1958063) (lf 1958063))) (node (node (lf 1269787) (lf 14630469639) (lf 1269787) (lf 1269787)) (node (lf 12685058213) (lf 9298194941127789690934) (lf 12685058213) (lf 12685058213)) (node (lf 52232641372183) (lf 7674485122781442850828) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 936857580453101638) (lf 17114783975) (lf 17114783975))) (node (node (lf 11208532131) (lf 13691502668) (lf 11208532131) (lf 11208532131)) (node (lf 9224218816401005428890) (lf 14630649946) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018385) (lf 7674584207470803320854) (lf 53332690018385) (lf 53332690018385)) (lf 3227913))) (node (node (node (lf 1646737) (lf 3260753) (lf 1646737) (lf 1646737)) (node (lf 12550774955) (lf 102266258800686) (lf 12550774955) (lf 12550774955)) (node (lf 4899528773) (lf 1035953266674679908) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 10738188320) (lf 811051) (lf 811051))) (node (node (lf 7674638256168252850316) (lf 3539321) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8781505959233624260750) (lf 1026919679140855860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 15235153968) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 114361021104176) (lf 811091) (lf 811091))) (node (node (lf 120407194820747) (lf 17046683655) (lf 120407194820747) (lf 120407194820747)) (node (lf 93696104730989123407855638) (lf 12483231802) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1153011673955860492) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 1153049062452035672) (lf 2072827) (lf 2072827))) (node (node (lf 125906229436579) (lf 117658348290134) (lf 125906229436579) (lf 125906229436579)) (node (lf 16980091061) (lf 15436021862) (lf 16980091061) (lf 16980091061)) (node (lf 140752589553824) (lf 1153022669743390742) (lf 140752589553824) (lf 140752589553824)) (lf 3277079))) (node (node (node (lf 11476885643) (lf 3440987) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307651596) (lf 7896161322331974303790) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012101) (lf 1022425976460066828) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 1153024869706203172) (lf 1663147) (lf 1663147))) (node (node (lf 116560313385106) (lf 3539327) (lf 116560313385106) (lf 116560313385106)) (node (lf 97318323159184) (lf 119858981978166) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107603027) (lf 140750239850558) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 8560172056890246201400) (lf 1859763) (lf 1859763))) (node (node (lf 105014166282395) (lf 1135030260460388448) (lf 105014166282395) (lf 105014166282395)) (node (lf 1515577) (lf 1144016568390123578) (lf 1515577) (lf 1515577)) (node (lf 119311441764505) (lf 8560226075896518934540) (lf 119311441764505) (lf 119311441764505)) (lf 1153060609606910140)) (node (node (lf 88858040197222780681601030) (lf 138549069316216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015642808479) (lf 981896876469731404) (lf 105015642808479) (lf 105015642808479)) (node (lf 130307766132901) (lf 87971265249306) (lf 130307766132901) (lf 130307766132901)) (lf 3309863)))) (node (node (node (node (lf 1597579) (lf 3522871) (lf 1597579) (lf 1597579)) (node (lf 3288670247) (lf 116559775957036) (lf 3288670247) (lf 3288670247)) (node (lf 55530505183301) (lf 8486484176279750525014) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642343) (lf 8560027928508030550048) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 96217938927759) (lf 3424615) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709976289488437388) (lf 1135002771931463726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 1022418280818081818) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 114360350015526) (lf 1957999) (lf 1957999))) (node (node (lf 5972959257) (lf 1144014369366392839) (lf 5972959257) (lf 5972959257)) (node (lf 1482805) (lf 9371909859828724056118) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 140752723837016) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041811574325428) (lf 8560172060188781084734) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10805829785) (lf 837769596852715574) (lf 10805829785) (lf 10805829785)) (node (lf 94905178124558541550665770) (lf 139652204838996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825607806998102042) (lf 17181032462) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249059040))) (node (node (node (lf 1630343) (lf 3342661) (lf 1630343) (lf 1630343)) (node (lf 12416589993) (lf 9371972904725949218860) (lf 12416589993) (lf 12416589993)) (node (lf 1026937276964864197) (lf 1008926170815397978) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 128108541313192) (lf 7674692299359418548256) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3288604689) (lf 3391859) (lf 3288604689) (lf 3288604689)) (node (lf 105015240155279) (lf 8412634130898297126964) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027382927) (lf 1022413883442593828) (lf 14027382927) (lf 14027382927)) (node (lf 13577312605488510992464) (lf 7010609521500759752752) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671579283) (lf 15033491552) (lf 10671579283) (lf 10671579283)) (node (lf 34638441930803) (lf 1144014369366868022) (lf 34638441930803) (lf 34638441930803)) (node (lf 103367511432038389123694614) (lf 7674521151578461880332) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 140750776680518) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013854883) (lf 15033679968) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860085) (lf 125359358771296) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401457315920) (lf 7674593214670058078230) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178765))) (node (node (node (lf 900812294652559494) (lf 3473749) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 11745452171) (lf 112161863598126) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 1135032458745413732) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 1153049058693939232) (lf 1941731) (lf 1941731))) (node (node (lf 1269907) (lf 3391869) (lf 1269907) (lf 1269907)) (node (lf 62125695688721) (lf 1035926878395613236) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396644407632368042000) (lf 1022431476971077688) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023669) (lf 11811930160) (lf 2023669) (lf 2023669))) (node (node (lf 10805797005) (lf 981902375571374166) (lf 10805797005) (lf 10805797005)) (node (lf 135802505339063) (lf 9298077849736501100602) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769431) (lf 7674638245168773726220) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 140753058463838) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 119857371611226) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576148527) (lf 16912449648) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 1153024868766679062) (lf 843875) (lf 843875)) (lf 3178785))) (node (node (node (lf 42334217707533) (lf 3162463) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460059301) (lf 963865985285799982) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 140752723214348) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 936838888755429412) (lf 8389533805) (lf 8389533805))) (node (node (lf 100615985504407) (lf 11543085063) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187619) (lf 12214730806) (lf 3557187619) (lf 3557187619)) (node (lf 14430150867) (lf 15235317828) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 8560226100085774745656) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014032031895) (lf 1144040758250029158) (lf 105014032031895) (lf 105014032031895)) (node (lf 66524279119913) (lf 119860458373196) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709622493337) (lf 17181016076) (lf 123709622493337) (lf 123709622493337)) (lf 14093884496544902529086)) (node (node (lf 100616656707747) (lf 783720900679024684) (lf 100616656707747) (lf 100616656707747)) (node (lf 860289795624386718) (lf 9371972922318135263308) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9003056068993060733092) (lf 6789194537325686030362) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522861))))) (node (node (node (node (node (lf 548871) (lf 3244337) (lf 548871) (lf 548871)) (node (lf 100617059360931) (lf 6863008545114027376684) (lf 100617059360931) (lf 100617059360931)) (node (lf 1597507) (lf 963886876543598676) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 8560145018799807512602) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11610988683) (lf 3440993) (lf 11610988683) (lf 11610988683)) (node (lf 103915728511117) (lf 981880384332185646) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980291) (lf 1022425976594284558) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 8560081975002093977638) (lf 7315693613) (lf 7315693613))) (node (node (lf 118209782145171) (lf 1135002772669693998) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840787) (lf 8265060179407863906358) (lf 3959840787) (lf 3959840787)) (node (lf 14430134467) (lf 1044959921408114758) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 17181376568) (lf 8389566549) (lf 8389566549))) (node (node (lf 855771900802187414) (lf 1008900885134966828) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 101717040857256) (lf 13691191372) (lf 101717040857256) (lf 101717040857256)) (node (lf 1008925627905540248) (lf 7674566188674247294990) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 141304358887615))) (node (node (node (lf 106501) (lf 3391803) (lf 106501) (lf 106501)) (node (lf 7046766629) (lf 126455380754476) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115943860034904068) (lf 8486529212276024311894) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454227497) (lf 7231916398394055458848) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11745222795) (lf 3391851) (lf 11745222795) (lf 11745222795)) (node (lf 26941189316623) (lf 117659824472116) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124497688531337228) (lf 1022413883174158368) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449927727) (lf 1044926379995152422) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877015) (lf 14227767301) (lf 14563877015) (lf 14563877015)) (node (lf 11363716799950966136882) (lf 1008906379606097974) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1098997070630109380) (lf 2097403) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147447) (lf 114362363281476) (lf 8121147447) (lf 8121147447))) (node (node (lf 15100813465) (lf 1035927980457377846) (lf 15100813465) (lf 15100813465)) (node (lf 105016045559963) (lf 14362214486) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126020317460381850) (lf 6493974572352735019030) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260675))) (node (node (node (lf 79791760605869320014184452) (lf 3342663) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 6863008546213539004462) (lf 3154485291) (lf 3154485291)) (node (lf 14430052551) (lf 9372081016405773746266) (lf 14430052551) (lf 14430052551)) (node (lf 893003) (lf 7674737335355692335136) (lf 893003) (lf 893003))) (node (node (lf 11879456911) (lf 3252619) (lf 11879456911) (lf 11879456911)) (node (lf 105015105904783) (lf 954862085102796852) (lf 105015105904783) (lf 105015105904783)) (node (lf 114362766901390) (lf 1022425978204897318) (lf 114362766901390) (lf 114362766901390)) (node (lf 974965) (lf 104465416306736) (lf 974965) (lf 974965))) (node (node (lf 14698111123) (lf 15436144742) (lf 14698111123) (lf 14698111123)) (node (lf 65425170178103) (lf 116560715481146) (lf 65425170178103) (lf 65425170178103)) (node (lf 135804250415255) (lf 6789122472035066576908) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466033208) (lf 127557308317776) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 55528894308389) (lf 16912728188) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685107381) (lf 139653010145376) (lf 12685107381) (lf 12685107381)) (node (lf 141302345441489) (lf 96767089967126) (lf 141302345441489) (lf 141302345441489)) (lf 3162383))) (node (node (node (lf 9597722763) (lf 3490135) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131661) (lf 125356003328046) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047159881) (lf 138546787582064) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 8560081973902582349860) (lf 2056431) (lf 2056431))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795094032) (lf 8264979114614571089974) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101206729) (lf 101161714303032) (lf 15101206729) (lf 15101206729)) (node (lf 2056439) (lf 1153049059767681072) (lf 2056439) (lf 2056439))) (node (node (lf 1319053) (lf 1144031961552699399) (lf 1319053) (lf 1319053)) (node (lf 135802505322647) (lf 9298122885732774887482) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865737) (lf 101164465455116) (lf 66526426865737) (lf 66526426865737)) (lf 14020088513050675347516)) (node (node (lf 1026919682631073957) (lf 1035953269224816740) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1432213954964668462) (lf 7896161338824648720460) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1859779) (lf 8560226081394077073430) (lf 1859779) (lf 1859779)) (lf 3522851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 8043600165833586163756) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13624713411) (lf 9298167936022699835476) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 8560226083593100328986) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13758734477) (lf 3375461) (lf 13758734477) (lf 13758734477)) (node (lf 130304812884133) (lf 8486529190285791756334) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794251) (lf 1044959917650018318) (lf 1794251) (lf 1794251)) (node (lf 16980484325) (lf 1153022670817132582) (lf 16980484325) (lf 16980484325))) (node (node (lf 7896026202252887867526) (lf 12214255621) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170899) (lf 9298077847537477845046) (lf 12148170899) (lf 12148170899)) (node (lf 8043744303020015894674) (lf 1044959922079203408) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852433461) (lf 107764756545596) (lf 7852433461) (lf 7852433461))) (node (node (lf 1318945) (lf 918829992099020846) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 119860995244116) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 101164599672846) (lf 52232909905947) (lf 52232909905947)) (lf 1153061709118554302))) (node (node (node (lf 122887) (lf 3522875) (lf 122887) (lf 122887)) (node (lf 11342766245) (lf 139649520484396) (lf 11342766245) (lf 11342766245)) (node (lf 125907840344261) (lf 1035945570093285462) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642281) (lf 8560081971703559094304) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140973581) (lf 3375473) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943850287122169870) (lf 126455917625396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062963875027697860) (lf 1022431475360464928) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911023) (lf 7231952435987167510576) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416458905) (lf 14362001415) (lf 12416458905) (lf 12416458905)) (node (lf 12685090997) (lf 1026920778115612726) (lf 12685090997) (lf 12685090997)) (node (lf 52232775720983) (lf 140754334580840) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 17181474884) (lf 7986798679) (lf 7986798679))) (node (node (lf 2617548835) (lf 1026922980225876026) (lf 2617548835) (lf 2617548835)) (node (lf 9224227824150620029098) (lf 123159932829786) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 8560009908611962896406) (lf 69825364451415) (lf 69825364451415)) (lf 3383707))) (node (node (node (lf 1646727) (lf 3490125) (lf 1646727) (lf 1646727)) (node (lf 3154468875) (lf 819750797746552878) (lf 3154468875) (lf 3154468875)) (node (lf 15503909063) (lf 9298194964217533874272) (lf 15503909063) (lf 15503909063)) (node (lf 909387) (lf 8560226086891635212320) (lf 909387) (lf 909387))) (node (node (lf 11879587985) (lf 3449251) (lf 11879587985) (lf 11879587985)) (node (lf 8781442908838841073806) (lf 1008905280094470196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130855441318030) (lf 1022420481317765168) (lf 130855441318030) (lf 130855441318030)) (node (lf 974947) (lf 8560172052492199690288) (lf 974947) (lf 974947))) (node (node (lf 102815008776339) (lf 16912449543) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307581975) (lf 125356808634426) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 6493992581253686394892) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 14496284760) (lf 1040507) (lf 1040507))) (node (node (lf 95119098552483) (lf 1008922875367522388) (lf 95119098552483) (lf 95119098552483)) (node (lf 16980091067) (lf 138553766936676) (lf 16980091067) (lf 16980091067)) (node (lf 140752589619408) (lf 7674674279463350894614) (lf 140752589619408) (lf 140752589619408)) (lf 3293455))) (node (node (node (lf 10403045515) (lf 3293529) (lf 10403045515) (lf 10403045515)) (node (lf 33538124849165) (lf 138550143057966) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 1022405085738827788) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 8560118002699601379364) (lf 1859755) (lf 1859755))) (node (node (lf 1482905) (lf 3441023) (lf 1482905) (lf 1482905)) (node (lf 97318457409704) (lf 112162400469046) (lf 97318457409704) (lf 97318457409704)) (node (lf 1008921229187940496) (lf 15235252284) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056403) (lf 104465953177656) (lf 2056403) (lf 2056403))) (node (node (lf 103364831690892) (lf 119855828107354) (lf 103364831690892) (lf 103364831690892)) (node (lf 9076626847213796245654) (lf 1008908578629353530) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103971162662587912732344344) (lf 7674728317161321299980) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1153060609606975724)) (node (node (lf 30239724199971) (lf 1144040759793533030) (lf 30239724199971) (lf 30239724199971)) (node (lf 105015911243935) (lf 963882478497087564) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280644) (lf 17181098006) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 9371765739143089799212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8338874188302428700867) (lf 9371981933915436531796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 6789140497428692369440) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 3506533) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707655931444491223180) (lf 1035923579860729902) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 1022435872735952918) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 107763280150566) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410071) (lf 1026920779659116598) (lf 3825410071) (lf 3825410071)) (node (lf 12550824099) (lf 8412679167994082541622) (lf 12550824099) (lf 12550824099)) (node (lf 1531287650886656082) (lf 124809066037336) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 16443547861) (lf 127555966140476) (lf 16443547861) (lf 16443547861))) (node (node (lf 158336117121040) (lf 12080889908) (lf 158336117121040) (lf 158336117121040)) (node (lf 33539064422427) (lf 14227996756) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765696389844703002650) (lf 118756785979406) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 17249059068))) (node (node (node (lf 1171591) (lf 3547567) (lf 1171591) (lf 1171591)) (node (lf 11879653541) (lf 8412697176895033917484) (lf 11879653541) (lf 11879653541)) (node (lf 1026932878649893058) (lf 1144031961552912470) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108541542600) (lf 101165807632416) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2214731789) (lf 3482023) (lf 2214731789) (lf 2214731789)) (node (lf 97318524510351) (lf 139650057355316) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062963875027648652) (lf 1044959918857977888) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856913489) (lf 101166881374256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 50031738707987) (lf 14630838362) (lf 50031738707987) (lf 50031738707987)) (node (lf 16443154597) (lf 9371981917422762115126) (lf 16443154597) (lf 16443154597)) (node (lf 103367511432038939215151174) (lf 6124994649384040972300) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783959) (lf 8560226107782356140102) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476967587) (lf 14228373588) (lf 11476967587) (lf 11476967587)) (node (lf 9224227823600260169882) (lf 14630715482) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018337) (lf 90170020102166) (lf 53332690018337) (lf 53332690018337)) (lf 3260681))) (node (node (node (lf 1384601) (lf 3375445) (lf 1384601) (lf 1384601)) (node (lf 11611234443) (lf 7822257252446690033710) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 9298194966416557129828) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 127554087092256) (lf 614443) (lf 614443))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 9298185932829023305780) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 1044959919931719728) (lf 62127843418129) (lf 62127843418129)) (node (lf 811059) (lf 8560226095687728234544) (lf 811059) (lf 811059))) (node (node (lf 120409073901723) (lf 17046757502) (lf 120409073901723) (lf 120409073901723)) (node (lf 93696104730988573316399126) (lf 138550948364346) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 7674593209172499939340) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089211) (lf 15570108510) (lf 2089211) (lf 2089211))) (node (node (lf 99517413531813) (lf 1144031963700510806) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091053) (lf 138553901154406) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214162190496) (lf 7231970436092025864214) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3162395))) (node (node (node (lf 13624369291) (lf 3473755) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238057828838834188) (lf 954858786031042606) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564335817) (lf 1022435872064864268) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 7231979450987862016036) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1237015) (lf 1294341) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 140752723623998) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 7674737348549831868472) (lf 1728691) (lf 1728691))) (node (node (lf 88521357582479) (lf 1035953267681312868) (lf 88521357582479) (lf 88521357582479)) (node (lf 66524279136309) (lf 1144016568390189114) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509769) (lf 118756651761676) (lf 123709622509769) (lf 123709622509769)) (lf 1139548161054703804)) (node (node (lf 88859811084653856798556166) (lf 139648580960376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551833775) (lf 8486511192379956658252) (lf 140200551833775) (lf 140200551833775)) (node (lf 9003074085041039229124) (lf 7231862351899992031258) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375405)))) (node (node (node (node (lf 1335443) (lf 3277113) (lf 1335443) (lf 1335443)) (node (lf 3825541159) (lf 117659287601196) (lf 3825541159) (lf 3825541159)) (node (lf 55531042054213) (lf 981902374027870294) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243913) (lf 7305658338692754096160) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10671497359) (lf 3457383) (lf 10671497359) (lf 10671497359)) (node (lf 1433647) (lf 100067638165556) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531386436) (lf 10335576090) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211047) (lf 936839988267057190) (lf 7584211047) (lf 7584211047))) (node (node (lf 5973155865) (lf 12482723847) (lf 5973155865) (lf 5973155865)) (node (lf 33538930286643) (lf 981884781841825846) (lf 33538930286643) (lf 33538930286643)) (node (lf 14564368595) (lf 1859678) (lf 14564368595) (lf 14564368595)) (node (lf 2023543) (lf 1153040264614051902) (lf 2023543) (lf 2023543))) (node (node (lf 10805829777) (lf 12215107638) (lf 10805829777) (lf 10805829777)) (node (lf 94905178124558541550600218) (lf 119861129461846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 137453652033738) (lf 140747018584078) (lf 137453652033738) (lf 137453652033738)) (lf 17249042656))) (node (node (node (lf 204817) (lf 3162439) (lf 204817) (lf 204817)) (node (lf 15637815465) (lf 9371981911925203976236) (lf 15637815465) (lf 15637815465)) (node (lf 1630279) (lf 8486529214475047567450) (lf 1630279) (lf 1630279)) (node (lf 128108407095464) (lf 103364830920736) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 5436088337) (lf 3424627) (lf 5436088337) (lf 5436088337)) (node (lf 131404458762415) (lf 8486421107193269551156) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730767) (lf 1022435873675477028) (lf 16040730767) (lf 16040730767)) (node (lf 13577312605488510992432) (lf 7231970450385677025328) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671579275) (lf 15301640197) (lf 10671579275) (lf 10671579275)) (node (lf 31339772796967) (lf 1135007169977974838) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 82472767504396) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 1153049061244076102) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013887651) (lf 15302115428) (lf 12013887651) (lf 12013887651)) (node (lf 68723570860077) (lf 126458870415456) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944728738332016672) (lf 91269531746326) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3195149))) (node (node (node (lf 1138699) (lf 3490133) (lf 1138699) (lf 1138699)) (node (lf 12550758563) (lf 116559910174766) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 126451891175526) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 7231871364596804927524) (lf 2056429) (lf 2056429))) (node (node (lf 1466515) (lf 3416479) (lf 1466515) (lf 1466515)) (node (lf 62125695672361) (lf 98964100481076) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716465226405969936) (lf 972878681226281016) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056437) (lf 127555160834096) (lf 2056437) (lf 2056437))) (node (node (lf 12684894363) (lf 1008923973335646294) (lf 12684894363) (lf 12684894363)) (node (lf 101717107859607) (lf 954865383637680186) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348761) (lf 96766418878476) (lf 53332287348761) (lf 53332287348761)) (lf 1711436586065756268)) (node (node (lf 810742502202319010) (lf 1026943870946803808) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 69823216705591) (lf 17046683760) (lf 69823216705591) (lf 69823216705591)) (node (lf 811075) (lf 7674701301061115166742) (lf 811075) (lf 811075)) (lf 3211553))) (node (node (node (lf 9887652990688889487364) (lf 3277151) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 963865985822670894) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107537483) (lf 140754333827084) (lf 6107537483) (lf 6107537483)) (node (lf 7584194637) (lf 8560226089090658467876) (lf 7584194637) (lf 7584194637))) (node (node (lf 118208171548823) (lf 11543830572) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959873587) (lf 12214796342) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 1044959921273897028) (lf 14698586323) (lf 14698586323)) (node (lf 8121131109) (lf 118759604551736) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014032031887) (lf 139647037456496) (lf 105014032031887) (lf 105014032031887)) (node (lf 66524279119897) (lf 123158993305676) (lf 66524279119897) (lf 66524279119897)) (node (lf 1008925627905638600) (lf 1153049057351761932) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 14093884496544902398014)) (node (node (lf 127004935774371) (lf 783720901215895596) (lf 127004935774371) (lf 127004935774371)) (node (lf 1144019321196298414) (lf 9371981929517390020684) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9003074083391570215076) (lf 7231916395095520575514) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p38957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3a869c5af17413f96093810a8f7f3f943df50d188a2133a867cbe507c229ba40dc8cf1035433638690cb919e22fe45f86da901f237c40750c98fba431e46b87c6a18b231c3f0440181521002861c89f1055214642890c191b21efa85fc0cf00b942f642b8516a177011c0e6886d8fd61eca3dbc0470f6e21b285cd0b90f6921ae43590b9918e214a3f6c8c70fd942de064805ca16b3dac38386470ebd3d9e3aa8f66a1670dcc1b580e3024a0432858c7590d62123c3c886eb0b3d42663ac85a30b4219a484c50af8826103429350ad82823dee1e58f7aa1570c6418b902ea0831d5c3599040a15320bc41b887a9f4f1d4c1ef905890e33e9c4384ff58eaa3fd2853c0cf035521964678864a02f13fc2cf48a58cb21af480b88a4a14b1a842d7872b2071428e069805ca14320dc417489f916e227a7fdc75307be3fea84fc6610cb613142e3854a91d323a4412877d8e9e1df4369839ca13b3eb446d509b8d7e0b5c16650998dd61e4284bc65f0cb60fe47af509589ee16a42ca509381a613bc848c05b05e9423e37a8676a11b1ca4352877aa11719b437985a4a11308f41c65087890a12ba842c75b20fa0ed47b28317063240ca841c3cf0eb61c4c3ce87729f3f1d6c3b987750dca3e7a3ebc13b0fba235c3eb50818fc641fe3db8046a0fb1d6c33a825f04c23d8a83dc23b0c7920864408820a0f313dc29c50678ae2419a31dc75b07e21e3a305c60b0c751ebe3d787f6a0ef1a843bd48ab91561962818c7370f11169e3ad86f7062e0c6481885a6a0eb1d6c2d086f7076d23763838ac68f531ea446e50138ea211fc3449012a0e71ebc46d8760a0e3096c33b506f8eb6096c1f886b30f221bb41db506d8152132a835c433095d41a60a09052a0cf13f42a650658eb6096c1f886b3075e1bb43c850618d324182831c255079641860478298a0bf23ac43847818e9e1e0282ec44f1ec1416e38987729f2f1d6c7cb50598e5a1dfa445c74d11d223b43d787a911b621cc82c47ab8f56222a82cc5990b2e191c365875ea0af1a84396877aa0ab0f2c1774fff8eb60c447ff50538eb60c441f583b08b071e647ac457f8afe01642c145038a02140c01250518eb60fcc3c842f19fda1ffa177c2f100a60bba827c75b02ae3dca2a8c73f02120dca2a5c5510dd6152a826c6a90e9e1cb41f1877ca09712442468024a0931d3c3af9005208f1d3c39486a50ef918262ee8608a08b1794356844f0e761852821c48520291da634487070ed141061f8878aa07f0fdc3c5503d846a08bc2fc503b8bca17a410850399ede1dea453c7af114a1962400c659055a229c46f8800a06f196446d88eb114921e63d58878a06b237c4395033892a40c62498024a05f122c2438024a05b1dec7d2cfa510e540ae1e68697052940a630c8606a04f227447750258bce17a4012484d916e2132811c8f10ef5408634a8774a03f1afc80ec8dd11be22c280dcf69115d406634090030d7e1ffc80bc8eb115d405634c8fd2a02723b43d4887311d21ebc46d875f0d961652808c6a1201f1d3c3be500d8bc61c4434785f8a01702a412d83ef05a140262f186931fa5401e39f810906d940167f688e8900b1bdc2a947ad8f5a201244ec8cf1139400e12382d905590e261c48658a003032c1794fff87d60eba7fec08f05353fee17f839c9ff3093417f83a28ef71d3c3bd4ff789a21af27fac7130edd3fce2ca84a31fe321c447588489fdf21c47f6c8eb11b5200e45b88029fd7200c45b88f09fd3036c07a43838706011c40f87b7915a1eda7f3c22f036a078a7f2c8d90fbd3f8e05b819081bf038406f86f89fc30c2c1d74fdf82161cfc0864fdd86120db27b0c73d1ec13f6e37686f70a913f667ec8e25045a38ba7ecc229045638e2306c5e50c1a19da7ebc1b503c13f567ea8e4508ba393a7eac46508c239027e9c75b04aa19da7e8c6ad1f9f121433b4fcd807608cc02e4fcb87fa1acc2004fc984520e027e3c2510d32122433b4fc5807a11bc02e4fc38bca1d5c39a86f89f831a6414a4fbf88f218f23f5c8d90fd53ef6117803b036a084a41fc8d7107d13ae275805c9f7706842e94fb98eaa1a3c38887709f6f11e402e47679f6a1d9c46d87af104a22ec1ce86550db53ed632186490db60e747d9c8bf119e20a27d8c4ff1f1b1d647c64faf89e6155c29b41558d6a133a0a8c15102aa00927d6c8eb10493eae3a782ff0e5a0e8c7c2877c9f533e4c2de4fa791d6220a7d2c7a911d93e8e084818c9f4311240124f818bb61c343438f809f3f198c1d74f9d821215327cdc187057a06127ccc5570b7917de2f185f69f2f0ec41d986e50cc61dda7cac73f0df13e4e7b488829f2310ac0124f8f8eb214147c6c48f0b3d3dd63ac8f749f17178c21985fe9f131c2434583c10ec13e1e3a7877f0f021b1c32087609f0b23b4413c8df104d3e0e17d839c9f0307242f94f7f88ea18f27bec74f10e221cc3d787a911b623b43af86410ef53dee12a83b29ef30c442024f778e9e1dfc47687a910e611fc3468f710daa16527bac48f1ee714142d34f718e9e1aa4123877d1edf1964476838991be229a1c3c38900ae0e1a7b6c6fd0d121d827b5c75109ea16527b4c8eb11d13d9e38987769ecb169437b83b49ec71694285850d00493d862f286af041a18527afc7390f2118e6028805705e918de31b805b0c71) (ReplayFast.packedGroup 6 0x457e12d83ae90171ecc173c80b05cd457630d90a58d0a429286bd0d71fe5456e27185d4a2b3077419c515791da40d47f951559fde1d828a9c68b0ec13d9681a87a91ec945461e783fca29f1c5c2fb514d8e2217da8a5c43309fa15c438b8526a293138c8a3c48520d71a448355145879e1dca8a1c6610edd45062718485098944fe23f88b4a27b1acc818513b8bde44e628a885f112d44de344875ea26b1a4438b84330bed44ce3478ff4a2631bf4897c68921da3fbc3af512d8d6240c2895c55d1ea544a62b285bca2371a543b750ed89ee439e23f8594a1c310fc30250d78a2a434642d8874a17f1c042b28742a16b152c2a48509021542ce282859ea14b10842f750958aba1d0a82cc24d074540fe11f863ca0331ac43c4500390ca14da263c669098d3ff620684509ff315643a14ff388fe3daa7f6c02721ad3ed63a790a49f571d447f947678e9a1d9a038c03700e13e7600890d09f07442c8594f658e9a42d27b1c2d9203123ae3ac8f628c8b19147da48df8eb63d9246cc3df1f55235e2ee911a919f1cfc7ce48cd8eae40fa463c75b21d923163a98f829187177487348c18076438245dc23d217d22de3a78fec916b1d4484a48ad8d46400a455c6991ff922661ee8ff891231d3c82c439f8ea60e7a2f7c5db0bdd18162ee8604839b00a40e641cb8052072a211c02b0845109601584248107009c041407f804e01fa040c02701010216013808481f700c407d40f9806203e204bc02f012d02560178094813300bc04c41f7806607da0fcc03303f107d601981f4884f00ac2134443806a110a220c0350881111601a84448eff1d3c3bf46078bba181a425c8df1095216646f8858911b237c44847bb91d61eea3dcc8eb0f712186475889890ab23ac430400f915a003a404c8ad10111f3645687cc908b22b442a4843915a21123d2c8c70f4920ee463883a8fe7231c3f947d3918e1f4a41bc8c7108506ce41b81b2903b20dc40e4817906e205a3fec8370ff9219e446886690bf223442f484f911a213a454c8b71155228e45b88b49127233c4664811919e204242dc8cf10b520f64678892906b20d441e4881906a228a423c835108d20ce44088329017220440547f591021fd23f7c8810fdd1e8e46c87a29073236441c47d991b21f623d0c8d70f4121f646b887c8fe3235c3f846db918a1b6a3f3c8c30db51f9646086da8f7722ec36d4659915219620d9c7e703651ee63f281b2808f1eec02347b38f72011a3d8c7b3008d1e9e3d88046801f1e9c00747a58f4a003a3d1c7a3001d449e21086850e16129403d829b038617ca417c82f106e23d43c150298d3e1774814487391da237c439859c873b1d4c1ce43a38ea60e8a1d0c75307411d7e3a6875e8ecb1d343b24f6d8e9a3db23c1c74f0f0516663a885988b3b1d442ce45958ea216522cbc7510b2d166e3a8859a8be3176c2f845f38bb617ca7f2c0391fc9418e34c90629ef71d6c7bd50ad8eb642b231dc6b30c7540c63ab90309fbf00e47ef505b8eaa416a81ec5e3207940ae12a902aa0171ad480550218eaa40827b9c7591ee53f863ad8fe09faf08bc7eb420f8076083a108c03b0421084e01d8212842f00ec10b4451807a11423c6c7570f191e2e3ab878a8f1f1d5c3c747898eae1e223c8c7570f213d7e3ab8f5e842b00ec10a45a38eb2168a2d0c7590b410ede3ad83b68b3f1d642cf45a58eb2169280bc759202d1dce3aa8772838317a40e044178bce105a30ac5e50c29043601c810c821f00e4087411180720442055c0370155042e01c810a8bf3178c2fc45fd8bc617f2309c5e50c2518462f286108c1f179430743af8eb60eba1d8c75b07610ece3ad83b2876b1d6c1da4f898e9a3e222fdc5e30bf517fe2f185fe8eef1d543bb47758eaa1dd23b8c7550ee11dbe3aa876ea2331d3488c4c478e9a311a845c759211540ee01d903a9aab09b41348d548f431e840074071815601c40398676a24b2f7453782d91459448e22885e708261be2890c66f04c2097c37c911f8a0e1424012511d8cde19b403c9024a2371a9430351198ea21d4c5b54feb9fd60aca88bc687039209c288ac31107d61542623c7510e9e311a889c03d0a9530c6394872b1861444635486a51531386e72185ed1c35434600e849121a1443e24880a500f14436026801503c5442e01c803b06e541ce3a69072a2133da444751078bba1a9c398910691d309341f088e8a20f07cc30348e98d5220963a688e88f5f1ebc41251058e0a440e406832aa2031c1434187618e9a1d8287fc8130ff722dc3fd47638e9a1d8a7c1c24d1f0543f613c8676870708b41c14fed89ee16bc2cb48e98ec23fb447450fb8b5e1dea839d073104914fe29f86f8a1f30c6c37c50f78ea609341ee839ca1eb0c9444ac895116e204a879c893119e1fe2878c803105522fe46784f1117d3ece7d986da8fff23ac3ff50ef8436332a876c2b7057a0eda86bc04721ae02127f8cff1093d43ae45b88948f8f00bc46b87c7012943a63ab875b057a100a873c6a50c091ed646387b5008d42e685c8046a1cb26341f089aa90db011c43681caa1c7224c46788e0a1c30ae410850df8a8a062a86ec8690fa3235c3e850bf825e42fa45ec8df117a1b6a86dd0db14320ef450150db877e0f0455050d98326431686287d2a1af43043d950d58fc2066a3e7c80b1102)) (q (ReplayFast.packedGroup 6 0x4cbe0ee869305294cb644688b0a5674acc477532b8c4617c4994d3250e894c9e31185eea64b223446551b1a3622342991c13101a206aa990cf69201d22e63fe88b8a63f18642f7531d91461afa98dcf690ef54c6638483bd0ec148863499220a47b1d6c91e5317a0361af298ac7070ebd207688381f3114220741ab5313821a0fe4087531189de0324267530f9fa21142986c10f01cb039c07286f8a5d3121435a92e88247007c00d80c502ee048c055820702154c2e98187a6896f12dc33084b0a6130c5c12f83b4a60f074c982c6930bf13f3e21c84350d223f3a981c7d101f14c06331867509654bfe23c84ee899b1c642ff44c7898e133297ec6ab0f2142ee0198029035e42ec0fb87f10fd21e9c31281cca5f7108c3e2c8350f894be631e92f780ae161a97ac0d309dd4bce0288586a4ef015c93b400d81f200340fa52f189fe4bbe0a185a0a5db1acc1fd878ea5d7196c33484b2a5d31a6492552e78262161a972c619185d42ee014861f0c3242ea3e3c0650f8d4afe33e92bea5c7016c17948058e7e04244028550a5c31cf4357820d0c214b7e3308675052912b634b84a98e2a1dda1b8c4a9095a19da1b4c3710dda0da228ec51d0a421be296ec48509654b6e44f87e4a56f030c95b52d98372078a96bc3b902dd4b561a481af03f14b3603092cca5a743043e452d18d2619dc13f85f8a59f018404b52cd812a1f248608080a5971bd4374836e8efb1d4c96488a9105623c43be52c98d9e1b5c963d00f258b3e141ce52c3a23e4a542a481051f414b0611b81e2a57f407c3af5285a0964a1295ec7070ec54aee08a929f01b21f2c3e980faa573436c55a8a2d07762d5a95bc06701214ad624291bc880310041ff52b391261d12958c5af23a92b1e385870d0dfe2b1a957c7250aba16a429b52ad8c82403a955c5a91db54aa63dd88c8a54f0bfc3b352a5a1c617ba951c6d307394a86095832f07194a7e0328094a53b1aa41268824a537118c68752999a0233243018d18a1d3031c15e90e900e12b26380870315914a5e8b68762a52b447c2a652938e52411c81388c2a5231bdc2a64ffd88d23ff2947c89311dd423e3ad825b0d6a423c1da528d8eb60c447ca528b8dca0ed293ac31124e94a262798516a50f1ab41058614a50b1ab433b52838d521e0a940c811064d49fe38a83c906161dc493ec663076949ee17c921aa4f30c441b6523f84b648fa820c3f104b6410437683b6a2a71c1c8a952438d0a490a93bc05105e549d61f4927384b60eda252c47f094949c6390877ea4df49bc6028565186949be2ae8557183149b61068372a4d7038c08652698da2193c2ca526785f20d52932c25507960eba3c5c73907da1e2a931c3110df1498638d86f8a4bf1ab439d844f0c1d497623d863ea4b7072438685f0a4b30be486552578cae0e8a92ac5db2195494e1de88c4919b1ce435988cca4a31c8c865524f84a20a62926c7190df1492e1288676a49302dc042521f8d12487a51dc6830d1628ea923c4f50b2d491635983f10f21490e21085f2a4830f1c18591dd243148fe1e38fe0a4330f1c90c523d861644847f0523b87521be291ccfa50b31456638c9158a46f1d7c802877ea46b44841da52338e761be2918c4e3245f12148e2c6ad238948b6329859497f31a245fc522b8d161d7a914c6a91529489e2ac8538a44b1a248aa52238242042a910c1dd0bf1487e3458a32a43b1cec308521b8bba1cc4865521986160ec290bc6170c2148564498746a427190c3af52118f76236a907c0bf210342040c8520d80b6015c2c4520b8dfa44da904c675053104460938110a40f08cc10a52058c2e17e2901c05503554806325877aa3ff3fbc2cc51fd8852149a8fdc05109dd459e1e591669ca717342e38e52a3f3048c085518389e6460a8fbc1dd23eb1a4c2ff51f380a216228f8c6470ebd47be0a69084a3db12248de51eb8d2e47a61eb8776a3cf1ad433b51e5912620a28f1c4f30a293e4e39585570efe3e4c2e051e184aa0eba8efc30b0df147761da825b0809476e34c808f096d476642d8516a173119411690b909bd475e43c88f30efd475639086fd1ef9474e47691d18f521d7a8e7c6830e0a1d7a7cbc3cf1f2d473612a8fe0a397097c8e4c2610a0546ce27a91b2a38f12242cf51c5889e13128e1d1b90b8147062088434a37f1cd43558788a37b1a6404784b29efb3df42ca86470c9e1d7c802877aa3771c3c86551b38e0e3d947be859511da46ca8dcc88511061ea47b491b78ebe19043bd51b59ed216548d9c64f0ef546c687585eea35f185c21f860ea35b21e42cb51a18c1e184c32d86af207a468410751ab8c2e46a62aa8742a34f40143b051a58d5e183a8d1c85f11c946860da85f8a33f1a142ab870b09e64676210919b8a2a127c426885ca3331bfc27b855921ad465e355873508da465623d860ea3271aac39a86150c1e464611a863ea31f10648c6c4fd0a4d026e12e809b05a1462e11a820ea31340d42ca5187887e13128c2c423106a011a8c1c5590a6d460634787110edd45fe37f85eea2fb1d0c8bdc861119145e623d8f38a2ef22f4476517584b60b528b9c375067145c643c87e6a29b1a3c8a650d78842435a8b7c06f015545b63d488caa2d704cc2c451698dfe186c3a2516784aa0ed28b2c89310e9458e1e383b4a2c30b4416982590425) (q (ReplayFast.packedGroup 6 0x525e0a4814520494bce0638070812b40743604009a18e1f4404a800901f10b4e02a92f285970b4c33582caa92b0fac90c54938bba1a7c45353d38d1e4f4aa48d2650d2e1b943bb548f9fc21c54a46c6630eed522e47a8780a913074c0e044b1896212cc34893c2a90f0c448af54858bce178c21c531f8cf64c7aa41c67d2631520637e9394a8ff095c03c547d849a2362a3dc65b0f2105d60ba85a2a8f304941ad810aa8ef131c7fe9457090a1ab42655475886a515c20784c4a8e710347e75471817e4352a37d0c128a551b62f68aaca8d750ac228546780c2519aa34c6371f171a447c55467815e0202a32c27f0ced518e015845d20fd1f1e0c987c70fb94fa69f48080a86711b402e4847804e02fc421c115286511162228847008d0a763f1819285270a4c331829c88831f544218440a8c304cc1c5545f826650f2a2ec4090881516e0ef93c503c551662398584a7cf4f9c0c8524d86124932a2bc40d08d210d2a2ac0bb093a0202a29c0630101514639b941aa89f115c22050d9822a436407d44ff89fe1692966c0af2599513633084cea89702bc24e92cca89301840578094a88f04b4a22c4770b0d0d9e1b183670df13ffe12a8ffe86bb036c0c0810c86b30d741ac86f8a8871ce43c6544189fe1682a1fc6b10f1d50f6120838ca87711dc2e48586a873004c02e543783720c6aa1ac01100b950ce0189080a86322f444d8608a85f00d42049184a85b3ff4a15c6ad0c2150a6035806d0ced509e1548096a77308bc9dc44438812180c221542582fe45baa11c28905dd49ae093926aa84313f42a9541f897612fc33b541d88ee171c277484188aa1024220842310722102a0dc6b10f2150662638485098a4bac9fcc6b527f112b61fc83fb041d0f4e1e984ac89871304261867685830adc16086768a6314c407d54178046112c1085415806620863d988210701504e01181e2a823038c7f25203a4064b9aa07c211281b006c055540b817a43527dbc0d31f6d5026015845f20fd501e0328096a80b1c5438881e2a8072ef430c8bbea57702c495d51e98cde47a2a00c9c913560f7c4cf53ff969a0f7c57b53fd8072038c812813f021532260588c88a3d30a6c6148298995f1aec65749798d2e1b848f4497792ee411c4bc50ef8c3a2f2267fc4770b112b462f185e515a22b5430e8ad299f333e467f845d1a1d32ee65d90ef19814fee06193f980ce02aa972c0b700c601fa614c5e30bd24b0256fc5e30bca30d49728c2895bb2b7c56e412b82560e2a65dc227044232ea67cc46508c233e2436c1af10d94f96063935f857a0bca199c33327c9320e019802f1905332e9af86be998b331466b821d19953316115822119894fae05b806327d54fde454882b07414fd6029805107194fce02c805b071933566868c2f8d763352616c5e30bca309c617862318594cd633d9334a1bb046429780fb21ba15ba9f8c61917a92b7e30c8adea7df186c56d53ed954a2ab42108aa2a7d701fc9f4c7bf03254f9e98187dca7cb178c2f4824aa7c73eb440653e1806a00c464a4d1d8dd21bcc2a64ceb9a5a34743a08ceaa7bf027c2654d159a1a16ec68a53dd8cae166a9edc5e30bd208ec0f1513b8d0a108489d53d98b5213dc2cb53d7a18201fa68bc5a5176d34160238835084d0bf6099805d047a0bf264ccfe705990bf611c8296849708e40f141f19a0a345c2988c988367092c0f881c505fa06ca9eac3d727a71c443bb53d18296051c01253cf8d623d7a9e6c6a10e42403a910c7192441182e237860a8f6f1edc2b753cb8cb6198c16853c9837a0c6a9e3cfe727724f1634985f68c1708d430553c3881a10e29ddc0db27754f060938545277f11b42c253bd891e132a9ddc121021d3fa60908fe8a77306d40ef53b78e26446a9dac231047e184a957c4f7255d4ece0f18fe7047618429d8c31704be0eba9d7c6152316183a9d6c5ff047617da9d5c691085617fa9d4c69905354c9e37f9326a74f03148b75393807200dc0c645a782ae169c9c953a58912168a9c9c1572725169e37b85a6a7470fb47af53a188424d429cfc72d201d4e7611c81e6a737179439d926189fa49829ccc8c90e8d4e5e39584f71ef9489691290eca72b469c3bd5393a0fa0eda9c8cfef0b354e3e3589050a71b4384262538b8e4a15749c4c75f270f45b43a1538585f21ccc3dd53838c0a1d0c21f85550a914e06227925f26ee154c30a8fe5046a007c10750bb844e42ea9bfd35f0d794df621f84d109894dee43088daa6f3238c45186bc8b4f169424a85a6a6ef113c39d8548a1f71cac87d50d58f6a43529bac69305314dce3118742a6e30c8c2f84fd18bca3f42931c75b24c54dbe85088f5201d3e2e38b8f8aa6db055c2d0536ba64a17c29b4c1090a954d9e9928742a6cb1d0c8bd8604a6c7403c328839ca6c31d149afc89311654d7618883ae8347068c2bc85d6a6b707243f290eb0be14d663a08514a6af22a43f25355a51e403a9a9d0eb10ed4d462f7849f269f213c44b534d8476079a9a5c2f90f754d263ab8739268f0c2437c53458d4219fc9a1c4d50d794d06124839ca67f185c16b86bea67b185c89a533b88fe3ed299cc7931fe94cde0da820ea66b1a843908623262e403a8e4c6f7261247241da533389c6421a8b9c8f111de43ac44985f10e8a070c8b953318dda0ce298ed31d11e1) (ReplayFast.packedGroup 6 0x54caad8c617244153f618694fcab5f1aac39a8610ab5b156428b55838d62560a43dc75310ea21ec86590a10caa0e8aad5c701250156a62398434ab4f4eac20753a9810e05ba275c66b25d64ea40eb84eaa9fb094ca7e55a58cc219d414d5583890a560aad1c4112b31103e2f1869323ee103cacc55a1898a12c625b84690961567e35983f71ebd5676258808d011202aaacbc1e90c21126624c86c0899b1334acb85f8a49b47dc910924d2b371044acb52278e4a489aaccd1f72442565e23a843497f719fc33d8bfaab2b138c96e559380420562ac8c1610525563e2109574ab1b0fbc91f52598e4e4962ac5c0cb012156260b0829aa8f3038ca3c558785f20c9a8e6c3c5239954e60f995388717014c028838aab0b187435f558389c6132aac0c5a10b461bdc33a83b49f231c647c8557f8c46318aabec3b70cd619d43c8957b8dd61692abcc8a30d814d4e385842126a655de27a9576a24f43ac4269126a65719ec995557788fe166aabac67b0c464c9c99686beaae71eec4475353a6a617caab8c48520d90d3627a870b0bb610841a6440f881e19da8b8c5911db93a5e32d8669095d0d46207843a869b11fc6f08e970b360d441a69170aadf1a54999556d8e1619ec31184f5084211fc2f793530b355236a4683b4aad71a8c35f556983aa0ce27c8c6910bee3e442fc556783aa0092a43c3e9290d55962078434a3bb47741d855638bf217f4234840d0d2210d2ab0c7250ab21d1aaafc617038617e2aaec12d01e9556e01e844d004908461889007222a08cc108555980b616128cac585277e4652aabc6690b4954b67eb82cd05aa08dca965555a65a496aaa9c861115d4e3630e938caaa318e4a598584a4db1cf493654fba9f6167a672cce519c61eeaaa7c4f50b35553601c80370315552ea2b85f72a9311bca9f4415882a143aaa3c15720eb41d433a85a2aa8b3f6caa1cfe50aa5550621a953fa75a18f42fb553d82820ecaa9dc14107614d769ae866b1ebd54e6391869f0c3a181c8bd8744aa6f40bc2594cdf99be54d646595338ea213d445e5531a07a3dfe2fc8f7f0bfd54be16a952d818e0bd2a95c1412a4554a605481889f2307547c855278bfe4eb40ef5525828249d2a91c31107d60eda836c6b520d9548612d83ef076d462687d84f70b5e462447642418482547e237863ea6631b74998551da1d6228c2f882690d7d0496092810caa37083439e92e106d6185c1ba8744aa331abc166933f0c213f8612d8fe0aa2f027c263551581b60432a89c08f034205baa88c259040e0702a87c651201d5436390872d162540ce34187050be10c3e37b830f20661692a85c50b27a216842d1850d092a0092a84c20b0381142e28595078926167aa82c489011e540e34c84b4a3ff11fc8ff91ce825704ac19c5501804a00f4a6954ff8046104ca6954fd83a20702a7dc6f30ced53e620283ff28130504276c30b22cd13ae27684ea9f934c749e682db05ba23c47e48803006600bc1594fc9a79a23c4875932711de224c98e86230e4253dc3a1811f2812207c7e4429584aa0a52a7bc62325664f329fbc75327ed4c76350867b279a188c98e54f5848e445aa79c61b220d426e35792e1041a185c84d54f184aa4d7295ac4e3256953be386862329c953b628291c6a5831a649d492c105314d869b086bea9d71a1c386862329ca4c9492d54e9a51e4f323fec3c1048e0b647c491170ffa239a8d3d1a7201d539e98c909d24a54d0617d83bb268153961bb87270e8950c62ee9430a50b179494252358eb648d2a68c74f29a1474e33e91d2a99b19f4a66547388d251caa17c455285d4b462f192d09f2716b47c951218eb64482891c03d22453eae23f8faaa6df1cb49b753ab87a24eaa3e2c45d0f89478e38391e2a1b3036486c54818e425202a71c11503254be623d92f8903b1cc440e52c98c964b2286bc70b21ad3d8e3518f62a9ab0bfca6a54d38d56534a9cfc6a1273d52461eb9490a53f02d494f444388c2110a926c5e3249914c608c85308367176c0d951698e4645a23dcc5e10f714f5634893d4850b032c14244a987aa12a2a47c3c9291d50ee098943a86bb04841ae54e18e6e4912993c67b264d537e34793d4a3d319748f452878e7a4a1aa6ec0af259d487e33e921e947719f451d48d78e52235a461c7291185230611888c091331d4c44c53f981864fe299bc22f266d4f0e23493c2a9b70fe49e752fd8e6a4bf28fbc71923ed536634a8f66a9af1ad405482d4a6df0f7c9b78ffaa9ab09241ef839ca9a71cd49d754d18bba3dbc82351d3a3a64e7aa50c30f2941533e81790ab028a0ed2a66d1a7273d532e1eb8774a99342844738762a98f067c0ce805ca7571c640ee88ab2756095c12980eb004942a685483a0a98b190432492c6a9871cf430a54c188f61622142c237050a0bd2a5fc23703bd52f645e881906a552ee23180c10f4d52e638b85fca96f11dc2c254b58d2a1dda3e2c0bb093a109c3e28084a967016c02a82f4a96308842f681af0399108e33084ca800f00ac41d87b5000e108aa57c0c722dd52b63358675099d1efe3df8fe2a957464c31b480990121f8aa54c23b0c7d529e09685889f6f08fc7db407780ee01d433b54a581a213baa51c2a7280d52861868024a93f08fc31f549d8d1211fc24f51df8eb6477aa4dc30d061e412aa4cd1671fa6)))) (q (q (ReplayFast.packedGroup 6 0x2e82b78c74f0bba1a949ab55558d46188caaa86beaddf3eb444756ed978e536c4de56eb8d0219fc33d8a2316fe4f545de47718e2a0f543b856e996fe573455550b3aa2a19a485956e7a13257aab72c8ed104e4d02869d0d317895b8e054818aadc31a4c7f35003a00623bab6fc66b05315b6e3549480a1a75b6c86956dd8f323d42b6dd62313794ab6956875eadb314442bf87991742156478f56d58e0215a41bf8746ada3186c46b51aba4be46ac9bb50d3adaa434c1f589bca1a75b44b6c8baf09ea2f1c86991d4adb35b64b6a46098d4a1822b6cc311137a44540849007292a05040c393f527e606747e651f1a06a1ea48f8954eadaf0f84b4a56d5ada21c045a68baf178e13d439091b30b5e26f45d096d515561c8449e87011fd60f6c1fa8a650d52403c47687a9226e473cb678b7f177a4eac51156d58e421d341de82fb0ec61d9c47083e124a2299482e8bbe9fd71cfc084830906e607a47f5818d02b6062a7f5c093015229941f086a9049a3fac80756d385f609341d056d18e7246be3cf90188a6f1c942ac84f310ca224c29b91af1ff15b3e1df9152a9930ef4a6456cd8f3e44b2b65c2fb24224c62b64c67b11515b1e51d875ead8b05348b354a38166528ab61c1b90df150b6189942cad83050c7ba56bd9f9640c40a196bcad7f1c442fc56bd8cd23dcab5dc7370df13f2eb3b8fcb20615ae6413961707115ade3cf878cab030534ac0504f829a0c2c8b191dd0cea413ab5ac14d076a5ace33a85a4aa2b1cdc3c8412182425452b58c44f0e761ab49d756af8d4a5342b56d1570efd5aae1db86ed0f215aa647291369003177435381f310015a9e3ce8772ad4b057c0c5502da05a3fcab51d3cd2212574a7d1c3f51f4546662d79198ad4302a4165569f8f421fa40e5569d82ae5482b4dd0cb206a48b2964c74f25915a661e79068acdb1d4c413966cad2f16bc8d948b78b5e475c45b56958d52403ab49c3f52a355a467b493ccad1f05349d2568d8d4219f48d3568b8d424afa990d32111b55a261fa8fdcad0f1b9417b877707720e72b42d0270c114d8e4149362a5934b2436d90cb21424d8e4779362ad07411cad988eca5931954964568181260acab3fc61b22d245ec46b567d814601e2b3dd53311d95326a6488c4a92b0504a4a42ed84620bb2b3cc7570d6641c2b3bc7370f194b8e02a92e2aceb1a54b3856738e2a446ab38c3cf0ee959be0a6907caafb0fcc0ab957cacdb585c45e566b8e6e4142b2bc30b078e595a830c25120c1598607b9660a9330f441858255293222ac0e894ceacd311c421e566787f23d7ab32c1c30e224812b31c3cd29e159861ba8fdcacbf1ac49d1565daab64eba6cbcd77259a365ab2dc3cf290d5966ad284b4acaf0fc48af534b8e4e4d2ab2ac6ab0c1d594e39292a91ff1492e34b897924955946239843cac9f134426347d58faa03eab26c7372c7522264518888ac971c44b24c68f0bfd591e2b287012ba6188cb2190eb0da223443a1487b89ea21eaab3c6a30d81477e2f191de899b559c266523587e658a28efd1df0616141c91a84cd0292075488f56458e6e1522b21c701084244e4ae9487190e23fcab20c0c500e158fe1f990acac7b185c92f563b8d660fec3c850d789ea435a8b5d3f322d558e617c8ce4ab5b13ccad6522789e6489ab1bc6171ff158d60a6825b22c558ce426849ea6b342942109358a4a3177492856318ab258be7fc9611ac221452b16c6e906220faca9181532216053c81251218e7e4482202c141080958ae2b3856921a958a60a09218ac0b0bfc3839604ac4f138c2e8562587ea426a187c30d061d588e0a195e6ac431ab4307561f87a24562b0ed4a10df1586e08d93e8ac3313ccadc56178caa1b5c1ce560589e65812b0ac4d10ba154661049518a2c70c2c8b156138d6a132ab08c617083217daab8c4e32ae1583e12d960d87de0ecab05c3ef2a5158262e896078aaa145a0fcc7f303f158163998766ac071d0c2899326ac0300ec01e8614abff19d414b55858d3e5612afec61d1ff14a9e39392a6abf704d4aee47d98fb204eaafcc47f0945214642884dcabef0f2c8f755f58d3e18743918606abe70f1c8f755f18d2617eaaf7c14d1ee956ae17c95aaa7d3018c05b93e8abdb00ac28c55eb8c3a1c8c3a2535d87da4d72af4c3db25f956e62ee95b8aa230c4ca8855e7891e168a87cc021004643e2af2c48f20d91ade210870b0bb611fc33f90eb109a22a485286b7093d578e1fa926ca69f1a1c2f747d5801e1f52252d34f094954d62ed9534abc3145442f87e6abbf141437c55dd8212061aaedc0230856549aa16c31500493fe63808ff88c274ee439e942d0c25576635a848f2a160964a7d55d78e7a184aab0c7012ac156ce38095b2abab1ad42478676aba7108499355d1841a0daaae7c73d041a0dba120d2e104823d82ae6c6950951572e35a84c49ff31c947fc55c980b2015c31f55c78832134425755c5a64e4cb699686bcab8713d43808421264e225c42f8518ab830fd4a9455bf82864e92854d0a92aed56f632990caab7733949cc487b90f655daa8fc6112a3e1852adcc72f2195438644f90e0999719ec3118ccb29dd56de8fb95a72756094ca2b93aeab6b200c45182ad0d7e485e0f49216a7834f04263509983d20dd41b544eb82864262077c08f01de13aaad9c5dd0e46) (q (ReplayFast.packedGroup 6 0x4d044148811064a0724b7a47a58c6655ec7dc8bbd0bb65c045a682ff0ea61c9c380902116fe1e945d784f50f76223c8ae91bf177d1e96319957b1f722ef48108b7f2e021c9c7f596bd17421564bad8bc08c6b224c38085db2c0518ceabd8b4d19be0f6cbbc96ff175e13d4abd970117825bac66f87850f0e1d5c5a682ff0ea624ec49c893d0e4e0f6c7f587010a2226f41fd8a65049a1a8cb748bbd0e221a3ca5a8b7f08fe21ec9ab8137027217742ef85e1177e1e948d087e10c2e18d43198195192656dc555838706ee531c6544c9397822994351872707b6288c17782d91ec64d84652834902f2324ab74d57b17821a8c5a6824d2dfe2ebc27a96eb05fe1d4c39387010bb654cc9ab88cb08fe53bcb7456ffaaf62f0466f8b4d05fe1d4c1ed96ff2ef30ee41eb83d514462aacbb9d77326815bfe9e98bbd0bb6188cb2996feaaf755ec4de57758b3e1bac3c4557b8f3e2f14b808b4d05fe1d4c49e872719be0f6c38083fb14ca0934abd8baf09ea4a9c1de83bf1556288cbba8bbd27562dfc344847f17821a8cbbbcd2326ad5dd65e284f5169a0bfc3a987270e025d22abdc1432af55dcead58828ae032d345e397732e020ee4b9e83d515555c06bb98bc70f3a3ee45de85db05fe1c9c66f83db0e025c045d7953311da4f345e05773978e5db666f87012eda2f12aeac7592ba95dc6a6291a6aedf13d49904ffb91b619447d68ffaaedb0f6cb918bc0a46718740f98f62861f1d641879232aed70934bae57698d6a492ab01d603219548ce2f29232aecf1cec8d0573fae7e1dbabb2d005239d5d8e17f83a293c318744f05761911e4572007c5df0bc2003c658575f8fba0652abdc48f2af64062baed07307395c6eba18cb8a6435c6c321864b26421d7abadc701084233d2bacc8ef1a36432ababc67d0e9a1c043af974911c6238487588932c05571631195c4a99b1a84a6655978d561cd4acb57558c465472ba9c81106495d4617f8eeeae9f556c30a574d876619acb3555ad8e0256b2ad5c3772b555d2e33e875e8933072499542738cfe0b6424c8272ae93176c90891ce882f112420b574787c65a52b17c5590e0258ba8d0c5f728ae4682ba2d5732ba5128e03d84a2ae8704dc09c800eadcb5b949e6430fae5a0c34187844d02a148ce2829232ae831224a5a973f8dc6167ab9ec37707be0bfc39095ab26c55ceeb7d93ccae73186c3439706ae6f09249b7573583e620a440d8352ae6723bc3c157318c3a1c9c44e88932bea0d0c3a2544f907e513a04ec053013a45820cbc50528223dd2007c00f032d48b647088db2196417c91641978fc606560ca803f032d5ca62ee9728ae5f0cf43a2551984b25462b96c73b0a0a154c2a4860f2e5703fca6057298c3a594ab93c61d2e4b22648619106a3a3474446557238d42474ab90c14328215c7e128932ea7bb4f741d156d99f4e5a6c477864b2195580e38086232c053bbe12483bf2d9e42741ce4cf58c464d9c9934cdf99ea3bbc66f953d879e560266fccdf2db23bba7cfc3cf1f3d48f612d83cf2a79337e5d7879d1dde33d491e8cdf079e5c7a66fcba10ab214442bf8feb15ee1c9c38082f706162aac1c3837719be5582b8fc3b1028226f291ecbc11dde33d47f58af7127a1c0439b923d15560ddc4de92fd2c9a2efca9c8a649ddf33d47f58af7169a0bfcb8f8bc707be2f049e696fb1dde2ef28aec70122b9504639d844f26ee50442a94eef8d1e33d47f58af709522aac1c383771ddd5c7e5a68feb15ee4bf45df85dd05fe1d4c5e0861d2ca651445d0571d846a0852b5bc1f32be933d667a96b70f325b667f589bd15ee050490c8aab070e0ddc7834cf5978a5adc5e387991fd62bdc3938701169a0bfc1ef8cf52db23e3c5d784f52e350e5e1cb88a8ae371d3445e90cb11da238495656b7978a3fac57b870128a22e84279971b169a5adc97e89bd0dda2efc2ee874d24ca48d45118aab1f124d2c46d571ba8a22e845e2874d1fd62bdc39382ff25fa2efc2ee90d2ae33187430257178e4241da7d2cfa521f548f638a83c924795c5635090faad371d443bd88ef2d3623b2b89c3db27995c4617d96538e0213ccb29570f9f0a4f32b86c5e50c6e34b2b85d0f3222d588639e9620ac6313ccb18562f8f76215c464962eae130f849e657078392496c44ac89506554f8e17d824903920e849f1832aa6b71c9486952c787c21aa412692c6a1a71c0427985590f7642f27f5d0d31fd64d6ab81c6230cf61c843809702ae0b0b6498e570391e223bcb7d90eb11265bb62f883210e894d6e5a6969913792116422881e9fd73facb768bc121a61de438096eb0f3a46045de970107aa0f5c5558a2305f64d6c27996feae031de43ce96a70eea1b8c330859eadff3e3c5d04a318d0219fc51856fda19621d42ca50d18a2e43442ca56fb8c46176c390874f0e0223c447790eb1126580c86556f981521ad4b7bd06d0cea0b42b79c10700493faeb7687210ef21d3c8698701175e13d47f583db0f3a2f049e688f121d65bdc55582fb25920ee4b7956f7ab9a0f545bf8fb92ba62ef27f5cbaf09ea5bb439087790e9e434c3808bc10d425bac3ce8feb15560becb7983d714464d6cb7ad18117794d6e390874f0bb6188c9ad56f3add61c047dc8bbd0bb6188c45e87e5119643ac3a285f106463c627f5d5cd16fe11fc8c489bd1fd6) (ReplayFast.packedGroup 6 0x10445d88b8f1f235cec5da441190d2104443488ed0f523e448e78b809f231bf465cc8ed0f5244da434c6fd11da1ea4477889307be1c9c17f92210c2e1d141ba88691972543cbb7892b27562de2434c1f710d132e649b913727562df2434d1590dee541c8e395988b3f140c0e68acd077a1bf447687a907be1c9c17f8aa52ede44dc5548aa30912167a281c0f3039a140c56683bd11da1ea48e78aac8a072b341de86fd11de224c1ef872705fe1a4c079890d10d2543c5518f8b0866023c8f681d3096a122c2814869959a0ef407983299f622aa20e6c32910d20734ab488ef112623b40fb83df0e4e0bfc4a88bab2e5a2e6c2d78ff90e0254ccb568617138e176c5c481a1179e4dd40758f90981f103421b486f904e40d492b486981e60ca23e8c71727890ca619d8387039a55a4477872705fe1d4c5d58ab509ee16bc1bb870319ce432a0e6c1cd0652303cab482ff0e4e0f7c477881b266a23b44138779129a2e6c3809533138e19542ef85e103420e8c09c81370f421f740ca879719710ca60e695692f0a2e6a0e6c5292ad21444bca81cd01e62ad20e6c8ed104e23bc449881b10220f7c39382ff06ee1c0c9a094e506aa0d4c3a38467044204642b7886f10d21f4419481cd28fa04dc07d579581e61de42d987992ad216ac19d8387156a0ddc784556997725e544778fb1112607dc39382ff0ea625445d58b9b0e025584279837506ee432c4e38ab50bb6542c9778bcf061a1b8cab44c0f8c66303ab96c7790f322eacb968b9aaf2b3e3c5dc57938152060abc8c4d50cfe1b02bc7c6a10d794c8640883288b3f0f7c17f932109e2167a956c8cb11921ea47b492aca9ef20240c851ed8e2e44d421986172352149a208c48923da541423884390822167a99fc5ab246d4cd6019803106ad4cbe910933f265d4c761ef93cd11de224c47890eb0e4e0bfc3a985db0dfe4c74a7b9335264e4dcc86580c106f60de422f84f70f6d5e3617f87532e8e51f4478978d11dd495e92b859caf1b432c2c99782aa1f1a2491b91372642163c46d8f691f5a543abc5d78308fa167abc4c3bf159922fe44988beaeab1bfc1ef93cd11da209c47886a10d025d52bc3c66909695e1639387012db15e0e3a986a9049a22a2bc0c7150ee55dfe37f82ff06ee07249a083bb2ea620a245fc5db0dfe22fcbbc47d58e0653920f7c72706a60d543a381ef02321f52bbec75304921a0445456d985fe1d4c2d584f52db15dee26984d70f6d23661ef82ff0ea60e8c46c859f1052192c45f5755aeaa5352bbcd32726e61064bb8c5550a4d4dce37f9372aed31d54bb4576d89aa16f2bacc6ff2ea95cb664985650e021c9c17f87530a5216b4279857f2eb23e9a8abd1570f054dbe95b958b0922132a3f7c6b50fdd07360d781cca28715742de4acb889e5cb20fbcacb26de450c0fb838f04ca03cc1ec536f87722b340fb936e95970ee45668acb03ee2ad2ba2c43f11854e6e85088f5105a21e427b85af0f06193c2ce536f87a228b29b1c5710ba5450e0fb914307722e6c566c7270dfa3fea565c7032ed90c3e2d590e683ef0c3c0fb87032ee10c3e0fb87030df60ee439382ff258e1d548a1824929aa4dbc850869d0d421a9447a8fa7159616cc5e985ad0b560c3c7d88acd183e2a144b6939b13b50c3e5628959180a27441878c0895970ee4a6a90a111ea3e9c124936f0d4a1a840fb870322860f545654adb97a62f045da85af0fea2e9a565cac515b62b3c7d88acd0b5e2b2c3fac4fd2ef11fbe05482ce83ef0ee41ef82ff0e4e4d8c40897452ee207dc1dc872707be0bfc96482490fea4dbc35086a50fde13c45e98bb509ee2e9cbbcc57126ed5dc61ea83d714051fd61dc824929aa4dbc85086a511ea3e9c3fa9771155616ac55457719f4e07dc1dc82ff0e4e4b1c3aa97710b5a16ac5318bb3137624dc9cd8b9eaee307dc1dc872707be0bfc96492c70eaa2ebc5328bbf127a13dc5d089bd27374e6c22780a9293605523fac3b90fdf1c9c1ef82ff2e7a4b220fbc3b907be0bfc393936310225d14bb841cd8fea1fbc0fb916903995dc61ea914315495db61dc872707be0bfc9b188112e8b0ddc1935701a3022f2a8a1d70107721c048a1872705fe0f7c96484f517725cf62788f8cae030f5438083b907be1c9c17f92c92e7a13d42798aa92dff3e3c55354c5889e154a92acaa9155a13d492a51438e4e3fea2d0c5a10b461b8c8a14ffb85fe0f7ca6287611ff65dc2b7ac251059d5bae39d86af0c215ba62e994b70ba91ebe3d78274aa1f543c1d156bd8d7e1af4a5d8742a5b7177496d9106ac6319842d155e18bb61084af0547d8d5251f2b0ac43f2c9e1b02b01c13f01460622abdc13d020a061a251d60902de134425143018bc20c043dd5375811204fc0b7527f8e861af42aa96149fd7022424584b288571a44817842b0049337e12a9374885710ac2574c939fd618cc57b493b8e0258c21cac7a923e20e543b1463399be18cc49d957b0c660f3cb018baf09ea2f1c3a7957b192618cc3938cdf0e023ee45de89bd0bb60fbc532974711de4964555814124fd580eabd953d0c65499e1bb9266aaf75db45e38cdf127618ca652c3cf0f3d324e3198cdf0f3a24ee1f989bc92731c042ed97448f4b4aa4a7744cd8e321332319c7a5077218ccabd8b4d05fe337c1ed870107ae0f545118aab06ee))) (q (ReplayFast.packedGroup 6 0xc04470921b2196224c40d885b11c6228c39b81a12c9a21ec28b964d0b66192c2ef86430e0257b439382ff0a5215a40f792fd07b64cd400741ef8e4e0bfc534894507ba1e840f783790e825af243dc7570a220bfc19d8949179629ac5e983dd29921aac7778ab12b6e28a23c6c75f0ec644dc915867d077a25245e58ab114524eac5c247718e6e1c9c17f838f06761e4c89e91810f121e3432d83db07fa1dd43b88fbb07721554b3688cb181107ae0f586330e4e1c0427a82ff0ea6304c5ee89c70f3e59348df8a6f10f62f5a609c5650e4e1c0427a82ff0ea60cec62d964d1386304c4da8cdb08fe19fc26a87110d1e43dc2ee864b1f4e466a609c5650e4e0bfc3a9833b0d2a57341c3899718260ddc3888ce321ed316e2b287270e0213d417f87530676316c66d87110d1e43dc2ee86430ca6466c30b9257a17e232c42c8516a4ab297416c8a1aa3371444bb385f717062f4c20c84d5233543de2b284f50e0254cc5664cdb99b6176c2ee86430c962f2c5c08bc909aa497c7d3c6171f234dfc85f4cdb8aca13d43809533119642fc30b8cdb1796187492f8bc899b71c04af086231709316e17f833b2b9a0e1c60993d329be0ee41778c5b19c6334c1bb8cb59562291416c8a0298b713d4380872705fe1d4ca9990cb119620a43a38c0518b30ddc5224c1386760e1c27a87010e4e302446588c92a6633942ed837715593026393874706ee2ac49b98aac90f7187496d41eb8b661c9c38084f505fe1d4c604894d129e2f744e381a12c9a29bc1ee824d0d4607ac5c4847f0cfe21ec9ab8139026e003a0f5cbdd14de1a8c1ee87270e0213d44e381a1129e25344a885b305fe1d4c19d8c13179e316404793ab156a0e1c1bb8ce319ca38dca5e8d67119207ac05b962b0e8d316653783dd17ba28b4919923117ad304e38085db0c4619eca9988b1119649fa604c7270e0213d439b82ff0ea60e3c19d8793227a1e3469183fd0f763eec42b960692ff1c9c1bb83bd252e1d1a208c1cd177610444bf4c0585fe43da4bfc97f039a2f941dc84f50e021c9c17f8753180a1d8a4bfc97f17fb1e5c78c4adb8f425d7c65a497f89ea1c040e6872705fe1d4c4bf8bfd180a1d7c89b867d180125fe56d84f50e02073439382ff0ea62ff41de83bf12fe19f43af8c0591c2432c3cb8d2292ff25fc57093ab14812ff60e68be495b71d4c17f8727039a1c0427a8be52e922f42566c7bb1196215c51ed611217d1e961bb95ba882310440e68bbb0c661e944e8c79d23011e9627a85650e02073439382ff0ea60cec4e887a506ee1d1c464838719c9274638084a92b9a19e44e890bf11a2232c45195330bb6192c62d934317f9274627a85650c2e274462d861d24be31624e8c7010c46578460047a595c22b6436dc5db25524dca208c4110f4a0f741ed81cd1776073417f86db07ae0f5455b8a2f139229c412495ab034220a41d08849826a54a236dc4f50e02073439382ff27a61b6c46595330bb62f423d2c7010e4e0bfc20887a5109213d4b3688cb0db51e960e683d707aa2adcbb98a2e8db71c040e6872705fe1d4c9e986db06ee140a208c3b908221e94424c1cd17751e961dc93d30e02073439382ff0ea613d436d83770776140ca9a8a3c8db72adc9e995cd17a22f7c49c8b8a8a071d14251cbd10c462f7a208d3d30e02073439382ff0ea60f4c5e88bbb156e2f7c2ed84f50f4907de126839c839b2b3420887010a0607341ef8727201e192c32786410ca25d1c9e681f705fe1d4c5da8a6b09ea1b6c3dd89c30342428442488572ae20e8c5c281350945256639d94c48823140c1ef8727039a403c34e9747208e3e9c9e68acd0822302460989d112b229dc2d780a9180a1cec227925f0c2a131c2678479046a0824274849100ba15e4961441188222b3628183df039a3e9c9e68acb978216ac5da493f972216ac5c748d98e265a9a45fc6611ecd140e0e683df0e4e403c32888bf0e02140a45fc1cd07be4f347d88b9690d32b2c0cb4503abce123c09a88d8882316cc1ef81cd208e3e9c9e68fb115b5073628187010dfe1b2437d8411039a23c40fb94b527a62e4c5128b8117961a847d8977d08fe2ec2281c8bf0a0610440e688ed104e07dc1ef872705fe21a49e984a90cc22b3412483a3026a168c49f85db2e7654cc5da493f8b660bfc1ef88ef10364cd4476893f176254cc09c8137137e06840074acd94525cec51248bf839a140c20881f727a603cc50e8b932eaa2e5a434c503039a1c540fb87792d4d140e20881cd11da209c47890eb11de07dc1ef872705fe22fc28193d310d25cec56648bf8e261d4c7b3868f10d222fc566ca2926822ac2434ca2526822ab2281ca1d26822a92208c1cd07a6073434b81f708221bec3bb441190d2162c19d8387082223bc449881b11da0f7c3bc872705fe1d4c1c78acd0a064954b41953306ee53942ed8cdb06a6558430b8ba317920ffc0f496ea8a07224c2814acd839a07dc9e94869882207340fb83df05fe21a45c793d31f222ec2434c1cd0d2e07dc3bb859f8dc63e32281caa5172653bc5cb4411839a1a5c0fb8f66839b23b43d483df0e4e0bfc1c781cd0dfa2b34bc4841121b603cc50e976f226e288450d95bf1309104628181cd0dfa0bfc39383df11de206c99a859f10d21044bb7892717261a0c99f931d172d104643483df05fe) (q (ReplayFast.packedGroup 6 0x1a0412483bb05fe1d4c39387470e8a15842b186170c5e40340b481c3064e4c8440687f9269609c4a058ca8a6ff073486987270dfe4dfc9958a2f03922ada953c3d527a5205e95381cd266a2f92281c1cd071e0cec40b875d0f2e4a9ca83838721a654d4775850307b20734a9a90d30dfa0bfc3938ab717a22f7ca4187170d2623844088893064a557c3a24503839a54d486986fd0e4e17ac88088e11126140aa9ac3bd156d205e40b8703039a542655b950781e64a9aa72c5e32e193f1e3ac8fc6a9971a44aed53978b564e5a921c70b248518263948608a98b1c1c89b524b8eaa492aa5ec66f2c59429638590a497f719f45fd525b862654228cdc68724b5336e3c9919a91bf0f3c0a683b50dca336c46f4fc59f8a017401b84c6a61700cc98551738dfe45caa38c70323b150560149414a65306849b1529780a613ba40bc1cd17ca073419d8817254e416c1ea90d311ab0e1c7834817a54e4cd427e8713039a0bfc3ce80f30ae2434c293841926522f7ca388ab717a20eec3478327102e2354a7295eb0c2e4a5cb7593b92d7d51c60e68a2ea6530734869872726fe188c9949326a6ff07345ef534380a618fa87ac68724b6072487a533587ae4cbe34b8f66a63b03b418d52a7801e07345ce5297839a2f62915c6870c36496c99291688e93204444983252cca1d22861cc0521865ada8f9c2ff2e6a30128cdd19b0ede5cfc36e86690f11466e32d86612ee944f632d9030a1a70ddc55b45a182861682604c697299525fe39a96549273122434a973e8f4b190c98c478d8f26271a319cbe52b9a2e2a089d3372ac5003e08984f309ea003cb9e8b9e83d706ec10b41db8f262f72089c1db001e14440f5857f1a261c0408987270ea60bfcba490cb0c6507ae38081130e4e1d4c17f974903d618ce470878c83d71c0408981db12fe1c9c3a982ff2e92466c007885b10ca224c865921b2bda14543a3874308c20dec1bc861703d647cc69185b31a26171c2e58d0b28e232c20f5cba3154e2e949108633143d076e380811305fe1c9c007919b0ab2076c321875f11c6228c32585dd0ea65d243ab851106762e9c5d18931174a1aac39a8633143e07ac1c3913d154d07ae1e881ea8c670bfcaf48eee83b71d4cba490cb11c244dc3b1922b077a2e8c4988aa716f64eac50f41139272003c2888633022615fc39382ff0ea6344c86941139272466c380872705fe0cec6048113070e1e9455a41138e02466c49c8c090ea60bfc3938bdd0db62f3c319972917ae253c4a6800f0a224a5c5c481db0b66344c69185c70b96465c6858cb10b0a135c2698113026643541bc8ce283b71c648cd87350d561c0439382ff0ea61eecb2988570c2e145430884190bfa07540ed92fd095a271a94bc701233624e4604875305fe1c9c5ee86db179e1c64319972917ae254400785110d224eacb178d132aa2334c97e912507f6271a604c72705fe1d4c3c992111a4622f44658c09159b0f54bc046339272466c00787010a221c9c17f8753174e2eac36d8ba30e221a3c90886330afe344c56652118f26460249cc565192615648cd800f0e021c9c17f8753174e2eac3c991811a462e8c45e893911962deca7795cd154d2b362b28701117a2b328f9c035006214ea8d0c85b112624ea8cdc1cd0ea60bfc393870117be003c5d6855909e61b6c5e8919b17ca1e5c3c68d232421466e0e6800f175a13cc39382ff0ea60cec388868f2c5e12a41c38ab7227b0ddc67144118822473a87bd325217d21a635688688823186c2084fa780aa47ca7c8c6510d793bfe054815499b719843bb4c5b8d3e18747c8400f9f1e003a609c8850b7928f651e88748ee31a7c35e4411a2da42fa117d1cf26f653ca0f7c08f0525003e208800f176a07bc3b896cd0c6613c4208800f0e4e0cec62d8bb10e2208bc2f18bb30d3e187485f88d1113e5adc3028a63087e59343ab87370df2154c7ed812701ca042a117c7110822003c39b85110e4e0cec3558fc3045e185c85f889325fa0f6c60988290d1e0934b43422f8d1e1c44b5f86112ece08bc0da95cd27aa077a62dc6330aca1444393833b0c465d6c5be95cd15520e1c1bb8eff1e0a21ee09694c08ee307bc2788411001e2ed4380872705fe1dc45dc97570f1a238c470889f112621ec5d9869f0c3a18143a1843f0aaa591243dc411001e1c9c17f975717621c0497e83db1dde288443d897f0e8656c4554487b89e215549bb4771976a1e4c8df9181176618dc30e8f5a83df10440078bb50e4e0bfc0f786330ee21774321864b17665b34208800f0ea60bfc39387010aca1b6c5d887370a2228f443d8c1394c659344dd4a3d8d1e1c442b2870110b6224c51e487b8d1e1c4419d8829116630141dc94b523422df430b93428ee31d4c3808bb50aca1b6c5d890cb0f76238442b88c90f1a145485f8bb90ca7106430b914c83df10440078bb5126e1cdc3ab87010a221c9c17f875306761dc45dc97490cfa2ec43c688e311c2228c865921b0c962ecc35592fd07b63bbc9538a2107720ef455481eba65e0944adb400f8e021c9c27a875305fe07acba4875d0f1a238446d90cb20be194caa78139026e5b343a982ff0e021c9cba4878d11c2486c3ab8511071e0cec00788fb137e270435592fd07b60ff477792a7130a0ef412895a7132d003e38087270ea60bfcba4878d11b6) (ReplayFast.packedGroup 6 0x245eb9f8b4e8fcf0fc45e84337aea6324cb9e87190df65d7c19b83db0fce096cb1a916307de04d45d891f113ce23b482347e787b65cf438c8bc9208e23b43d494c50fce2d6cab889ae8fcf1ea41ed87212e7a1bec3f383952edd1f9eb9e96cf298a1c643708b81128628946138bb0866f5d7cba98c930fce0cdc4bb973d0e321b8c91f8b7316d2411c47687a9298a471c5ad433792ee5cf438c86e3165a23b43d494c52d9e245c9778bf3146e09441e883371155245e38c8977165a1c645d8973d11da1ea4b6794c5001e1c643708c3f1612245c6138a12987f1b74372910b2e7a23b43d496cf0e321b8461f8c27144930feb9e88ed0f52531438c89cc984f0f447e34b2d8dc6411c7c68c3e92ef1c84b9e87790e321bec8d9976f0b5e5e04007839511da411c4bb89e7184e20145965781ae7a1c6437d978113ce26bc82491cd0d162622bc0d73d0e321bec3729781208e4124476868923e204d4a90957116b55e0691f8b508fcf1c645e4975f2ea6324c38c86e30fce5dd67c68bb08fcf5cf438c86fb0dca1f9c12d915f076e0ee409a876311b6417cabb938d937e55c45c047e78e322d3c390973d09ea1a942ee874d0e321bec3f388e311c2236c44f925120be0e64abb954f08fa2e0435a957109c64e344f447e789ea1d343af87630c8e0e441c987e710f2553abafc71914cd5d4ebaf9752aee71c645e857678e4645f446b575f8df65cf42b296612eaf1c645e55755ad3a2ec2ba9c71917915d1e0078b50ae7f003c57c56618e4619f430e9388a6f719f4afa937b0ebd18260f486088a731bec36e8865112614e4b308746ae7b1c6438a8bceae6b0efca40572d96b6003c58452b38e424accb8b57298dba506ab86cbb70c462ec2b7bcb971726188c5cc56eb95de5afe8e38af4ad5b187430c8c5cad535c0cb8b5683ae2e3ea626a8fa8a3871c1c2b28721238559f635884c49f8f03bc7e3566f88da1142b32d441202e058c45f56558d2a5364b1cc16d096958bebb885bc819f033c17a562d8d424622b15c48f1dfd58462de843f2c9d58362d48f4eac0f16b4af0c72b20ed510e1fc9442abb716bc89755d58e2e17e2addc471262156de12c95d4ab6316ac8d955698b5640b294ac5ab11771e047b288ec900b042439f86b501520fd47d1818b2ad2201410382012b564a549b4854d00ea111c37b82d111760db2ad5c13100ba56662368477098d20161fa88050aa2535c224825d285955a605486b501a2033cb7b55518c2e4292a84c177098d541e2b884fd119d53e63c9911aa9c7113caa551d18e0219f48e88ff890db3fe494790fa8fe7086c436400d8fa61fcc00650c98162538c8649406a9070f2c93251b1a2d2186c8d8532f879a4cbaa08c0cb05e94dfe1e794d8a2b3096cb3e50d382825482847c23105a9413e8528421094918ce27a8514893320345f2850316b21c9c1e793d317a21bfc24c8b9d211e4cd45178bdf2656072482744998a062d644ab880d17ca237c5dd84f5079e12640a093d317a21bfc19d937f0c662e2c8699159296a2324371956122d22eb4a088bd8a6ff140c5ac8957101a2f9446f8bbb079e4f4c5e895c317bd12662818b59101a2f941e7872727a62f4437f937f22c60ed48698ab70dca1ddc34b8bdf093228ba9bfc80d17ca140c5ac83cf27a62f4437f87270cc609542548a2f21a62adc0e4932b17bd237eb3788dea4cb096c0a0960ca2b31c9c19d838721a658e455b51078d3209541e588ab011e10cc0e994cf0969423e07990d2a09f03cc55b4ce5829a579a40bcf8907820724ba988e0880b49942029166901b1bf42818b590e4e0cec4068b8b226e238c47088db21d6227c42d889320be2f7c67283c70616205c1ba80f3173a574c5e89159145e56b45d69483209e29c45dd825b2aee04d48b148178eba1e5c5ef86fd0e8a57ac30b8bd924be2eb440b89c899cb1bf4393833b070e434c55b87450e8e57ac17c861717b2423c2ac8b9d1f622eec27b8ce4a11f497c5d6480d8eba1e5c37e908f11c2224c42d880d0c2e2f7c251937f0c3a1a445ce8bd924be2eb449d95610e32434a847c75f0cfa2f7a406c9570a062d6419d88e311c243ac44f88930faa2adc1e394f9145e2034331869122c62f4481981611e3209bc6be480d8a062d643ea8ab7078e12143ad8957101a096c35a908f292e19da406c7d5156e140c5ac875b067629c48838bd91fa2097cb588bad1ff22032a7cc6992932473435a94f8a3cf096c8f354838dfa1a8cb5b82d917b258f495f537f8c2e44d4251534f90f25aa275ec8930dfa1d34393861b22d21d0c9a786070a260cfc9284eada066438c8e74335866a3e2a322c3d520b5140e0e685031d5a29c4a8383dd001e07345ce86fd05fe1c9ca9a8ab7180a539c41486830c8a1a244498bd109e247b45c54ead839a003c5ce8be5266a28bc2818a7107ba0cec1c783ff17be0bbc16c937f1d7a0f541c390d31d594dfe0e6800f173a2f9499a8a2f07765422990c47f1151140e0e682ff0a061bf4a8390d32a6a2adc5ef94832502238240bc6fd0e8e15542ae8fbb178d20360798b9c8a07140c0e6833b2a0e0e1c869881726fe28bc55b8be517a22f7c8c0880d0f3932a680693b90c2120363478755039a255c5d6880d09ee57645dd480d8b661c0c0e6895512a60bfc393880d19ca2322406d3d30e06))))) (q (q (q (ReplayFast.packedGroup 6 0x14e61cb8721066e1a0c37d853923df0f6c91b50e1829a5acc8b1453998a20e5c39091b311d21b8c29c88ef0ef61aa47c689cd9696273453145398dca31441cb872123660cdc37d88930a72546c87097650ef546be3d491cea35726ac8f789baa1c31aa47f7ca611f1e298a474c3970e420cdc37d86e5039a3fbc61a8683220223a4a4088e111b61a944498f690efe0f6c4c6899f2a36270284cc893113a0e5c19b86e50dba5b4484c91689ff7155426885d89fdf1c547f789c68a730e5c2ac84f30a713fc67c68b7c9fdf31441cb83371fde0e444e196fb2e2d3fbe1cb8721066e1a0c37d92369f8f471c5da4c679f1a2e3a62fc68311d2297a53bc6a10d5229da628c71b136d0cc638d86e522be2bc41988b94989b1c84b8b928f26e530fe38d8b9698731c6c38a8b9a986b1c544e34c27a00a1e02612c557251130661f08780982b3e345db4c0d92b2113c8e29287020e412a603c13508fa553a5f9c7810efe19449514b398cea130416a4b2985ae0b4258bc72d0f052ba62798ae896271b8c36e855295d3155c28a44a58842129492149ed8dc61b74aa1854893c718644f649d38c6e3d72440c1e9285509061208bd4872f167c5db88810e321c6c37186dd072e274c4f18c1918a227c4ad88c350e5a1ca459c8b1317a5278e440839713a60cdc341874f0e361bec37286e315d216ac2d789e3181a309427a8b5b239e313447187292092227cba483db205207a41a5855116512ba64e98337162e473c57488e2962f22041cb89d3066e1c6438d86fb0dc61b746069397180e473c46d8f6920ee4234a868c1516271ab492f844f20ba4a1c102847b26ed2ba64518ae909a2274c4408337239e236c82f8f6b08fa46cc39489f1175247145ea4ae99102274c35091b30e520cdc34189f10d7a185c5d4925f17a92a7633d842108fe3fcc26a8ff093eb1cb4b6c49f18e565a5a4c4d05d187d0e5e38d8b9917e62bfc4e986fb0e361c5419b888117e60e5c372898907c6271458b8b5514da2e1c6139520931322044e986fb2e462f6a1cbc74f0bb60e5c4c48c1b18ce2cfc27a86a10e5a0f7c17f90cb0f7623bc44787830b5e30e4918925f2aa2300a4c4c9f113122f6a4f8ca9d13e10e5e2ed89f50d060e5c4c48a9d95d226a21cbc74f18322ce462f84f50e5a0f7c17f86a521961f943b3882910ea23bc9ee87830b220e5a4c4c6830bb62624589950d07be0bfcbc6950f14f255c45f549898d421a0c2ed84f5239e238c46d905f1ed23eb45b2898915d22c34ab88a4e93eb1d3c2ed8c1b18ce2cfc63184f50e5a0bfc30c87bb25b627d44478a9d214a3f1a5f9c71517e62f827e3d57118052fce5f98881066e1c6c37d86e517b62e648e788e311b6227c7b490fb175226245c3923117aa1ca4823902907b607a42a889c4987f1ab438c86e30dba4ddc2278577250e08125f9c8810d422f6a5b2c3e12f06403c3c086d30b224f7258bd57114d92ba61ef972294271a843c04881910227124e9c71517c12626470885b0a3313d42108518910322045f149438c321dc248bc71907ea0902440c6dd10d258ec19b87150e362e645ed8be10e9a29b4a0d94db271e0f6c57f8b55049a0bfc7778a2b10462edc8e788e30d6e4ad45c348698e2a1b748d748238dc64bba19bc719066e2f32318c72d1ff50cde38d83370e322e4a2d3c8e11126238c44f87230df61b9436e860721321d1219bd73d0e321c6c372833717e61c8448b8c932b625d5c33e931511c2236c4498f69217e581c30b89890b4e4b845d8969d10d22c5a2d3d75f2e7a2fcc35487210b4e403c47687a9262a19f4bab45a797e61aa448b8c930aca5cf439083370c020c7437d83db07c20f8c2d391c30ef646e447788ed0b7a224c3d490bf0e8e4c541168465023619f431883811102208a2d3cbf30e425cf448b8c932b621c644a188cb0f524c5433e89e91762169c5a74943922e324c5f985ad0e425cf4ad88565066e1c6437d86e50e8e26241ba89d31762169e4a185a693a72ba48038b6493132fb44e949179312236c7b4891717e61c8438c8a670d52284a5f6c6fb0dc646aa102c6150c1e4ebc102863e93131b8c7c6973d0e321becb638c3f2e7a2fcca628721066e1c6437182651f8e46cc2d78989256a5cb45f6810912b13f1e38c8bb0987f5cf4a628719187e09942768141131103be34c80ee987f1bec38c96c72e7927361f4948706630cc44e649178e325cf448b8c3f0dca5d544df4c3f987e04d4584938c987f1b94a9089be984f04d45844917866e1c6448b8c27048309044e64c2787ea26fa5f9d773066e1c6497e86ab0dba2fcc82889be97e7245c1fc89be96e711bca544b698cfa4c5258bcb65001e2c5a5add25f26ee5cac4ac4b2d8d5a4e020ebd33703ae547a584d577146f3fbca6249cd8dca1b74ae84989939a4ad44c44a13a09a403c57c83e1137e52545a740ef81de52624d7c6a70e46177427a874d0cfa18749bd96610ebe4afc8e8803303da15a447188e10542227c45188a910b6224c30286bd090257b4a2796bc8a3700ac28d43958e465dbc823839511d90cde19b973d0e322f2435387230df61b8c36e89af179615542ac867d0c3a2e8c3af854921c2238a4d7d661179525de37286e3078e5ad23f3d16d29890cde38c8a670dba1f9ca0d83372ee51f9e19b87190fce245c38c83f717a1) (q (ReplayFast.packedGroup 6 0x2dacac68a888697291c4748823032e0e5c38a85ab0b5e324c52d834b150256348708a7295032a04411834b11d2291c52d84f5066e1c54582958d15312a064748a4714b6065c2d7871515010d2e4748a4714b6065c2d7871506962a06ac68a808697208c27a8b5d066e0e5c30d86fb22ba0d2c12d83ef29ae07a4bb3434ba2ba0cdc1cb861b10461c842ed87150df61d0cbb388cb119207a4a998f69222a411c1a58a50a2bb1a9419b83970c36208c0cb85ab19261c842ed87150df61b8c36e85550a72152421f86051136227444f953311de23445c4957114a22d9e390972f208d2d7619b83970c36208c37d86e30dba457252dc3971046065c2d58c930b5e13d419b87150df61b8c36e8a5b16ce55c45ae8b0516a2186c8aed15d2276223c2aa88612e8a1522582c6fb0dc6497c9bb86170aaa44ea523c8e91046065c1cb87210e9e0cdc37d9199236616ac27a85af19265d248e788e11126291c5a88bed1691291e1cb8337239e238444988e3113e43ac34188230e421bec37186dd0c361a94824915d11865b443a183db087e0d2c2aa85a70a922c1452351b396964666ac688e914c6065c41183970b560cdc8e788db23321bec18e87210e9e13d4ba488e321d6228c47088931ed22114535438189be0e02422c6830e421a84311916d264e1afc35e9373279a40cc3a2841f044603042b4833d09ba21141c05199872e0cdc41191cf11b6417c47188a3032e16ac64986830dca548409a954f1612193c8cc86230d7e0b5c8055199aae22e12582d571160945b6ae99099a1c65312474c8e9072e208c0cb8337213215642d794950e422bd482688ef11264dcc5da5099872e42644118721066e1bec8b69199239e2384449949515e62fb457d89af15f946668b6949515e945b61cb9099066e1aa41f18990a133065c1cb83370e2a1b943718c510b5e2eac84c8b0107d60424803855112b20dd40f4967f17ad42661cb8721066e1c5482688f111de227c44994f317da2f5a628c715177123a638a8b5711d2065c1cb8721066e31441f18b4b15c616bc5a491cf22da2732628c6a9132123a63548397066e0f6c47489918e425d9480749779ed24132411c3970e420cdc2ed871b0dc6426461c868318a2208c4bb89910d520f84807978b11e125de628871b12ee2d1a411c82318a31c6c5c78c5123320e5c0cb8721066e1c6c37d86e30dba16bc8d981090a9a25645898555172a10fc8bec61b22fa230a8d9c71b1719466638d8af1233230e419b97652099466684c871b14bd426614f81970e3646648d9833b171e16bc84c89b6a36b234493f51b3872e1c6c8d981cd15e146ce38d8b472b1a26da8ccc71b104626da8c8c6b50e321b8c36e9377089e497c2bb91910c29317eab88a5e832f065c1cb8c5f066e1c6c8e788db1ed25c5c5cb509994be2bc4495880517193d3613b80b904e1137e315822520650cc619885c3017a02dc13a4331818202ec13a4197872e317c19b86830662125c390831d0df63d3484c9717032e324c8d59315238623848dc85bd112602fc3a38743023618a43158381108a137a0cbc19706620e5c3908c5f21321dec354971723661b8c8e395711509426619b976518bd3d361cb8c5f066e1bec7a697170d42188cb7d91d3067a4aca7e3d57114c53d36198839718be1c848d986e31f8d393672685c70b92396a726cf4d0b9639324e6c6fb0dca1b8c4e65027a0be46d262fc715072e1c6c5cd902717560cdc2ac8c5ea04f1c541988197072e0cdc84c8b0123321c84ab89231247e29bc5eb91110f06409ca7951998e2a0e5c38d8b9b066e46ac62f5099832e0e5c19b87150dc6233c2aa8c5f989a2f72198c197072e0cdc38a871b0dc647bc1988b8917362c042cf8bb921ae46642aa88cf175529de884915c939b401c1ba87470a73155446743318b3e0e5c19b868323de065c390871b0df60cc429c8af116f224ac5a38b8f23fe44c491b8393171a201462f453986620e5c19b868323de1c8437d86e50a7246cc57a8b7d17662d2ca62923711c20f6c1f088932a36298a198c39723de1c8419b838f066214e48d98af516fa2ecca6289cd11b61aa498d4331872e47bc0cb87210e362bc45bc8b8f07d6404c84c833114ee1dea8f7c3970e3607348f78b47254647c48f78197066e1c6c3728b79171e47fc8098135209a548452f52a3872e47c419b91ef039a065c38d86e5168e24acb4e81572546236c7b4904d14bd4a8e88083b9210947c661c91ef872e1c8419b87150dc61b748f791f117122ee486b9199205a15545d586a50a92113c5eb51f1a3de0e5c0e6871516ae47c40cb523f87c629ba8f7c397039a065c39083370df61b8c8f7923f26da07345a2523f8d061bec21094c5246e238c46d83e3109a3da43bd864f093e13448f895e514a947c6371936ca3df1c848d98683039a48dc1ed83e3169648fc53151ab8aca324a0cbc197186943865409231153123a638a8b56832f0cdc0cb8539aeca42320cbcc51072e1c848d988e9066e1b740cb88e111de44043bd83b90d3a2704b0091aa832f0cdcbb2853918a20e5c39091b30dba1dec34e89c10a6e26ec0cb89b88a7323a4371853923e243841cb83370d061c8437d91ef213143868708b50a513112426251f1872e1c8419b86830df648dc29c8c51072e1c848d983db17664266846909911dd) (ReplayFast.packedGroup 6 0x238446d88a921963eb42c988988e9746fc4e943ad875a41f238cc39703de136c28983ed0e362bc461f965714be1a8c3c383370c4630e41e387190df61b7448b822f257e28745ca82d709da075cac84513ae5207ba26dc1ef088b1b7480c421b8e4a42520f7c71b032e07bc5ce4205877e28ba0f7c197139a0cdc8e781ef032e27cc1cb880d0e4e1b44289821b066e1a0c53986fb11c643ac2f7841f206600a447088931ff2216c0f781970e321c5436e88530d3a207c4b38795192646ac3a5820509be27bc48e844f24be185411a863f09c211ec7a18f3909b611124b3c1ef032e247491889ee923b065c4eb4853872e203439386d10a2629cc47088931ff2216c47188a321d6065c19b831d0df6207c1c0897b12ce2474102898923550e0634186bf0d7a030481982230bde107c01486d30f6a214c26e856507021d2a40fc5690a2d08160cb87190e2a1b7401a897b12ce2474227925f0d5a41744c49287040a1e548bc43818d061afc35e80c12066088c1c085ee901b144c10d83370d0629cc37d88e321d617bc20f903300520e5c47088931ff2228c36981970e861d1485f91ab0ad2137c544880d257e1af406084dd150a214c4b387b48703518c40f8380950b1374429923112f61ed2406c197072e20345424a89872e23844498a730a263fe40cb8c3717da3182542c8e321d60cdc53986fb0a260e5c47088930e8a1d0c1ba91ab0aaa086c81981c31ff2065c5428a89163a48c459b4a898d4607bc0cb86e5151230cc54181212b9d2a26351869d032e1b8c36e8989090a138c4be8a9b098a132c2a695110892029cb794a85832e30dc63089891679144e0f781970a261a7c4f945138df61d3419b839711c2224c53988e321d61a0c39185ef0e86144cba485690aaa45a420f8ff91146227c0cb86e30dba181c302833f087e2a2435e8a8495130e5c3918a7311c6227c302843f0c0e238444986fb0e86155419b90eb22d2137c8198197063a1b8c36e941501824afc542c549186d086e19b868314e61bec47190eb0bde107c81988e11126228c44f86d30e9a065c1cb831d180223a45ff87230d3e40a48b487430c6a1afc35e833f043615a406094149503429487588d10aca42fc368913a94fb06dc1314a538d064a948e74a398e464e0a369d099214907be0cb8bdf072e065c24c8a7d0da60cdc1cb8a3922da07bc0cb86fb0dc62c448e38b23246255c459b89af14a529f636981ef066e28e43418197072e1c6c37d86e323564c54470966111264dcc3938b5b166d1b4e0cb8a81175907be5408197175a065c5ef81090dc60e5c29c8a73032e1bec36e8a7d11c2224c3a583751fba07bc1fa8a7083df29f44708109032e1b747ee83eb16b2093453981090dba3f741ed86e506de07a47b186a3066e0e5c51c916d0dc614e434181970df620f444985f10e86070c3698b8b145e29f447188db10063eb4156839d05ae0ee40f74a7d94fa28e2540c1970e2a2f9419b839714e63fe48d788ca94fb473c19b4a7789da301c80a4a73832e0e5c38c84a294a31c948c142ed818e0aec1764a39832e273638a8be491d3065c5c5871b16f223a4a6d89b491d323a41cb8aef001e2d1248bc6230d460b6495f48e9832e2e2c97e83f3136914ee29d8617087e25fa422cf8f1755208e39088448b4f29dc82343919fee41b20cbc6e31f1a065a1a5c3e107c62b8a0cbc823032e0e5c19b86fb06960e4447485ab0b5e324c48b8683239e26e44c489c10c361a9482483db0b4d245e1a58c3491d30d2c4dd439186960e444dd43958ab210421c8c34b072e0cdc38a83910d52267c1f18991138d0e461a5899f072e208c0cb85ab192616bc27a834b0e421d3c19b87150df6271c4c689b9239e4644ba488e111b627044498f690c362d9a1a5c39507220e5c19b86fb0dc61b741a585390212154c21f8a510dc604244ac8bb286970e541cb834b039a2bd21cac39111d20d2c1cb872110460cdc8e788e11126245c4e686fb0e9e13d4ba481970b56324c0e68bed2ae20e541cc8b0915dd0e560e6839515f527361fa89cc922f0cdc2ed8683072e208c27a91cf11c6236c82f8f691f5a245c4708893039a1c8437d86e317da292429c93730e86186c54a49178d522d92208c421298a468c8f1439194720e5c474834b039a208c0cb8721066e0e4464985ab0b5a104458a891718390e4651c839711d2208c19b957107222dec8b68ba6872355c42d9839711d20d2c41181970e420cdc18e86fb0ab216bc1c88bb5108b53a49b943918e9e1c8453984f30722440447188e111b643ac451885b11263da4422956126b22fd2539c4f32e9128e61cb88e90696208c0cb87210e9e0cdc18e86fb14e615642d785ad09e6324c51c8a850d424dcc36d88cb11921ea47b491010722403a51cc683039a1c84354824d07c24a7480783bf1f9223b451c87a9256a53145fa4a73872e23a41a5833714e60f845304a7393221a843548a7c91d3065c38a8c510b5e23a45d54a5b8e2a2eaa528c72122f923a61cb8823032e31442d58c9311d20424589843f0dc614e419b87150df6256452883f5015206840c54a518e4244445eb8a478c364d92474c3971046065c62885ab19260d2c0e683370e2a0c7437d88e9161e55c452886a9049a0f847e48b3a91d31c5441184f5066e2c145ae8b3486971c544748a470696))) (q (ReplayFast.packedGroup 6 0x52127fbca7105b228ba7eec5a917753f5e2f18bd09f93058c076816d22393f06311861918c9335635d8cd8852f05b414b4cb78dd21bcc2e58548995f33546904ca7996e32bc6534f9589462f8a7b9c2fb0e1a09240e4911721fe0c927b5c6ad089e530a7b1cc9317213d0e23b90b69e73324c5e14ebd94c60b645104ce59cb23d242dc8f5898a32aac5118bc1178a29943fe8bbc987f196c2114c3d89fa1c4c9464c3988ea51d261ac7210b561c048d59027273108461f5873f0622442c0a095210421308ea168f94983f13dc9584c1d8d121bf430e9379226d304e36e86e316c9301e32d944c98031bf4b304bff8d6212142674bf5982640d43d490e70d9644da5f6c6ab0e6a58025b5c46d08ee13124c4d06d13123bfa108c10907d6548c12f82610422447c4ac4b6796ce16b42d78c3c96cf308c2d58c1e96cb00e401e855296bb1bb4aa24b3b89c612da59ac73f06261be2591cce516a5214e0ab957d0dda1bdc4294b1d81b6488a58ac03d286527de2428429082d27764ee85ab13ed2c4634b8776961f3dcc3349514960b1414b904a9991de204417d83bb0e1a19460e4832a8563046c86a42ab8562194415545998d4e1662544c3bf04920f84542c6a90fd929de395939a94e71a94124868d29a1296e1f7923c93a705041e6c697079a09549458776939b1c2489749af890a584a4c4c46b08a125de17d87092eb9251600287590cda1254b0e491d89e61cac96447838e521e0a48bc20b298523a639891f290d313d48dd48458bca1cec22786ad12b21be430a810901ca4f22417c491014a133a412c5db2d911d9e06382f28d9f41cc1d044a78daa1b2436786d70ecd128625386470941207e34495f8900f0f54b5347f392ee236a3f6c8250fda1b3496247eda01e1b1c412471b87be4e7a38cc67d0ec11c56347879e8c6b4cd43cf459987ba30140f990f10559097e18b825f076d165e2cc85970c9e1b443c146298eda481435f456989ee16bc3958f7c8a77475c2cc45138eb2577a244c6d90da20f84417905882eb12240ba44df89ca4f7a26dc4991605106e348863e87ef26ac1cbc00f133d0de65b98614867b3f5c30a8b730c210cdeba38afa860711fc1c441138e6a1aac4bf81130c2107be351867d0ebe238c40182d9115a485c95f4005866e0e5c002871903de1c942ac8303239e2384449937313850c0e0f78c34849f1c943a38743068214ea0f7c3970e3200140f783370dba093c434938f083e188c8e8424f872e1c640f787150dba4e3ca6d8196845f1e7c8df40058e3608bc1fb8719072e1c540cb824f045e00141fb8719072e0cdc37d86e3083e45b4181800f16a22d144d7891c86070cdc1cb871907ee08bc20f916d049e001437d86e315f62bbc4d796be849f08bc26f83f70e320e5c19b8715083e065c8b68378845f137c00283f7072e0cdc12791cf11c2224c1818afd0e4e08bc5f68bd28607093c37d8337072e1c6434191cf11c643ac31484df000a0c7431186a322da245c95f903305ae0b740e18303067a0de691888e8867b2e0c5138255078a3f02181c02926f659842b487f28603188c30d8bd2849f136c00283f70e320e5c19b8715063a1bec5ee894f1602253433d86230d461c9c4228bb90ea213d428995750d7e4d8420d88b3115e0de441e86350ffe0c042f88303067e0cf41568f63049e5a7a289c71517ba0a7c0f79125239a1e1c38a84ed026a1c641cb83370dc255b48218b8889b7136c26fc4df07ee1c641c0839689bf296c002871903de0e5c19b86fb0dc61b845d3916d09be2dec8e38b9f239e26bc46d8ba520be1aac53b44df974e245c50f441f883e2bf21c0c3811691136e89681ee800b00141fb871903de0e5c5d38afd14d6538420fc00f16a50e060078af2800b0fdc38c81ef072e1c540028a6f032e53845d5419796ae003c5804005800a0cdc1cb871922da0fdc0f786e30dba5bac289800f248a2d2c8e38b44800b0e5c19b87190e2a0c7437d84f5239e238c47090eb113e228c26d80050702065c3cf43818c46216c449881f0d3e4dec75e80330701065e1fb8719072e065c0078a4915e6464457d419783de1ac436e81972c76414452a419783de0fdc36e8197248a2d248c88b50832f1b8c36e8a69165a2982002c6fb063a0cdc33d83970c461c648e788e321d617c438a819709b6238442d84f51126207c46d905f1146294c20f802b22da1d341fb80050c9e3dac3cf87ed0b661c9c3a2830109be072c3f4887d0b611fb637086df14922bbc9748a08800b4afc35e822301820b8c40387ed0f6a00140e5491da38e2d2a3f9c0330fe5144e4e9916d14d50fde19b89cd03de144c1fb83f9072e1c6448e8c930df625145308ba7122e45b450f92b516f525164e18337072e1c648b6833b063a1bec3718989128a274c2cf8b7d09c6121448b91bd1441274e52e91c714c5251631184f5239e238c47090eb1146216c449881f128a29a4481869f0701251631191cf11c2224c27a885b103e238c45190eb0d4626bc4a28380939b07bc28983f91869259e5a8824d14d118a620f86290bdd24762d9871a90d3536c0f74853aaae1e42406c08f0d32596238dc86903dd1c6638d86e318ce1c6438d8b47187207bc1cb83370e361bec36e880d2c7626da406ca5f136e1a0c3a685db29b62e5c57886a30e4e473c17f824d11c6) (q (ReplayFast.packedGroup 6 0x10c05680bd016e01746368c73097a46ec11e823306d5010e67e802d095611c4a4280f101da025c1ad833b0136179c2f48039004a017c2f18437092e07c40f08043023a32246458c7706660d7c25e8081197e332494c87c1035e07e20f0ccfd005a12ac238948501e203b404b835b013603cc0f084c90bce17a467e8039004a017c2f18471086e125c255911d019212f402e81e30432178c1ae8fe718e2089c01a8d0286bb1ba437a836b066631c464a822686b7179c2f48039004a4ff408580a52239078601c8cfd08e2521407680f1095607849fe90330215078601c8cfd08e2521407684ab0dd21bcc19d835b06ca078488e84bd046715241ae41e1a22a323c6458c6d190a320c23380270e820e0a04dccfd005a11c4a4286e101da179c2f480970072009402f90290bc610dc24b80f101e612ac0f8818f0cba024c05890f1223a1ddc8f4937527fa0794090809b03c20114272959500ba08cca3c836504860bbc3cf959f19d619945e142338bd2178c8f481e528a2116411982010f2a3144675866593ba34aa22cc6e90cca19bc37a836b05aa08f43ca8c7d199a33646968cc3217627f20f0cc71016200bc63d94670f821ef43da90c7023a3224a3c835f19e6509c664409b8072199410c8cbb18de01741b280d30135025e67e802d08e2521407985e30bce10dc255866f0bd21164049809703ca44347e492c0812f07c42f28cfd1a3a3ff40f181e127c212ac63d8cfd095631c40f880b10bc6179c2388437092e0184a3387c10f7a1ed48638c6f053e025a22cccfd005a11c4a4280ed01e21162264d1151919116667e84ab0bca34747fe81e318f632340f880b7004e179467e84711a3a3ff49f085e30bce10dc24b84ab0bd200dc064802500ba017c10c81e1044f1ec4860808118f5078e22c8d0108ce341a0f0c11d022a325a016c1f119fa345468481e303c22b446158add0992322c640802d044d13260f88cfd15a2199433687c7023a045464b803909911f1e0f88cfd03c607845688c2b1a123454332866d0f8e2b7c65d803b09912b7e67e81e303c22b7c01781f11a2a435256fc02918e2058464d4add83e22b446158cfd03c607846848d15191e3464660802f023a00a40c987dd0fc2431c3da8c6f053e0262113c11d0052089a264c4c915bd2b460f88d1515a22b745e14c95806a00cc6634add83e2063c2e84ad183e22b4467e803715be34540c78add0ba23d8a643cf39172130b637f91b095bb03cc9f94ad199fa078c0f08add15a1078e02d804d15bd078633685e30bd2179c0f081e3237a03cc21d4ad183e230ac6448d091a2a33f46168c8f190a3204116802921aa00b601a802d15a2321a616c1f1185a322608e811b19c130b60f88c2b1a12345467e86650cda178c32e85e70f8e30b40b084b3086e132623484c8844f089c86a4c718052009c63847c78f8e07c2637c219207632ea616c02f1942327464d822d00524352615c0bf19112b7667e8add0cca19b42624adf8bc619742f39485086e3fac076902495bb00dc568c6e90de6178c32e85e50bce11a47fe84370a9a3fac8e141f199fa34946598fd718de2b440f88469097a47ca568c12902ce197433685e30bce2b4425991f30876016c079838c95a300dc0b391150252031433785e90bce11c42e69485035603b456e41f18bd200dc0629015025205a40b38cd50bc632540f286e120fa19743bb8ad10f3e33a465b920503e233bc56f8c2d21b6186c6154cd58cda19bc2f1865d0bce0a6414d91e9046e03cc02e843b08e212ca64ac6f50bc617a437080f30672521402d81e095a32b446904adda21e0092568c5e515a246cc56e4c6f996631bc67e8cd508e252148ff8c94a42f05a4a6c4add8bca2b7456851f38cda178c32e85e723e548160bb8120a3ff00dc64651f3886e059c2594cab8d4631d633d95c498df33f42f185e723e631d46558469086e125c8ff84ab259a31ba63accfd0bc6179c8ff8471095610dc24b9205259a31d2902c471290a12ac049815b007a03b488e51ff8126478a66ac16719a947ce049843f0cca19b42675059877e1d8266ac66d0bc619742f384b3087610dc0278c9581da41623e9cd2d19aa3442298c7d30a6112ae2f185e708e212aa529c70514a507c60f891f30a5a14bc64a51f39a0214d464b51f180c251248f7d2d300fd478e33686650995475e01c803d0a9d474e02d8586a387036c8125115806e44528ddc231057640ea8d9c62327dd46be16783fca333232c3a15191857a5092006c099001a1f2a8c1c28705dd45f65d881c9144133c608d80bd29ee0b8a674cce919820c8c67851798c3618645ed5169806e00ec16a515d8d7e407438c51158bd2179c03780dd00491f3e124975c85cb1f3c1724cf7812e431c3ee819099b3333466c8cf6a2233fdc5ef4d09a222119c2328d08a2234a6c68c445988b6116468c50f19f923fa2870c4db17c541f633786f520f933661528cd8a16f05e42a65099a3365bbc9a04a818e162a0284acbe52a6a2d6214bc66f0cba0a5a845d0db17c912ae2558436a02b148c80a507da92e0ed2839c6e90dea17942f4836d11824b2a82cc16702b64472819c181223940a62f485e7205130be6178d209faf178c2f286369f83178c2f286371f8131f66618cd904d631f27e0c5e517be3f5c7e08d20a0534f44845501588e6) (ReplayFast.packedGroup 6 0x1d143a1846306e7047c41042f1935619f4a7389970dfa185c3118611137e07a4910898506e622b417887188f931f643e44a9ba5fa46fc355966717da2a6c60689b8986711fc9c89136981b3dac22789930a12082c1b2854b20962ce62e391c495371794acf8a9a8f1b1aacb33878d237d2a6e20d8ba08f1b1e344de4a839e72273a168c2d115061aacb3385e52b3e16a42d9841b13712a0e16894db13810b462d582d117b125f634a84ae85a30b442d585a912f9275ea14809092fb16cc7e0829f175a106e39e86ad2c023dac227925f041608d44be89930dde447c24891c5099e11e4064807108364bfa4c9d25f1ed608d4105844f0e7a1ab4b008c0d0a922564083812720963d0c267497d8212275a168c5ab0b5225f439e86ad2c020b4454189931ed6113c084820b13af20bc88f855285a31cf4356960125c23d84106905d0896275c1fa82d10152535c59c84cb04a234724beca9b186625f440289ee878b0f1427682550d260774ac448898b7a222435e523f85b255aa91bc751264148b61a4835a8943009c01584a0a4471a9487d51a38e0e488c8d1974a928b142c4a245f38d0617cc8804fd3a2ce3f4c18c904aa44b0f6c92940df81be5572250c4d50941488e27a95eca1ff0cac87f82768be7438c014802b0e0a17ca902cb45077a2a8a8ffcd5f1daa12747664e7584da09a46a94d6d9ada09ac73a51f38faa42ee85d88c8a3df1d5cb5d51e782820fccba64413882a143c20984c4a3870b4ca0e51bb8bb61c3417c88bc984f309c38c50a388ee428a07cc11701f130d62d98c349d571a1cbac41e3806a078a434c75110d104be0978eaa86b703641ad4977877a25da5aec6f716b921b6350886c902f1c2440b51558e0a455204dc687013545663ad91e68a2709242894f7387763dca82cc68b20b12cd62f48b3489131aa424444df890a137a0a9c15322b11466385851896731ad459c504f8d0a413a252c685094946ce37e937a91d30f7447450f1877643c28d8c68526a52b7e22a945c9183124446043e987d22b7a8c8c0b1280d214e1f98852882f141c20b49f78a0e27da8bac00526910ce600283388e3b001438e417382e64e9a139c65704e50d363a8834ca2e700148b951658cf6547262dc72318b545563a69748a2771c0cb9c51158e0e5dba887c7512459442639496f09f9f52147e74b2d8e762cb287ac70d21e933d637f8cf4a1e31c349f150cd8e12532285dc703269542ae38192588d6f1d4435b507d8dfe4caa838c75929f540ee015942ea067001406f4f7d8b563df266cc49d000e1f040408003001633620f1c0bf03c51fce4e3837393560efc4c2436b8f52209c17d93190c920e72092c7f3226d039e1b9836b01ce0492814c6fd17b54056b8b9109264d40161e793d29fd712747214fd787924f4a7e4c11d02361d1a7c1c4e32282131c9fc92ea9ec72da480296069e4b140c4e24ec586c61be2755d3f50355386e1848e1a9cd314d486c4e1b8e7e49820d7c027035d360e204845508491e9e01380af0f4d358609694589a5b148c09684730b1134ae02a80530c79347631c8fb69a3302a435a83ef22e9345635a873b089e185477f882f0412412c88f81050aa5237637e870911b9342623b92f49a0f02dca294d0388ba119479243539126206c39383770faa0d4c30b95969a0301bc7ce4cfd823e03043db4cf389aa44fc2d4905f1106450a677c681048e0b641384ceb8de242ac8384ce9822a046c6c148c184ba029c03c436d86da23041b74ce18e0e4554aa747af84921ebc6024cd98056127422e918499ab196c335829a999b3014664d09d1ed9331e6d08f2305523aaa661c2d929e93306384974a997f19f465dc3dd29cd32de1e5829299671c0ca9c459b89ee166a650cec51ac209bc73447898cb61e222ccc24d0b31327617d92c699370ef4542c3e11509325e26a8f48992b047c3db4c8f8e5616b49ca4a85849a2a123f6c3bf0fd9323617c886a991728dc7f94c898e0e1a248aa8ff2990b41dc641d0052e95320635086be98fb1c3c17c832a98f73e248718f8098ef1c1489b4c718d4219f49ca4c6f8b5e4892636c47f23110c961bb82f9064931468cd93250fa930ae0e48eac981f44fc8b2821a95bf096c93a831120ba083439e94d71f052b7634286a10c46135498b971695a31b4483b4a478b565c5a4eec485096921ae2ed90cc90171bfc34f8a469013157439287468fcf19f43b247cf9c32393c2f68e408f8f386c72b4741815252b4a6b46f38e46187485f46e18dfa4e2a337c68b0f9d199603080af23de4b3a168c0a90d6a0fd416882cb0cea08344c445cf8e1644ea2b7c7072d8d144e8cd83bb2e1513763f38ff8899346acb3044ab8e7e0014184851288cf10847c044598cfa4122220c03b006e19d433482d4870711a4607435f829e0c64a9042bb85760bca0e5c32303950d7635d846510150d6e08a93e686673fa428f85250df10b8e39c90188467497c5a842278c461a84341872120ee23c4a4092b321d64dc20fcc4d10b9d07c613388a681f71a149d040418cda197425a403f881200fc020844101f500b667e90150059078e22b907e83c3031c8c841afa8de1ec204dc70d2e0d025e23184dd10d615ba016cfd70059010e0cd880905c500b60f88cfd0dd21bcc37a802d08e212aca4280f101da025c01c809b06b6)))) (q (q (ReplayFast.packedGroup 6 0x1c241de863095bb16a410d86bb22852b5612683e1073d2b1e30c919a9503155467a452b8e4a227444992510c0a14ac3a1414f8632053c1d849398dfe20f444985f10e8a070c1ba833890e321c4894491d86ee1c9c3a348a78d46229a469c4212272490a446c7730eea1b9493e48898e1e0bec48e485980b247ea3b8c67f09aa1dc23ebc189031a067408746e193120fd433a904b040e535a2ebcc832c0d15b617d886a820708340814551958e2b543878c1084d309a41918a0289c31a9435092288817094ca44419181b204541c987d703210eb613592e4873302dc1ad40f9868a066486280f886d71c842d5877a834b0ef41b541a38a0a3dd44c98b04812f068c2f5809714e21e4c66d8fd114c5025e0d185b30c461bfc39086a1034a298c1cc85110e260eb452e956f083233d463a93272aea030444790eb1ed2234487d8745023e025a1d6c5110d421c840d185b30cf6240c480897d14c213f42b887f50a4e29a420c8c2d19ea31d4aba811f04525dea1ccc1a514c61a84390874f0346188c33d86ff0bb6297c43684f514c20eb452e847f2ada4294b518135111e0f6c3dd88a705ee0e6412283b714a90eb639085eb2ade138c3c68419278633d426385552c4e05dc2a541a58e42068c7d88f8f14be29842ac8cf52eb61064ab78a5c8347188c53283ad0816068c531848f034a405c3ce8a5f12722a0452e41a589c2154453041a388160eb453286230bd606940d185a914be1e744c68a6109fa1ac42eb94db2cd6514439b8a5d149229541ed8695090a1c9c17f86e119ea571c2b646e18aaa16dc9bb854d0c6e05e472b45d7875a2994311840b09c229842a88a63131a536c524872728a20fcc52a82ff034a297c27e871307b619ec37f847f09aa4d4420c97710adb1d44311867b0dfe4dcc36d88d11196163c45188271f220e8a2a8c48f29da405c52e8a8114bd13862d48a63131a214c7d894db14aa297c0078a4888170eb4532879f081644b480c8a610dd616a47c68a62881729c42d585ad1fdd0eb653286230dfe17ac1d68a6f0f3e1d2c5388721189a089c83b85650aba291447888ef14be298400290eb112613f4bbc43ad94ca188c33d86ff0bd6176c4818901075a297c3898fb114c61d440d1879d09c215542b6855d0ad6298427e93772c8a29a431b843f0e461a7c694860523de226c44e889f05ee223445987e5263e17c435e86bf0816030426a822323090eb653286230dfe24148d58a81034a313452e8a6314e21a5424294ed21621ac483885a32e8229841ed8245075a04d41dc821b14aa47941cf44e194ca15443cf86230cf61bfc2f585d714c21c94607821b19ea297446888c908321a5424288a310aa12bc95784d109c210fc35e91930d3e29a22ebca650aa21e7c53286230cf617ac2eb8a5d09aa22242de869f110e29a444990b926e5175e35887570d2a121468f8f570cee494c31b45518c4619ec0d18a6f0dc244b453041a594ca188c2f591ab11a6154453892590e95068e2f585d714ba188c37f93b714be068c53291ab0aa2069453845518b5631320d2d259225a21647fc8a60834717ac2eb8a5d276e297c27a86230bb61d44b39911b148a1b8c3728add14e21c84436970323e629848088a49131a0f6c8ad956f09c6154446781a3200e06942398fcc95bb17ac2eb8a5d14a7111488d45d794ce188c33d86ff1206240487385d714de44dc7568a5311c6238420e88a311262b747e88a710e4225f4bc78c810e8a4dcc26b822319292b7626a86e12f1e498453045d794ce188c37f85d714ca303c5308add0b56498256ec6ff0c4629946078a6115ba49868968a708baf299c31185d71eb5439e23f86230cf61bfc27a84212c864d442aa81f923553f4635882e3237e44b43c78a4914d22984535869f09ee1c943a88a670c461bfc2ed874b131a0fcc52a82ff0db622f4296889b0c0925f623f962c8baf29ac31b91bf14e21a842eb8a5f0fea3ec49db8a6114c631b452e45d794d618dc8df8a710e42299c31185d714c21564436975b14c624e452e45d794d618dc8df8a710e42299c2279231208a297411a975b0c7e155423c898d0a9654242eb48d394d616cc38085650f3a1e7c92c88590de63f4242cc4f51196234c81a88590f56439c2ca85150b7a297423e841909a225f292cc5a914c22634a2894db07e649645244fd18b661e743588a691fa216a41788a61131a2924b359259801e29527e8c5b3217229ac3cf856509ea3f4452e975b1fe628f45334fd18b661e743ab879f0aca144434a8fd124a615fc7a752538bca4114227841b0376534a85cc5e50e4e1c94524841b14c13f2605f87470e863f2485c52458c9e192cb7e51ad869629241ef8a549f83515424e92fa9ed72e1416c8a5c9a3b00ec0da950a981b1e0c2d591ac953716ac3c1877f0f0221e493448ad86120ce21aec22b06b9003610e800c8803061c200818482071ab4a61844b01520fd416a825d04b250b401281032bc520861f092828f0716ac47992710f062f543c086a90efe1cac4488a6d15fe41745d447d987aa2ac23c1c6a50f051e36ab793c31f050bc6a6d82d11382567c39c833b0d564bf4b3393a307b61e343ae8a9b137a23e44c689ab11ee09344e289c30dfa1c9433e94e705e21f6438c91370fe64ad44da47d98d46238c47088a32b6a224c35e82db05ba) (q (ReplayFast.packedGroup 6 0x1b26f1d3b90fa23f9a036c16100d900be018802e81971ac426584c7091a39ec33086751c1501b60c28de30b8e15c406586b10996131c2468e7b0cc219d40368e0b807a4bf435887570a4a147c0768fc3250a50b418b81bd235d382670586bb1c113b2e97e8e7a9c9306f40124d839b06392273fc4fd12b137fe31e8637047659226f1cde3025a05b42c387371d19378e3cf91210f0e05b4211c4231ecd032e065941d1bc64bf46ff93350f3e15c473dc6b1099639be263848d08a137fea0882ef2b1608c4359806b05a9378e065941d0f0e1e146f193350f3e15c42be883b19ee37fc2654465817e119486a41e3817e064c3f087e30f6a078c681483f805602fc41f4d71806235c2733cb15098d37fe2468e7e9bc71e1c065941d26dd372605e80bf1dad371697e86b32b3e4582160c2c105dd370e04694189b7700f42634d898756542c18d83f902b1010e05e80429b0b1e4c1ec8d6f8eae1e141d286f899ef08fc951422b8456088c1148dbb1cdd01860308fe319ee1f7c16c93d69a3f35cc35d8d6e8f831aec6b447a78d763bd2137cfd904de045c71b426f8a2200c466c8e4b283a03246c48061004e1ed43d387c105b201fa0d7c02d1ab6370c37c8031035e3fb40b182651d7e347c1378e609a73371c0188d390056046c8404d398062046c6ad80272101109e6ae8031000634e46e28dc9084e370a6aecd3f1b09136608d91ff035e00ac00391850f82002c26c80811ab9136601584d8835f356c0d78dfe9a8b35147138da71faa3b2c71442259b7608922f4cf8d02b1079668f81e50bd21be26f0ce7b04d23c42421ce7b1086378a6ddc219278e087a69fc45d08ca3b3a112c225045a399a41fc45d21a91fa67278e411c3252e469f44439c4a1aec71c428b99ba099413d828b29621fa4261883f08863bda6c8ce7502b1360682586769a83046c6b78d411aae52c406c834926061fa2191c323155e18645564d058646436c55a45ed805217b42308d048f4f1e9c86394dc9ae300d40198dba805f00cc0178d80908700a44214d3f864651b2158c5110562374405f81151de6117466c8d668563296405f851102360ac46f0845d19b234fa158c0310562117426cc11b241d0ac6018811b09a212dc05f84d90f6a0ac43e084d51ae2519c6c84e5f9cbe48b46fb4e1d844a08b470e4c29985208dcb61945aa6cb38dc9b2936d822e36b29b2c4d1016a3f546dfcd4b19b2390a41dc03b04620172313c0331b7d109e24e945519b21f04313883b084d4d6622594d2a6a701bc0bf81589fdf11747e04ecb822e3362310c62f0c4e188462a47c58bda1f126c3c0371fdd361676b84611d9534d669a80b7017e357269acd45017638a2698d04b02a91b163628d85015e351205acd351b0e02ec05a8d309b0f35240578d869a6b02dc05f80b11a694d463cb8785030d4d2e05890d8a6930fec0c5532b9dba16e476a5325806e030c02e4d3393560f7c4e446c5816e02c469941a9938a188c4df41a7834e06a402e46c388f6161a320c6c50c821b0a990d0450c6d4c6e8d690e0a2bb19f437e915ca62f35b44da52fb93ba13ba972c65f0ce212ca952d1010e0a4a9296dcf6b14354b3e16c8a6ca58b241416c88fea5871abcb0052b185b24ac452482ff14a94ace9588cc99432286c4fc8a2b049a3322958c2d91ed62954536824919914a8e31e8bed00b9437606c90dc89b3134c26c8b7ea53b1d5c989878501c939fea3584c6875b383c6ba83ad1cfd4a6e05e80c11c9d4a6605980b91a614a2e51282d914cd4a264a3861d12954a0e0be8fe4a4d3288c16c8a64a4c303248b4525981c6043a91cc3d50f3d448606684ee9d1b1e7c3ce947b1ecd3a1e2368545024e161a741c02b2309387e0c084c6844300d40198e1e843f087c110822b043a3a32110c21f1d06088475d421f843e08b41148e8686e30dc4048403f8a6a00fa61ac7110d1e55248a64b5d862244824d0c4f51869263e18c8b5c86f726841f1898e86ab16ac91c836a82330dec1aa81190e8d494e2ee861d23e50036153800c9d8b1504762524382d21dca6b6cf491afa12747974d5588ba3362650cca11aaa35b2914c6b12511229e12688a6a3f74914b4d51e583e646ca2fec42d0bf945a623884ee999333241d051438c3a28e2329c67f1146213424f86530d7944e61288ceb8bc61a4c33b46f58dea33aa3f6c2490fd92a263458a889e8700dc7a1512989fa4b0c0df86f883bf06dc0ef4d078dca1bdc2934851937227242d789ba808b02dc9f48d07008a2142891c74d2d9543ce2429638a1cf1be4862cf910ced42e62ed82fb0ea61cbcab98ac6a163072488b90f324853ea62ab96070b5a3ea2838c5af1fe539d600d8e74842706f41094c0fa246303c228409da2c2027402d84ee9f8b545c7e24fef818e01727e8c03900760da27c8c1bf04c639d600c831a9ce7220c2e04d51a08a06ecb584d29807608d402e4d1f8372079264ac2492ec509ae73a826a89cf13a4273805c985b198432d8037007a133a608c70b0e1e2b625b8c26f0bda2892135ce7304d635aa595c0a927952a36331865b22d129660158029004e3542525ca4b16e22cac1ee8a8c9497292c52c83e315cd292e1f083df1495303e010802306350b1e16384bb0ced204e409832a8d97001418583c92919191e32386cb0b292c160d085d08c63) (ReplayFast.packedGroup 6 0x2d94a1080ad0192447425c86f90cee06fc18d833b13320a74708835b1bd9266614e8e56932b56bc7e18987837a0d8418d427f8002148c3cf84b701e60edc3c28713266a147c0b7876d011a03b41ed8757068a0a744de8dc9130609fc7078d751bce0cec1cc4345853a09be7ea8e2f1c8a35346d7929b04dd09fe14e827f130606b2046c3db0eae0b5c17782bd2b3e3e6c15c808d2b5e0d1423b80d325f50d161a2829d04fe131c236946b0a52260c7078de7257636524c1c5b91ead0d166d6829d068a38e41a48e2290fb11dc97d4835898e11b473d47a7805a0a4c6398ccf19ae2dc465e4625819642021dbc00101e61c5c7c5862525fa1e9c2e3857b0f26148ca5c85ff23ea40fc31e865b0cc619e411a8f5f0f220b3437687fd076e0ebe0b183ae8ffb0f640b781350fd647fc89290db256228644fc8a091976280a3f5ca5d17122bbc5a28cbb15451fa60e0904a8f4f189497e94510f3e4be480646259f161c5c2f180010eae03cc3c387850c4a171c3c9851f0a4603b437c85ff23ea0bdc3308d85202e05bc09a83ab0f4e567cb3382ef0e2b1c548ff89b48f4f0eac09a82f71b2258ec177862723fe1c5689290db2565189e52e8b8915de2d1465f8aa28c4b1c5c291861f8e2a17fa2f3cebd0bce0b6450d8a2b19e6287a2f3ca6114ba33cc536429d853a27ac30e89e688af115c68144618c4a18b430f8c54868b26544d3899d1306269430c8512868713dc929433d867a3bb46ef83491d250cf619e8dcf068636f219ec345069e3a2214ec62313c50a2e00f8158835b343437c831b037a06b213fcbc3133226b44d189872efe277a0d6cefb1c1a06b46f240298052368a101d4370df24f6c65341cb8c6e38743108e388197045408d8dce811b179c87c403f9c6a1fa471e400181e600049f9813327ea3f341c3945f2b5e00fc3cf85710b8e011c73d40678c464fc2023d59f29b64fea01fc73902661d5c38987930b0e13f40b68f671d1a19741ac400182c20004046808f0a461d5c0798067007e16cc2b8857d0b8e15ec3c9932504321ac42429149098a05b42928047040655c4a6d818726a20bbc1f98c0f05160cf40e582ef0196436c892829d032a09fc6e0429d9cc2341475742038f264c9410c85c70b664fec837820284ff046c6ed8d0521b636cc4a7883e84071fcc78980cb9bb606547874047800203cc2918067007e1e4c358816d01da14949998679090a171c26291490af615f499282190ae2022404787570406011c065957129b6061c9a883f3181e112ca8081ff067a51ac30b827f1c6a386471e82691c5109fe14e91252516436c9528e3104fe36a214ece271c4a369c13fc45d1069032e033803f0002023c3c9816d27f641bc065420385de41bc7cd83d901971fcc71f4067800202240478185007e15c42e3857b00ce032a01fc03f0001065605f8031022a518c14e40c3937e01b64c28997138e1ff44c64067935e0bba01fc79f0e2605b4a5a400182c200fc03680c3283a4adc291819500024cd43cf828b0d6215ec2be93250432030c03380370eae1494076902504fe47d40e5cde50b6600c408a81930fc23c9c01587b508c23d1c69486370c023bec08a81930fba1fc401481ada45a3a72014cdfb25aa37e2000c06d0186507495b93350f3e00fc0ca857b0afa15c429185550a4a4adc99a86b10eae1e7c2d9932504320a2c0b6803700ce03b4812827f25be13148fa944104ca03cc0008029048618dc2258025035a374408d81930fbe1f8c3f581cb0c4e518a0e5cdb30396375a014c6b10eae00dc033902504fe4b7c26280292b3e41bc83682032232303c38f8997137e271c4dc89c51376267c38482f909ee1b6a000c6b10eae00dc9928067204a09fc96f84c523ea08643cf85b304ca030c018811503261f7c3f187eb28c600046948637089600940d68ef31e1e072c72f400184321e7c2d98757006e1ac4033902504fe09941218001005106463d38eae8053019c3ab93fb2c7e536c9a88c0f089607fca804001822a00c40c987e328c61f8414f82c910fa00a40008e711bee064473b487d8f6a010c6ae428b817a02fc76a419580da4adc99a803f0f3e15ec2be9325043215c42d980c3283a148c3ab80f3050a33dc41d828705d252e4ad793fb0a4a58fca6d9351181e35c40ca887d0516046c6c0802b2102118422a8f3690fb35c443e8d8303c636ae08d8dd09b0700ac0148db290fb04540f1802b0052397c7354195ab5e0a1c14282190eae1de405f828b032a36d46f383231bb10a2e7368ef11d120a2c77e4195817e06543ee87f110fa360c2d885351e65360e74f8e7d1e963cd430192d49b033ca478683231cf100fe0b0803f00da4adc99a879f0af615f4061941d0a4603cc292851f01da05b40238e4b0d624adc3ab8037264a019c812827f25be13148fa8219018636b401b82211a5218dc2258fc3004a0c5c71b883508ba134c7058e3a906b045c7218df51c4200ac06c8349261509fe148827f039e3602110ce2d0d76395a023ce4b018238b201fc16100da4adc99a879f0af615f499282e927f6536cb1f80c319ee20ecad78523283a3f541438285043215c43ab80f30a224d442928c0f007e08846d68e37022e390c0158047106a1f1c6c1403f9d9e39046d58e4d1be6391c06c803e9d9f03cc26b8e3f1c1748145c4406dab32))) (q (ReplayFast.packedGroup 6 0xedc00a85710afa171c2bd87930052148c05d803f14b24bf431b85b30a2208ac1328163010a032c77d82ed016e064c3ef87e1218201fc00182b11e8d0bb66b58d53064635d2042d5a504ca296497e86371d96031c6c3883b043259f42288407010a045408d8d3b1b6237343e28dd2810b02fc31b81930fbe1f8486082ed08c2117426980851ae50bb63da80330062000c69b8fc11b7108ae00083b7002a15c42e3857b0f2600a429184b70eae0bbc34d86b30f2203b437486ed05da3b2a0d6c115023634ec6d88dcd1ba62dc46e540bba5fa061c0b781ad017500fe00a85c700524bf42bd8571007e06b40a081cb295e39ea0e5c16320c906b67bd906f05dd00fe29183b700524bf431b80150b8e3f540e58001096e1e4c2bd857d01e61444076822b02c606b466a8f5f007e09945fd93650c4a361c9b682e91b7e135c3f541ada5fa18dc25b875705de1a6c35987910dda1ba40d6863705de072c288936505db00dc17682c1056e1fa2115d2fd0f2615ec2e3857d0ae20004079818702de02ee1ec8e7b011b031c6c382e90156007403984512cf9010e82584c4805300543c9857b0b8e16cc1db80010eae03cc3c387850a4a147c29180ed14b212dc5fd808d01760d14014813502c60a4c34d80430c7e18dca55860b009a08642f28fc300ee0bdc1d58d89037e0c4c261802f059e17b43e3819b0fc208ac3da45ed85260eb4135912521b633221d6cec11cc63414759422b89a61faa021c163052604d4076875700860fc41d581490df2409496287a6808706bc07683db0eae03cc4ca8043044b08ac31082251d7506be4d280ca80870a4c1a284b717f629640798511035e3bec6c0836104d62674021841d14490d866ae842721a906be1a284b717f603cc0d78361075a35742698042875b0a4c1a284b717f62964079899d23fe286a0d7c5110322117466c81af1ad10d8614980f306c23574230845d1bc10d861a28a5901e64354485894121e2247a0d7c0f30a221aec8ff8427035e17b466c8d4e80530d143c984b717f6296407683db0b6603cc288816f06c218fc31b94ab0c1608642f286011b0a35bc13283ad0196064c3ee87f1005235949f58e00805300a49f58d3d1aa64b546ab43ad930612dc1d6845d09a63b34021c043168a2a8ca738b88875b0d141d6884719b2065469d48479b9a211c6b149239d5e33646ac43ad868a12dc4ce91ff124613621b0c34506c23bec06581930fbe430411283ad07e635bc2f2829d1a1d0eb625b8bfb14b20f6c1ec899504ca0eb44d14225845608921d6cd5d08c20eb21b0c361185e35ba1b0c9a5096e2fec52c878507b61d5c1ec899504ca0a5c37c80450f82086410f8361042501166ae845d09a6110c0228e08934b045408d8dc10d76374a3e0c3451346064466c87c11ab1268e1a286c3133b010c86a891f1216539c4a746c3868a109c26c44439a3e356a169c293044206b60d68e4e81770edc00a808d0a4615ec00085110175078e2f28637194d02ee2e380b91c9602ec31f82191c86078c9b68e3683c711746df40bb81723f547ec86c30885023600080150b8e148c076851f0a4a1e143c9857b0afa15c42d983b701e6527c046899501760b4c0f147c7822a046c6748dcd289634ea0f1d49f14b21e143c3875701e605bc1ec82650512078c77d80cb1cf6031c3e3883b07f2303c6b8899d016e4fac0c98e0f05621f824cecd3d1aa635046ba41e383c608644cccd871cf5078ea4f87850f0e1d5c73d80c710761f1c1fc8c0f1ae2078c4c1c1151b551f1e15e92f320e60ff2046c75707e20bbc1e5816f23d2023205dc523076e00542bd949f0b8e03b428f8525000203cc2888995039602ec0f093651c9502ee07985250a3e0edc00a857b293e03b44ca80010b8e148c3c9851102de0f641328e4b0396527c7ea80bb0c4a1b0e9b68dbe8c4b38cc71c8e170f8a351a05dc0bb1a950d1605e8d34817334d406080b91a910b4e0f08e7a8563188423087b4802b0edc00a80b50f3e04b40b18f671d1a196c330873716d6161a13fd4030d764caa134c01d2b2506b671e8e411a922dc470c40b5816a5144a2340b5800204b4291818725fa18dc25b879f266a02d41a28637053a02b44de40b585de1acc3c8873705a642442c340ad93063d1a00ac3b700021d5c3c2879f015a005423d863f0c6e015c73f86c2815b1c4c1e78f6702de197428f808d87561be200ac79f266a1c4c3c283b700021d5c079851f0a4603b4b328995011a058ca6c8f670cba1be400a8d09283a014c05681ad2c760fe410a821f016a09fc94580671e2e3a041348f0484ff3b7c2308d391d6d06b66c8959f035a09be4c682d9130906b614e8ede816b38b43e3928a802b1d5c3c2851f0f3e1c4c04681631ece197437c94d901e603b4000852314b204b499a83b7035a05fcb1d83f9016a0bbc18d80d5002a06f410f8243005e0174229826f05621892137c2ef04dd06b63cf808d02c63d9c33080ed2cca1e1c0ac806f0995023607685230a3e1e7c99a87130f0a0edc00080f302de1db4046827f030a58ec1fc81ad019221f20d6c757096e09bc3e79269035a1aec4c141ad817a06b23e7c4b723fe4cac5bf426f8a2209bc4cc86bb0f9e4a2a4cccfd91a6a3514712427f81e600041db87850f3e1c4c28f852302de1db407689950f0e1d5c13f944710fa) (q (ReplayFast.packedGroup 6 0x19c7038e031a86369405b80f8867b00043ab833c868b04ccaac9460867b0f4406f4323800215fa176c87d096d0b4e14490fc859b016c97b411b823640ea158c6932a7d0a5e11f8d8685231214a8142138462084a147c66124110a2e32d96de84ff1c0c45e919884fb0fcc0c5426ba4d6599c92c42038d3212ca0d5c24927ed03160628a2a825f19ec37f936b26e5032e04b8a66818b28242818a18815b4b3c515400181e600042e580ad27e60e1c09792e707f25142056c0cb015a00042e5813104061e1c0d5879f01a203142114203a8a2080a121d439286a056211cc717260908ae1e08a1a84431acc1674203800204c42e580ad2405079e1f6927883c72bbc26a8af6839740bc8de41ad953e0f04504419b852251920c8c6612bfd035633e867b179d02b6000819f0b9604c43cf80ad0ae6035469480cb27a64c8206ac0010b961e7c99a80ad2c9a0bbc27e873716ca15cca6387130eae03cc06593d31ece479c0f2865d212e090c8f781bd2639032e0b48000815b00042e5879f25ce05a47b3865b0cc22daa02fcb5517aa2bfc53683dd1039011609393f301aa0e1a000c0ad0002049c3ab80f3008a148c0658de32b5e149428f80ed00be4c4a065c12708f64f6c11d863f0e2e4a7427e85710195017e2b885470f3e4cd402f81e481ab04242c340ad8002049c2918045015a11ec29280ed262615c42a2861f295502b60228001024e03b4989857301aa3a1c4bf852329721e143c3879f015a0644941819b29b205bc89080151e8d066e00080d51d0e25fc29194b90f3e01143c38785015a064458e818101da049c989852902da00546bd8d9b28921f2c79d8f2d106e2b7a0c8c12701da4c4c2b985250eae3b14336965526223432056ce8709a202b470f8b1c815b134499a812701da4c4c2928e8712fe1d5cacf8ec505de19740f18f6704fe05b405640d5808a0004093857101da4c4a022d451008902b63e780ad24d1011600080ed024e011408640b595422a7c55a8ab3148a33345514045a9b6043a017d6ad2afe315a014cb8909aa2f12001c7090e3100060798003000204cc11c838c800f006c1454001800600042aa80f30a4600bc97e806d1bc60da4292851f025a03b405a85710b8e15ec3c98191033600a40b18007067a00545798afb15fe2be47a58de70e4a14d44054007a5fa03cc6f1821f044206bc2d980070d7637b4018883f1e59001e28892fd01e6378c10f8221035e02e425b87930b6634fc8ff8b89008a05040c992050fc2001c75f404581e64bf40228fb10d6239ec6808159039645ba022c05301aa516c03793b10bd100a62e3821f0b664bf42888187010a00a415881af008a23e447b940a83374bf411b8998832312dc2fb93c50cb6198c33c87910dda064416687fd075e5aaa0c8c2372a5e0bba05ac12d005e000c0798191016a058c3cf8e8d266a1cdc8e981e68323148c001802f25fa01b48a6879e80db11ec83d405fa29a11ec6ff402f8a46000c000875701e61e1c3c285250a3e03b40c885b30ae2171c2bd81ad1fce44340f28265040605bc8f486f903724b646c493b3043208dc11d801d00be01bc22880b9005e01b411081af03361f7c3f090c10f6a01fc01584428443088400a8e4e840703cc3ab80030f0a149428f80010a4603b40c885c70af606b40f28265096e1e4c5fd910d1fce16cc3c383db0a22058c141827d051e0f2c10192cb06de19dc0dc904a84071d5c10194370df200b49ed8cf9198a00ac0d789a30f8233720d6c7930f0a1e1c3ab85e30df206e40d6816f075650dcacf83f9045617d411d863d00ee2fb46c4422b8eae1e142f186f9075604d417b84b718524f1438a41ad8eae1e142f186f9037235bc1ec827d051e54fc5f6928483231e143ab80cb0c6a0792065c7850eae178c37c81b90f3e4cd434795268177171c8e140b9868a02e2036c46108ae3cdc22a8f2880cf045408d8dd2805306bc1a284271aba13640658eb2802b019c8778bcc8007000c00a80f3279e0e1a00ac0f30002000c29181330eae0e1c844945f2b3e0fe4a5c8015052600a432e87a71ece01b4945401581e6000ca2f813327e64fd47e695af0002148ca5c838707da567c8448757002a1e4c1ec82970053149428f8358802b03cca2f813321120e1c9fa93f30f3e161c38993350eda13f41ac887d194e1f3c93480ad04fe3432001c0010aaa03cc1db80150b66171c3c9802925fa18dc0018523045602ec14982d327624d7483281ad0a4a085c1128191067a2bec57f8c01160102ee00a80290456171c2918003076e4bf42d983cb0176058c00092fd0c6e03cc288818720de1494112826b05630a747a3426b8c6e011413780ca8457000400a85c70a4612dc52c8003076e00a497e86370f2616cc079822b05260b4c0d68525068a08940c88efb075a3604135819b144a23f450d87e3083a41fa112c637044906461a28a590a220ac417681911aaa35a2176c345052629641b08ded032a3782158c3450a221aec1b0422b80060edc01492fd0c6e00543c985c70b66000407983d904ca02ec0d7822b02c6061c14e8e0f27d635d2115c16300020edc00a85c700524bf4001852301e602ec31b85b30a22061c0228525044a06bc1a280cb0d76210c47c883e819706bc1a286c3124502ee31b80858442392a01fc219042a087a001c0f30002) (ReplayFast.packedGroup 6 0x267c4dd8343132d01b68df918100d902364d58985132e42644df406d853a18dc7ad40118022148c1a640118036024409691bf011a058c008847b1a5601b431b8197048632844c2401180363ec404880ed011a004429191bf01d60bbc3e88438802350fc8df863b26a609a40ac80072cde004469840eb8036024429191bf08c20d82046c0f3003640640b385230e3e1b748df855502de0ee4046861708f618dc0cb82b107b218ec075408d82ce05bc07980910a46006c80c87390dd21bb4358943f08ae46fc11281e1011a07442d987d122ce0edc1fe422582ce05bc079801b20321ce41c380910a461bb436e943f237e0ebc14f863b07b209943e88225053a3b9c7858cf11cb90ebe1fe916706c10d3659d834c81d703ac77040918a46006c8df92ed0122065c23082ee8123006ca1f83f302ce148c80c86dd0d62115c8df845d08f60ebc69586371bfe0ac404880f307b205bc0bf806088bb006c0b38457237e1174a2385b3090e460482d81630915121e22e801b288e13a427185b308ee50fc1f981670a461ac422b91bf090e02440b087d10917061400a84bd1cba3b9c7ae8df11c2a3cfc05e8e68890f03cc291806102fe05bc1ec84618fa200547ad445d803601ca0b3c523003650fc8df943b084e059c25b931688af0484a2193ba88ab1dcc3ba86dd0f11114e23d953f0c6d107676f841d1abd018619b8ee100c239620cbc47b207d024695b8f9d012102360cb808c876f0a7c14e83b6811b46fc046943e8887074c2ff41e183c20af487483fd284649f2046c835057a0bbc9719277011910e614e8f5a858f0b1c038419788ee065a121c28b05260a3c0ec9009202e090a213d43b02f620d219bc3370d89108e23f8ce080c301846f7441d9d8639945b88ecc882b077c33b441385220f6206ec01501b910368a7829c880f53fc28743b79b42385472e90c91be10ebe23d80f90c7a08eca3443ad896e1a548c084b3090e10e21d5c1bb041d0e5e4c689ab138e43344cb42818d320a0433b436184de3b821a6d447068b148c25b4337817a4a62059c65b2f0d01e676a80790166364a006c0b300190c6e4f08bc28507288c1e08aaa84f74b346be421f930e0c6c0df82ce80f301e476a41d185de41041ec419790b2161a06ecaa317022d1484c8a1a80c304546be80611b3901ce0398f4881af0f5406f40739dc21aec7ad402b88ee13ba013c9b509aa26f200dc12d0002087c000802b004e04b4358801b01ba058c9df84c7098a01bc8b7848f20ca056200dc0010056009c09686b10eae02149df8585098e131423d801b0cc219b406b8070803741bc35893a3032e02ac3c2801d003601cc1078b6b28d613120cbc7910dd21d5c83796ab0cc601c2013c001025a087c0968001004e037407a8005028605840b1828329b61ac43ab855504f6065c0bf92fd0f2203e41a293bf0b0a1c7c99884c508e6070c33085f7002a0eb40e84197800a1ac426384cb106a00f420a949b1f8503ae056912525b61bf49c38f6c804f000401385c70afd009e01380eb00021ac40cb92b7090a131409693be832f065c9e0818481d7000409680eb043f11dc2e3858081d7536c9dd80010506087c01395e702de1ac43ab8185030e00dc052878507e60f6400280eb065a409420986f885071e4c2bf427b896e4c0424284731f9e1034262426b890a1a54259421f8002065e2e5857e822f0cb437c40bb95422a9454f800f156501e66f28efb1d3a364c08b836080cf122c03c402780ce023c01340b9832e2e6a013c067004e00042bf80bb0f2604b42c291970172005409693bf098e1ac42628585232e02142aa81d104d60eb40e192df200202a414140b980ce02ec000857f025a4efc26380470d62131433a847d0cc20584af38585232e11cc23d87930eae155491093c50bf6087c05c86e50df63ef41ed9167223209ec13583230c3a1d0c46883370fde0a0a19bc323113e57d4451861d0d3e1774313867f11521afc1508a6f14c2137452f4323866e2e5206bd59f01ad0a0e4db89b923a2271a13dcab317c22ea45cc8b5515fe58145f083bd16a902e6142827b2be202e4675426b8e4a1c8c5d2421f8eae1e4436e93c52ca202e4968406780020c8c2e383ab004e0004191802b010a04b49df85c70506019a0e8cbe117322e1c3698bcc80cf0004191812d0b0a465c23d80270f260e5c06e80f5244200540158085043e09ac09a847300ce15543c88f5f0dda1c7c1a28339038607447de950b075a2edc57f8b99170e0d345e643ad825e2f3c5d18b9309ba2e021cbc5cb02dd0d861a4800c867b0ae41794283898e59f49af828e843f1acc179828a804f009c00085e501f2009c2f185e5002a34820d7c2bd02a9009e0b1802681af26dc4d58397138902e62399564810b016c06b4067809e012c2c2402782da009a015c05500a21612013c001004e11ec1b0402786461e4c00080670e3a1a4c00286dd0b96171c2d9812d1fd203d42c293bf003e015402d845308e6465c9f985fb050602e4a0d84c7010a06bc0c987e1004e00ac16484ad281d00ae10f8d710f69009e01580270885019e000833d0e6a03e403343ab9ac212da1b0c12d0b0903e623d863d01af015c2c2406780020c8c19e8739068a1cd43c285cb0b6609941e8955d025a3fa406b858508e64f1400a8e5700ce03e49f58d7a81f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c89681cb056a0dbca10844928590bae0b1809502d20eda160c3d90826231a15dc3a706890ad639f8547030e3e6c0e5428785de0f2c20141318262429a13dd27725c6162213cc6391f4e42442c441af9496500c79140b38cfa407c3f34095804e11dc97a8485012a02cc34a827928a206bc3ce911a84f31d5413c810b856a0afc33b40b38c725da493b4095804e11dc97a80b304f6514406984d1021612f414383b901290a1e39d9045276a0aea085d451090a009c1dc8287012b042c16b8095138d0a1e22786ad099d02ce013847704f602cc97a8485058212f425f80a924ee0bbc143858885835a940c642899be239742438e14850f508437382d284f7009c23b92f5092e1e7c13d80570c7249dc9f2828725d231fc9668c9084f7009c23b92f501a60cf482280b304f633fc0cb91350871025633e80950fcd09ee0b4802708ee034c97a849719fe09ec15e94232306148c97d427b830a059413d40b3804e11dc97a84850a8a02cc3aa869507ae0bbc160815484f30f5c17741af8e261622059c02708ee049c2a285470a824bd424280b3035e0bbc0aa82790b1203cc1ec841305d6231a13cc6df0dca001419941af804e11dc97a81af28a21e6c0938039214608dc2a38545276a3edc24b8289011e09e4176941f04f502ce013847725ea12140d794510f36049c01c90a3046e151c2a293b501a620ec7db8eff05de0994047845702ee02cc2c48f8b0029115e013847725ea12142a28eff05de09e414481af28a21e6c0938039214608dc2a393b51f6e0bb4a0f816303110bb636f8d2f0bf200520d7c545004e11dc97a8485035e0bbc1768757225a1e1c16942ed835e0bbc1e582ed08050d161ec821708050bb60848eff039741541ff410b8d421a7c4f740739786324c5f44061a096572a022c4852cf9010637890c4804f009c0228d24805733944e5402782da009c093802b00e6010403040919ada2dfa020c027024e00ac0398e87008a010404880411b8502469db81270a8e150401c84b725ca148428e80e50826042c70d8b3503960f62039c045298201ca015c0271d0e0bb401580c9017a011423b9121024e16241a2804101e6058c2a080390a460d7458e8525251a308c04883d8868b4edc38984610055018602280410a464c5a013c34500c2011402080271e910d16030834510f6018422b434582da0d1222bc04500e50186022804108ee4c8c17691210056032403042ed88ee04b40b6858909fa148c076852508ae122c23686911f160bb425a953f009240bc39d96c2891711dc0968589008a010489a925f0871121e95d8da088db18dc92e8235208911863b780c9180d01163ce945108c248e43cf83d7079e01041ed85e50bc60112230c3430f3a48e41a687570e6e037a22ec6fd257d109e3508c2681cf1bdc07340ef87a203ba20bc9931659059e9038166867b08c419e44138622263a1d6c681247d079e39c81e686c7123491443618e2e17f21aec48d082d0d6635195b4849f1b64127432f8d1e1d2217ec3c723bd0776388862883af07740eb42b18dfe1b6a139c64f04e5089e38084c8843f03041ae41e18e06089a0e8c69f183904ce39d965c82371d64aec411781e6569a070c73b2e9d035e33a94ce816736846bf8cc70cc902362638363099600f4a4d4045853a0232020c04102da05a40b1832f02664a849f98045287a4fd41c3916b009a084427e83430a46149405987d301ae0d640c340d78eaa197c33982fd07b102ce01583ad082501060b681690166148c0208163068635b472c8f071afa384c672961a816702cc020887b00e502ce3cf804101ae0ac48c080b3025a038439d94c11ada03e47ad40e187aa55740708fe9025a1624236855281af1dac09694c100820d84657875501ad02ce020812d096e11cc29185888083058c23b8041294a00ac02480c903120614084854701b615042a2911d0166149405e86f906860e940f0912d07fd02f63338671099d02ce2a38fe9000a0f5408b84608083121c29180b302c6109c3cf90310a22125c0968f750a5205a402084bd1e8602a41488219017a046c76888411da501062438163084e148c059879f02d2115c81880410312117407980ed0212151c19983a5043e0742243c477294d11867f48541000a0cb469386f888bb058c0b48184822f1e6c3ab81850072036c7f48541223a045a22bc65f0ce212d2213c477294e0d0c9db43b7898e15140c243b58e6e506c0c09420875f4704a2b8552875b11dc277869525f50d8e26391e30a7d0d8639b879c869b1dac3cf434380021e72175c75b2475064634c81910969046e93491110b563af205ece5b1e123b947988f3d017a046a13dc27b1b390ac68c08473075a5942134d32d0be1090e7a28d79093a3caa112d011203632020ecc1d90471085e17582e900b9078635a94ad1a6206f416741d1831206141b183fe82cf4cdc10b830d067105667f58d4a81f32e0430c8b8281d7498c8e5952281231244a3f406d807a50ac2258e48803719ec3408a248023006c09680110b0a11cc8df80f920321b743588b6b0cc217dc2bf943f2dd2109c21c40118036406437687391f620244036801102da058407985230dba46fc0ac80eb237e18ec1da866308a6453c06141598036406437687391f62024403680f3002205848df916701d744644e289c11372) (ReplayFast.packedGroup 6 0x13dc43947fdae2a5c5c5d447ef815a4c9c94547eb9ed628ca3f4c7e115522ed457a8bb719662eca3f3cb8b07c62bba361c61d0d85076e5d581db156a2c045dc8bd717c213dc30e87510bba47ca3c4c07b0f111f8eb8a8a608f931774353923686af07cc1f186a50bba0be439587c9117a50c440c853506ad1f865548af506ee2eda374c72b0dd11f4e09a8c328f9f1ccc646404389ce010a13cc73d2c4250ac22582788f971bf4ba547c98d520f8c17c921b2e651ba639686e88f8f185c1d647c58d521d923e0c6a10ec90e065c6838117511efe57a8b8f001e2eda3daca7102062c0a3d3c0cb14d51e4616c8a608197032c53647898d020b6412382748f0f092412689fc825f188c09740ab8bba02aa249c5592eb50756334867507ea0754a9683f52a22124a3bed17b2bd507561fa81d509251dd612683e10ef91d9639585af22ad08fe19e823f2b5d1d2693b8fb68317062c92c81888e830544475471d8b5e313238acb79001e2bba378c6fd0e851ba63908b1a8dcf1c1c37e8b5e82071cf408146e18e46181634f861d2bea18140f4843f0e81040e96181028dbf0f7c57a40b981722f8236dc11315f107560ea951084ff0bec13f46d98d5e082430a46c591261c0c33d86232dda21aa1a9c2f906a51b0eb5b9553075914aeaf5833f0a5513e62ef84f9219519ceaa986bc8a0314048fe46718e06561a24ac6232335124e24a849308820092336c3db2a8d199e78a8ddd0a5e3c6a332c1030dc1197630e915c8ca30f84b878ad48c8f1c2489140eba97a03aa31dc73305fe432a31ac2f9250118a69348bc0804f0f8401388c48c4f428447387e68c4b39bc8364621969a2f1c1f08a64860300545e5830117b5182e2f6860a8c3f271c4dc89bb136a27344cb460b97ce15945f7460388ae2e6a2fec985138e0f044cb45fba272094464c406784ba019a2fac67d17f117b62ae855717d517a64cb89c7077a26aa2ddc8ef112623c4875862322e61bdcbbc45b78c4645ca2d2c7072e45110e34984428b3b10f421d805b28250d6e38482fb0d9d02fe05f835a83bf4ee40ef94d68b0f3b7476c85b71c5916066bc8d770b6e352a2bac7bf249115b637585268a8b22fc27f45418d6a44e202ac0552685149600293468a4314842b2855714fd148653c855d14e90ce619c93310dee25142d2451f8cee50a453e41fb84b207ea28ec663059d143e37f874489b31a847d2859c89a7176c3a982fb2ae63e02264c3832b7512fe2d68fdc895f055c84244ad944a108450d448b8d2e11b2243c7530ad911862308b8d0aca2ea223bcaa9227e2a8a236c79d0ee911862ae85571731115e50e83bf168d0e6e1cd90ca8893115c22485b70b723d0222bce511caa16d472544499e8a16ec7a744399cb23d442db8f58883f03643e4441395520f04510440d8bb619ec7da43b781e62aa21d4cbc3192603cc5c843a7978a2d341de8aaa811b1cdc00286b101190e961998bda86e32bdc2818b4c86d32f6c57e837715610d364cf8f2513550d168708b4b15ea07345db434398a62dbc0e68b268667107c5cb42bb8b560aea18dc10905db0fd41b442eb91de0b064088650857b4d047c29270857713d48fd42b9819a0dc215bcf3d1eba180c75441fb83f60b3a15acb530a062bf214bc73f2d110a265cb8bcb08422e12143d0a1291509ee01b8dba84f3082c012423d89ea434211cc3ef05dd080e23f8a7283970f7c57e41af8b563d620cbc3f32ced04c69a08a2081f31d943238762818f42345c140ab8e9e1ca48bb908c814f409c441409589ea3df43968afc805b2d4c1f08a6a804f3e14410401d803a1974013802d12f209e41a18ff4805b0074336865d012a00b420c84af2d9a178c2f2879b1a2203e4a724095804e034c23b801d005a106432e816d25f5024689e876e80df4ffc5e3401d804e00741eb82ef012202a4098806f0686025467289bc8123007403783430e261dbc330865b012a132a037c01d004e0f5c13c402ba8ce4b4ca6e401d805651443cd8027039604c404a823d0ae615d40798197006e031c6c3883b046e007403794af056e085c1ec8145075207047d08060803b009c2ba8573026251443cd81971b0e08dc14b925f018e20ec01b80f3211200741b48091014e085c1ec88c704be104c18c8fa0812304c417783cb047206ba00ec027026251443cd8197006e03cc2ba85730a8a007410b82c0803b009c2ba8573026251443cd81971b0e08dc14b80c705de4fec05582390406007421b8ce50121065e0138529098e1514227819704f6058c144427b99ca0c6a11ec02b28a21e6c01381cb026202546728a828057009c0e58131012a14a401585730aea03cc3cf912d050e1ad415e82b9098e132c822803d0a8a150c3308671032e0d1415d83a505121474206402b83960254013802b0f361e1c11e90e9057a508a11ec095039600ac3cd87370eae0d3411e80de8057009c09883b90a5244b414386b5057a4ef426584c7135e11f42a28ce51b3a37bc72c802b139e27644f292bb0cfe3382101c485040508f6002879b0f0e1d5c04641cb82c6009c17580a9018e0bcc118904505de0f2c11f8095039651443cf823d03b205a413d40f9a806135407c427b830e04240d7cce5035d08f601382eb015209ea0e5c02705d602a406382f3047a08c49719277014a00dc0c0817b0b12)) (q (ReplayFast.packedGroup 6 0x1c0c2b88bad0e4a15543a1849d1391184e34786170c3a40342fb861317b1127638986450f262e2c0798ab705f647ac51783bb04921d4c5f187030ae22eb439285cb0b8e232c464882726820e841ed8135288206245dd92b709ee1eec2918d0b18f2127467d49d593aa27ca54bc72b21f616bc27b900295271cf4a1546459f621c4c3b983cf276e47ac2b88cf7002219145a28b4b169225f45ac46458ae21c4c8f593b70ee60f3c67b80110ede19e432291330ea62a5c5f18a2b15662e1c5d48bb7179a1a8412482fb08fe1cac27b85db15252a5e2b8871323d64edc3b983cf19ee00443228a97154e2adc551897d15512a5e2b8871323d61dcc1e78cf70022140c3a9876f0cf2198c1dc91330aaa33e45d88bd117462be439086a1193a13dcb8a87a714fa23c44df8a97179133e62b8871323d64edc3b983cf19ee004467c8a1b144228bc4be8a1e99f315c438991eb0ee60f3c67b862305f60ee404d4cf78ee60ee45ed87d916a65c045148bb5174e0bec38187530bb6072427b872519e31eec8814a979146589254ac1c9025d2a4e386935683bb070c0ee4a919f12438c24a498f931e45e454a8623152d263e549898f152133a6335866326664f0c8a04cc99992297a672c6fd2711276e5a583bf144108161028b588f8b29ac5a98ba7170a2e5c5da8bdf07c21f12312c103015218924eac9d50b5e276a66ed34116b133665c591b117a104ae002812a99af0c8c5ea4cd58282582a104c2ff22290186284820900c11b7e36f8b4a999f1efc5a547e98fd21efc91a8b4a99932954524800f14d9331e1f08a62998b27c45d34cbd98da2d22659c0a9026a0f6c0c44071889e471485a84c70cc2014403849178d5a47149bb844f122e14248254caf8e4e499a653cff310f223cc5094ca18d4222ea119c6170c3a08ca332c48d0cc91c5638a8b44993319fc3468a28990b4044b4a8a6a8e2b1c545c34c7389fa591262cc9c1133e07cc4c64c57ad2222ba2f1c5e321cd30f62f19640882b178c20a453f8bc614fa0a8c5e302a10d9e2f18366985f178cadb45258bc614920cdc5e30335042e2f1810a8573178c15c40418bc60102140c5e305010b1e2f182c685a7178c1694c298bc64c32613c5e32251275e2f189d69847178c7e940df8bc6037a60ec5e322b1303e2f191ee8957178c2554c0b8bc6308a5fdc5e318792fe62f1904280ef178c03b4bef8bc659e25f5c5e325d12fa62f1942897cf178ca3944c38bc6130a072c5e301c92dc62f1903296d7178c98746f98bc645d2038c5e300e119de2f186768acf178c37c433f83e63a5210ec6170c46044c5a740c1912619f4383869f2b0a46cc60095eb0c3a494410e80330ace1af419f80c106e52d9635080b296bf5b9c8d942af85b20aba363c6c72e952cee53183e315e92cd65f08b010a062d5a53cca79136d2cb6384870515592af6384870515792c6e600852d15a92a3e37e974b11c2224c47188a30cfa30048d981d12b0a57ac019821d09ae2a3a3bec77d15a914ae37e974b11c2224c3a6869f0c3a14ac8d94adf8d564e8a56ac72315052a3e08f894495071a7cb8c4a7d8bba187413f49b3a5c22d424bdc033236625ea3c8c791143d26a64d983df135129e64e28559137108fe029823e89b316bc26c435b877a0d6a53ac5ad22551dd6354877483ef1aa40fb4a738aaa161a269c70d09a5018613d80608da31e4c5ef40af815e47c214bc109052d039e37580e68d9b404c83b86c708fe1b449a78594883b0a4c20e424f8d9a093a197c703065d0bf600282fc82331c9c08c464d8c9a5a6a469c70d21711936326924480db1bb403647ed8d161fb22f2c70b11a5178e2f285e30c6e34842f185e50601296602d92968cdf0efc3374a4b924224341de89508a3f013c02484ee8337066c28f4a33938a46ac4db49fd84de270a4f7c997138a0ddc4cf49eb8aae2c6a2a1cbdb24de150a4f3c2350755279600e801093c71cfc1b749e18e424d543a349df8d2a56524eccbdb09322cf24e7c9cd21c1260e4c18aa290ff2f8455a837716011f364ca90e10b563dd43f045b18b621f3443f4941935a2504589454f8a9e0e0c29349959786265455549cd8e421cb457f49a38e421cb44d149cb815a2f6a4d7c46321b926b636e86e30a99269e27090470e525a124d2ca4918b229b24d1c72916651b4e5808aef15e21b4c57c45439926302a29fc5430a7d25e62da8e2a850b1cfc4bc41c1850a0cf40e0441b8bca106a41dc25520560704971927710752676384972292f304249489006924725e4491499984a6447a4cac37715ed263e30e8623151d261e5aa837715c5260e5c3837715dd251623187b69283483458a492384aa1a5c145828f0ced10569a6823b0d22105248ec46b2949242e3cf943e8f9b1f34a2448fd83921a1c13b48eb809a012c1c68fd0918f409c73942eb8e1a0baa2a2c1570a890a1e0e195d483ef0f8414381f689ff04d423e84fe917f339c95447e98fd2298a0a8cbed29b61ac43ab848f0cee095c12988eb26b2054243ec4f70b52443a43dc5a90fc121ce381891c908f1d3c35482472071210e39086fd19092106a3888ee907f3af45da483787d6551a146c4331f160a3414842698cf609a226cc4f709b120d65c29717170d20865528b9906ee2bc23f3c7e714b91ff6b8b87fd176d206616c8a5e9017) (q (ReplayFast.packedGroup 6 0x588c554455389ea531427fd1d911c102d62a992f1155213fc27e8aa7016a2adc2d780db156a19ce8988ab28aa72a8c27f84fd154e02d406d81a10f2e456a27fc0db156a068427f8ab70aa62acc558867d0002174426880b5154e59344678a45153e19449bb8aae8ca31a8c30e86732d6d02d69788aa909ee06842a98ab10002174426880db156a2acc37e94db09c62a7c5519137186614ac4718135155e213497e881f07e60fec03d92d70169154e0d08fbb26c6004455844ff95662ac406d8ab50dfa1c843bc92f11552068433e86a10f2e13fc47788ed0aa6224c3d48623226e2ab48f68aa28aa723c447788a311261af47fd874289ff0684b8a9363154d036e0d0855304e64cd45588a030d021cc455b874f0d422acc2e884d101b64f4c80284ff07722a8455782492e6e177430e8a9f2f1e541c45888af154e0e247b4847d2e2a405c55440db8aa609cc0d085d115662ac427180da89ff2acc2a98ab104e61cc455b86a1266a280c34093d3200a0ee45509737153e040c5228c750ca21dd427f8aa88e631e4c7dd45538eba2a942a987932422336c41a8455237e510c5568aa9148a0ee467d8aaf153e176c385875109ea2a843988c0505fe3eca2a9d62315522adc552875d03422ac468286dd0dc61c445598aad0c4621b45538a8119f61dac05d85d30baa14e408488230aa60f6c25e90de9a134ee4aeb4d05956647ac5588aa9156e2a943ae890d1a0a2ab4540862319f621b455080bb154e201463a4d05956647ac55b868f27a6401455080bb18ea55c41fa810303be02a435a954b2a6252b416a4c7587722ac45018681148a0bbc328877505b245c206dcaa31f621c4c1398aa91a062adc4be8c75154e134427e918d0ba20e0c09484c70a96152406d81771fbd340e13987130f26340692185d298eb2a8c350897d154e2ab48c6841918e92a066808aad154a2adc3908d031552265c0d095c3154655bcb1384191501340e390974115465d6c2ac96fe9a031e4c22a4cfb879e0f1c55a4cf98d5a411433b903d075533de396933e99b307a40f9904518c531e65ce8cd917752a5629a852d1bd129f60728fe493e744b400885d288d711ac4bf49458072444a492c47f0d6e091489348df89fa1c4c60748c3a30e230a463c4cf24c2131245fd1671ef23dea452c3bb193922261bf8944908f4e3c1f986ed079e54ea1ffc189030a04241ff48358f264bb22ddcb7b0b7616bc3f1c7e3136916ee5c285bb16f62e1c2ac872b106a31344778b81112640149e992a729be3fe45a283b91546185c4448027201a0f6c52e81df13691f8eb118b7c8b7716ec5bd872b0ef22e1c5bc87130fc62dfcb5385ad07720f541e78aa3168a1c0c17d8027136a297442381031705211e05584f109ee3fc23f1c5bb0fc65a644da47e396f22e140798aa3170e4cd450d8b452dca0f6c1f08a5d136a19145c093d303421c760b195288c8b0bec1dd8623013516ee5bd872b0ef22e1c4928aef0a062d1446f8b7d0b5e16ec5bc8559170a4014312cc4d170116ee3bc8b870a062d141e78713266a3d9c9e98a1b0cf22e045c288350b7653ac55146138aae02fa13cd621007a09e20efc1df277208dcb5045f78dfa1c84b4645cb8e4215f62db93cc8af716ac463452389fa159a251d28f217d127635489e0865f1c8c53e42e58bb6188c45240bf90f21eac43393d90b8216f405f9078854f0a9c17294dc84e715ec2b886450b8e1e4c24e827317b61c8419793d3200a0ee43ec8b53056a3274535862513850cbe24e82730e2615c45d391eb145219143c985552cca2ed419780f315610cbe27b8bdb17961bfc34385db0e421d3c1978b53056a0bec1dd92c904fe00b430b92e106010cbe2d783cf29b22e1423f884714d649944e14273893a1c4c8f585710aaa0cbcb3282731442287c515871d144909ce19796650e2647ac00d80f3093a1d3c2b884a315662ea45e68bb70e56176c0e4971509ee16bc47888ef15321fec45187cf16aa2bfc1e7965b29b229b45c38273108d128e322832f2cca03cc24e874f0f2615c42aa87210a4615f41c384a30b962ab45d18bb10e060ddc43982f909ee16bc45f45cb8e42313409781c9154e16bc554457d8e4203cc2be8c4d025e07244289699154115f65a79699137d148e24e8721065e03cc32287930aaa140c251861311de224c9b98aad2dca1c0c3a18617002a4b841f087a689472be454a8a9e865f127435080f30c8a1e4c2e5871323d615f42b8855527a640141dc84a3139e031429185f70d4203cc5508b4915c6261c38182f9065e278447797151f621b7a2fbc503153e5b941ed931b069a02a40c5452396aa5cdc57f44a3a7a60ee480280f3093a19142e3857b0ae2128c5598ba916aa0bec39592c714da18944e244a38c8a171c8a3868f200a1c4c25186170a4617da251c49d0e4203cc32287930b8e1c4c8f5857b0ae215543f18aa114321c0c3a188d11192228c7b483ad09465c5a3f1c49d0e421a84079871323d6155430988f111de224c3a186c90e062a8c5018c99049248dc1944613893a1c8432287930b8e15ec2b890112e2e0f84251cfb110a218943f18a62893b19143c985c70e2647ac2b8855517be28bc5d68be321c203cc3928ab70e06128c3a188d121d612545e89005228e12745ac44a397be184c251449d8c8a1e4c0798ab717c6) (ReplayFast.packedGroup 6 0xbfc358873525fa58ec1ed81bd025629b45c3824d19762acc0798b990e0e3bbca62975d1456238c46d83b903ae21341ac8fad05ae226414992df026a01ec19c85d109a2579c40f8bb686732ce400841bda4620044b13412b822e1c9c39a963b0cfa536c0d08003072a04ac00885d1037a33245308fb101e6298c5228387134a13dc6718646837b13a42688727001e1cd4b1d92fd0cfa536c35887570d4632ec06d800501e62de466683b908ae075c5b881bd0c2225fc089833d2dee2e4c14986bd010e22cc0368938837b33341dc86a309a21c9c37e867d0c2e1d2435e8293116622c403d8893104e212c40f874511321efc1ba8135067104ae00787352c760e54a6d96c10fea411492f96b114be333c5bc9337046a06f465d8ccd00160ee409541178066000c3a994db0d621d5c5808af7121e2bfc488867d0dfa109439b964d28a25b0452483db15ea539c54f80f315e213d4ba588e311c2228c0608afb2462411492f81ef0c2e279c50481170da51096a6d8aff0cfa2bdc3a986b100222bcc39281a10ba2589c2688aef084a0fec97e845d83da2bea212d4db15fe19f452486a308ba2bec97e83db29ce2a7c00280f315e210948b686170db511760e88afe80bf536c57b81a113e500ce00194db0b66242c3cf83fb237e44b402f8b0114922bfc0198afa80bf16cc3cf912d002246fc48583fb29b6017c5378be117562f5c0f9861d0aba3a84b8e8f5480bf16cc3cf912d12160fec1ed8003072a536c33e91bf00be259c5ea832312ee03cc557405f80be2ea48f28a6080bf19f417f8011237e14ac5368cbb03e62acc1d8845d060218dc02f874b0a5e3d5222ed22123ee185cb8e8ffd00be3aa429a8e9a8763272c10ec2ef1dc1000e1ca94db000616cc3cf91bf225a2d5c5718b5516a214ac5a440038722000c1ca821d01e62d1a10ec39516aa0ec45a887352c76295435194db15c61c9c5a680050a220874212c6fd0cfa0684ba588e311c2228c449927e87630e54a6d8ae30e4e19f43a686b123ca29541fd81ec87230e545ab4003872a2d5c1ca839116a246fc3cf94db072a4bf41ed8ae301b62d54384835311c2000c86d92b5226e2d121c8c39529b61ac41d890312c9a5b043cf8b4b15c62d54550861d0dfa1a7c3a6837724a60e44a9c84f50ae2295a1d8d4db15c6004434f8b550c3a2a841c8c67d0faa234445186bd09a22c145a64373877a23a20f6c605113a22cc05481ed2b0a091459441ed8bba1a7c30e8605113622741c488b308fa0e42019c61d0d4619f437e91b32e9611746008033054a07b447082dd0aba15aca73889312260dccaf5418d85fe0f7412686a32e4e1874b5b81f3026a207445080f70f5a5a040c64395a71e1bb41f98395028205a41d8439587e61ac4b3594db02824eec0c34329954e2bcc1bb8ba883471c3cb0c40b7ac4617a203fc00b155202dc55a88dd154201fca9a8ab10bd2036c7c683a70a0a175c553407f80fe002c554890d2a1501fe558800b15521d6455a92b904a601fc5538505238e481405b88dd226e238c875848f0d62068c6758aaf155a4fb498f40b780160ca203fd2b904a601fc1d38ab100162aa455a8fb10cfa1d6446e8aa5262a238442d848f0d622ba433b8ceb0d324fb203fc00b15521d6455a890d2572542c1298ab31f62123c7c786b1256a2a946758aa7240a0e54556400b8bd201fc06d83a71542002c55396cd156a54d42d580db0b0501fe55a807f074e2a8446e8aa509ea02dca9a85691efa27d45538729153e038455740b7954a2ad446e807f074e2ac4ba588e110b602dc8968c25154d02de03f879e8017002c1d3807f81b617a2005cab5257216a403f8aad0e0a44bc5518699011e4b74268800a80ff4ae455a85a9118219cc902400b8b52162c51c855f0aae2a9446788850b8601fc2ad870500162ab203fc5a90b1628e42ab8aa5119e22142e1818f0abe1554132912f154615d4047858080172a942d484f70b1609942f588c1240a11dc3448fab10ee3f8c05b884d0fbe5274860883900fe002c21248c1811e2302467d0350f5211dc8e7808f119d28e65fa85bd1546221404787a91eca473c55288cf955a23062198290915713d423f919c9047334c91b476b905623c45f945958b5621dc4788ad10b291afe4158829113e224c51c454f8772236221bd4d927a610da1b3c4fd0e261d5439b80910002153458e836728a108b65e68aad06ee2be2114c229045a1afa2a3cbe91181106e1e7948c861b13f42a74111908a411492f8993061a462a083ca7d0a8e0442070d05d0835022639f909b041a3d84357951904ba1134070942d020e49b2033c08900cd19a623f84d888471a2421140e381c647e22b6c6dd0ad917ee8928ee089d72fac1794099a8fa026215fc25f26350a3e149828b051e17ea11bc5ab16b1051659d8bba81af15542e940d397f219a41e580d7276246f483182bf07960954455823701a60bca06bc10b09d6035a085c319028a459a06bc3cb01ae418c34c875b0ed63dec08585528ed7418c3ad8beb028a154e93b80f489d709541e5808f220e4b021fcc24705b20d6206dc0db07f21e5c0d085d50ba61dac2aa80db156a02d446e8aa509c6154c55143f99562036c55a80b511ba2a943a6890915660fe427592fd15522abc27a974b11c6238445180c087f30fcc1fc80ba8ed7)))) (q (q (ReplayFast.packedGroup 6 0x1a543ab84850cee536c351923305b257340eb807b03362fa413181bb03c60ddc3818ccb26c2185c308900d1791078e05d8aa129b20ee43d741d785b21a8c3408245092e4c0426886c1115e1ffc15792cd1abd06dea0d83db00fe58ec358905102a200644fc8a19001e2874a6c83b921863014513882906a657345014151945601fc0eb963b1396506c1ed86b120a2054434a8757090a19dc122868117aa2d54536835910564d040db41d782a21cd45ea41b7ab9a2aca0a8ca2b00fe573455988472c4600645db8b55077606dc1fd8150836f573455986b10eae50fca28879300222ea45e185a909ee234c5e6811702ab11847a7415194da272c2cc406b80fe1a54242964d015205547fe84b480330064035807f2c761cd438f86dd07f6536c3589623108e47ac0a88aed15ca281c3a881b682a301ac03f815100325934b1d87350e3e0feca6d86b115fe1d4cb1181b7141a283c50a855d19e613dc505832f2b9a28020dbc68108b9054600c806b00fe20d4b1d87350e3e0feca6d86b1108e2b9c5e18c87164a1d4c99a81ed0d02284202fc55d0b5244fc43a905f10ca220cb0892ae8033536c57e807f29b6017c3c98af700fe017c3c981510032536c3588aff14922bbc54f81e30e061a8c33f962315ea1d4423f8cf315e65144b3583db15c609341728af90e22194c415885d2682282499a8af10aca13d419685152d621064221405f82a2536c896801100be2bfc579962305e50546035801900fe536c0798acd254e1e4c643809f95fe2bbc578964715f1007e2dc89788033027c0358011003e006403f94db2b7e1cc4643815105de211c0db41bf82823e5a0a8c16723d60f5c0478ffd0dba2ffca0d817b00eb05fc0b7406ba9b62bf200fd4db15fa007c03f93b70d2a4ce4a6c8fb10032027ca6d86b10eae329499a811715c62bcc57d8af514122a7c57c84f711a5007eae6807e80331ac403f86950eae121433b94db25fa2fb41f9801f00ea4cd4131801900d654dc25a84d108660a0203ac07f0d62137c97e81d70e6a536c00f94d3237e1e4c04f869500ea05440df823f15e106fe64381bf15e616a457a41bf837e321c2bf843f1db62bfc5798af115ea4abc380853710aa221c4648adc837f321c2bf8b1f1632150cb064075a9b601fc97e83f3237e1e4c04f801f0d621a543ab84850cee0bbc1318075274a2bf4643857f036f3324579846115ea28242d482d91db5007e03f91bf0f261cd404f86b10d2a1d5c242867729b6007c0dd81b7037e184430a826b059a1c442b395bf080d0b36ae495cd01e909ae23794d91f1618fcae482cd021e09ac0b2816b030a12f42248af684d71a54242826b096a1344140c4190671027e358807f0d2a1d5c242867729b6354403f912d0f2604ac358966b0e6e1a5424294db0eae027c5f4836329b213f438989f7050206542f14363ab9a2bfca768ae3153e2bc48d58af115fa0cb63a98afb15ea13d4197409f80fe44b43c9832d013e321a196c07f225a1e4c095945107b61ac4b3587370d2a1d5c2428677048a536ca6c84fd11be1c4c25a8433065a00745758bdb16622cbcb4386ff22f21afc3538a4c865b309c1968e7486732bf457f8a4919562be204fc07f225a1e4c09586b12cd61cdca76848529b61d5c57e8ae315fe332457d8af115ea1d4c2ee87230c3a46ac37984f504fe23444658a9f114656cc00283ad05ee282404f856685e70e1c2ae8f0110f63d4a148d5a323ed095e3ae807e847f46ac4f58bc280ff01fc001839503b7536c1d2407f80060e54a6d8b5315fa2f7417f807f17963ec45da81db174e1ccc27b9154845f4ad45c241db847e1fd4117407f847e46fc00181db17ba536c1ca902916a62bf453583dd05fe1e7c5a98bdd22922e1434480f300fd08fe1ca800316a6536c0ed8a6b17ba2f4c0798afd15620da41b941dba5da59340ed879e8433058c0c340b5890a02d208bc48501e6230408b41db8342536c05493bb2691075e11f82f2837b1c0c37f80f315ad065600294a10acd059e0478290825700dc01e827b17fe147a08bd135082a3e2a05ac6990ced027e34c867704ae266203fd4e700fe5daa046c249077e189c1ce40338e6621f2001c003072a00cc08b82ff011a242c5e28c8717860f6c1fd867d0dfa2994bb580f3074d023608b81a1011a00e401b8bed128e25444a5827b269219f42688651120902360d0811700061d4c1ca94db13e602345f080b91f62000407980b517721744b13838710fe13445c4867f08fe027c39a92fd2c760f6c53783530d4609346718658813f536c1ca80b91f622f840ed8bd72c9a1944537408da9b606844f981170066000c1ca86b10eae19f40958167002215e42e380010aee5934a288363199232ec06d8005011a0604052809f2942017429f8c0f0432450484f91c12a82114c1808ded1cae3d1c0ca8f2c82cf04ac33e94db0342045c00183950ba2589c268833902ce06f41e880db197629b452e81d114d106f61ec80f303ad059e33e816703ae03cc05a8cbb037a29b20ebc67d19920f7421281d71731109617f800f1dde28aa19cc1a129b60fecb2693bb2dc5059e33e8167001e06f40ebca5f0ca22e520dec0f3016a0e1c1de83771dd1059e5c38bd50cfa29b41268cbf156603cc0b38b9929fa5314a8588e30f922eda095c67d29b606844f98003022e) (q (ReplayFast.packedGroup 6 0x264c07085090af2010a00fd25f208a08d44a2810109ce245a00cc2ef22223b82000c01f0002536c03f80192b9a0da200cc395003e01fc34a802126723ec435894db000200fc5ed8485003257341c3804116a62f045da87d9174e1d4c0294041ac9a010446f40538aba16a427b887319ce42ea010c02100fd00fe03f801f29b2008600094db007d007e12b801f0722007c000884716a5007e00f838f0002536c7d883a4803f1d4c1c7801f00020064a6d875700fe0084a28964d07b62e145da8a6b074a32643c3847f0e26237c27e880102222f4a010c07f00020084054883517822ed45c28ba700be2f6a010c07f003e00045c28bb50ea6000400c847f14d62e9c64c878705de0f744008bd3237e1e4c5e085a91db9007e00094db0d6201fc00f878f225a4bb41f98ba7074a3ec441f80211a0618a2010c5a91eb1007e03f82d70002536c3c98021003e00fe42383a480430fec0548dc514b25be200fc02100fe3ec43c9800117b6536c35887eb0c5220fc5d3913f0b52157443a905f10ca220c95785c10b7a10fc0c784d1098a198400f402180fe1c4c3c9812b0002536c35887572c9a1cdcb3584fd11be0444010854928420ed42b98105098e133c82584ef293606e41c58d2b06d240341808f048043000403f964d0f2618a43ab88df0d6259ac38984fd02221cdc16b94db088e008448e84b9097a44842778053071634ac10a803f05ae0cdc389805501e60da46b38e8b1b1e3ba413682a680ab1db41ea85e2804301fca28802102f630fc0b48f66804301fca28800129b6007c3b68c3f256e01d200fc4a9070e0da471b8f030b723bea000c01929b61ac43ab807f0042015489694512c9a1cdcb35806b003e01e438984fd11be000407985490a9a149c7c883830d1e19dc0bc84b9089101e60568cc905b228640078a1c803f01ac03f80552c9a0bbc896879300421ac43ab8079256e0274066801f105e52b415c84c6803f4adc223844f224230fc00f89d6819b00042c3401f9a56515c7d38c35003d027695b819f13ae30fc48e8c06803f0c0400f407980d601fc02a912d0f2604acb2682ef0e6e514401080790dee027400090b70b0d027604e819f02f605e42a6920d2b5501e6035807f00aa5934177945107b644b43c986b12cd6008446f8079013a06740cf817b02f22504066941d123a152a066cc3f098e12a4aa580dd1da902762c3920d1f4e0074a0e816f025a05fc733407980fe44b43c9964d28a2536cb589045089e497c5ad933703fe566cb25919324ba11e42c3817b098d01ae03f8055225a1e4cb2682ef29b618a43c98bc319262e440798387036d0156358805500f24ef461f807f00d64bf41fd82ef237e1e4c008802129b612a404e85e71db23b542da8edc813b0e1c0dd407980aa01fc03592fd07f60bbc8df879300220084a6d92b702f606040bf84491e7218a40b783d5070e265475c8eb31d6a37044d78dfc80ab01fc03591bf0f26008403c80c9022e1d5c03f802100d646fc3c98079013a015406894db0e6a21643888c29030a033497e83fb05de00442c380ad0f2215740a1883f19e6365a08bc02100d601fc8df879300f20344a6d87350eae216404e80550e2230a40c2868f190e058c7b3409d80fe536c010806b237e1e4c03c80cd01a2014c97e83fb05de1cd400886b10eae18444bf9337075612e4306900d0eda132404e862908390276177962303c6161a03cc4ef25fe11aa035c02100fe536c358806b07f602a441a80792126027203cc0a907f65be4a598e7a80d70044010807f0032536c3589623108e1cc403c806b022e132c0c5844902f6506c2b68150831701fc0088731190e03cc0eb41178d62008403f80110e6201e4035884705de0064a6d8117190e3ce43148bc301e64eec1c389951d723ad47578dc108be066a08bc0112c46078c17780111db21ac4010807f00221cc403c806b108e588c177801929b629cc48e84cf02f6506c2b681170c1501e603f80110e62211cb1180210032536c35887570ef2198433a8491095201e415c84b910b212ec10c818d2836062c36e86eb033e45a4293815084330e1c1778629132a3ae475a8d8d1ab23ac429685b0831b0bbc0c681e3815a1e4441f855d2c1906361c38ed914e605e4a52805b042a371c75b83491d0901e603f94db09520e1c008884705de00840c683db03ae11240bd81791cf6131c02d8469186a085403c80dd89aa03720ebc07f29b60e1c008873103770bbc31481b7932a3ada0cdc52f21ba308453d972716c5063603f94db28361b740c6877682a31c5408bc4d50cfe045c66486510645045e17780111396045c5438a7f0a424aaa08bc9cb09aa19fc35186c1116240d43f4913f070101ae7fe88c6803f3b5c00f8ee2804301fc34a81170dba1ddc3b787850e6e1cd4008815103361214a6d81b701522624035802102ca1f5a0dbc07f29b6211c664419b8dba12142b6850108662624065418da77605a410c4151803201fc0a881170e6a066c0c683dd108e28643618b5083371b743c2911a831b536c00c807f0d62054408b829f0d2a1d5c24286770e6a07ac39b80110dba53e40cd8847169a06345df419b853e0bbc763829f0f220b642ae833f144d045e03f963b0d624144a6d87570336032c08b8cc8833706dc340807f2c760bbca0d83db0d62414400c81510e4e) (ReplayFast.packedGroup 6 0x45600487408223002425741078012085a075c00901d503be00481a681cb002427340dd8012308a06cc0090de903460048d14819b002460540ad80122012053c00901dd0286004842a813b0024a1640998012133203cc00916b901ae00482fc80cb0024afb405f801257ca02ec00902350156004950a809f00249d5404d80124f42025c009239101260049284807f002488f403d8012412a01dc009205d009600480248073002402e4037890a1ac43ab91351f160a3419a8414802f1bf433e875f11c2224c47188a3113e177434f861d2366300439195852bd6005c11486bd023e11f4a5d88a90fe20a840d881f4802f1a7c30e8a8326fa1af2009c67b1285003605385bc80130034498803704f600fc0098d9d001a16cc004803d0072152c2e48e131cb24d2c6f740138b8e2512006c0170096004c01d800d01e900ee01d805f002e254449589f1126d00ee00495e6802f005c01f800900be00ec1c78951129219f4350809d01e62434525863100922444498873f0ae20152024c72b234e0f6c9c988fa8077005c02f87790096012401d8037009a1e5c4a8894b12921bf433e87210d4203cc1c6890d009e0bd40568ee1234e4b141ed82ca809f017c3508921001209ec26891671ef60c441ed8911279a0ddc4789579006e367401d80391c0a3754747806500f1005e01f800904e6005c49080f3007e4cd40048273002e034447583db00be252c48688ff2dca252200bc713002e013c1e7948d086e341a01fc0a1013201ac13d8049009e13bc01f94d881430284066805e80d724ac004809900be0284488872d127a01ac48682f90e9e1c3c15d95e7126d028647d80a1128e0264035893d001200dc01c818504f6028402f8049009e23ac27781750ef200f401d804d009e1e7431e89370b560ada04cc09912a1028601e803b0d5a530a04cc00900be1de43cc80371b3a01340258099071a00f401d803911f6252c48687210dfa0284488863106ee38146ea8e8f1df201941a780d9255a04ec43985310fb50286486804d00960e3401d803911d60bb41ed83eb120a4334490409980be026407280a101ba23ec4a583f50e421bf4482969511da1ea4ba5894881bb017c04c8309007600e44ba898101ba12ac4f1873f12e20dd408389a123ae13f44ad40dd84f6017c3bc8799130225d4025944501ba2592083c04b009e03cc2c440dd94ea017a050c0e500be1de404c8799061209ec025910b0e3e1cfca228f1f01ba0282072c09906120f6c4a8910b0e3e1cfc06ec00900be09ec2688037007224f447d894b1262060c37e855d0b5a063c8dc85be819b033448840998132034602f8911124203360e6894a813300f40049163006e52b203cc41f294501ae13d95cd0a3d003661684a88013056c47d81411242050c09a954d07b6017c006806b0012033449b40098b6601ac02f87790f2e0022035d0a111ea017c13d803d0072026403585c70a96034403c8961279a258a068c96f279a25b2035c06b0ba5026685088f500be02644b4904712d60344509896c81a300ec2d6904512b9026685088f5007629dc04c85ab12be411482389728133428447a882d10f2165a006d54d07b6017c13d8049007600dc01c804d009e24dc04c80cd0eaa034406e8ea31bd6366472a8115001a3b7427784eb05e9037602f85ab1279034602f872d039a0bfc1d186570a7616ac5e140cd87b6034406681cd1301034649e8a9b0b56222a066c3db12ea246c60685ab07ea122448340998b660334004c05f006e00e46ce8e591bde02c408a81930fba431c04c800880d709cc0358c2d0edd033602f827b007a00e42e3854b126201e639588b680bf255c02f827b006e00e409585cd00f24d2447d407980be01e413d812b007217345f6803711f61ac4b3380d080f301e409540ad878223fa03cc05f04f600dc01c85cd04fa23ea02fc0ad12ae0134066807900be2fb401e803b0072013c4828947129224440f9912d0c7a4a2449880111d322a54753407987e201e2066c0cd01ba0ee407283d905c62fb401d803712a2251c4a489211222243434f8cbf120a1accb7a82d70cba252a06ec0dd01cb0b8c490891101e624ac007894a81bb0b8c06e8fcb019a292c026804b070a00e40728919122a004433340e5807600e46ee8e9106923baa06ecbed006e00e40d092ed01a3061409a8921128e2524482891125125c92066cc090092013417a8c09007a00ec01b943f295a0b8c000845504424542035c04b009e01aa05ec685115502b60958956814325d44b2855d130102763838709125603cc486405f8e720fb402f407988822a345f7407583421752035cc130b09017e188910a80ab13f48eb4053ae2e1c84251404388fe0d5201fc3cf1241008601f925f08f6411411a873b0d5a58040218959024e017401084c72a2e028420b402180862564093925f29821cec356960108f6411411a805d004213947a1925d262202f438b848d0922041c2b380e5032a009418b88448087497c27e94c109fa1424371925f208a1cec356960100420104262922f1872198482581b50bfe5722020c6ef0dc6497c82286ad2b9221642428691099e19dc1628cf8807f008492f847b208a08d439d86ad2c021fd48a0857924ba139c7e2805d098a131c61c86610142105c99b86e30bfd008692f9045046a1cec3569601250e))) (q (ReplayFast.packedGroup 6 0x1c069810b266a0f5c34b80b50202022c0438b1129be52441e686dd0dca05042028015052a20ec9719277067a4224012843d00b100560838007016a0f5c58886e5080a0f340a08101011645bc069949107b61bec37186dd266a060c0bf94df1812021c04f810b0386167401180150b8e131a00ac0150a9216ec33f964f0d425e3c13488af1ed24f348238c5480473f9c37286dd00465014012824b00ae01661ae80c880471b9401181cf00b1041e00380b507ae2c443728405079a050436e949129be1a5c0808087011609540858755020e40ac7f38a9300922dcc9434107a4ee0704800833d21124ed41b7955b0219040605a800702164cd41eb87550aa6248a07dc29d034d02d604f81830d42001c0bf949107b64cd41eb965b016a1ba480788ef112623c445190eb01a616ec33f94df2ed20d44085803d0d6a2c4437d86e50dba0f3412a80fb011605740e0902b03863f9c16784c10c2a00542f8927f179903ee0c186a129220f6cb2d86e9201e23c4451867f07ae520ca9e875512460b5c36084d110a2090a05ac00702165da401e86b507ae2c4437283cd2922596ca4182550d2e1d544f684c3088e12e405a892305d2041c07785790ba102d6045815d038217440fd85791629027e87094df000e034c12a810b266a0f5c34b96992cc6596c18881b10292027c05a81c3052a0a6c97192771622022c21e90890dba07041b6802506ba043205ad335000e5a640d8813529be034ca9e8c7880b31b7405a805927e6111c064c10d06dd02d601c8451020215e44d6409f813e001c12a810b0d2e1d5492d8048813f001cb4c81b10292537c12a810b0d2e1d54024928716e609e2003c18b000e0674003818b266a2e7404f800703162f8a04fc0070316060c04f94df2b862f4204fc00703162e2c04789df02fd001e0c19335036e321ca6f809f168e2d3c5aa80c92c8e2d1400380b4813f0f5c58886e3266a027c63380c987ae2c443718c1501920f5c58886e31f1a1d540e38b7c819306dc1eb8b110dc6537c99a8c870306591cbba409f87ae2c4437d86e329be4cd40db8c8703061d540bd809f0192071c5c340c9979a135423f919f01f62ea41808b5b0351027e0bd94df266a06dc6438183001e032424b867f09aa21c404f8c5b05a103260bd875329be4cd40db8183000e02d40648b8115462dec2ed86232e21001e99a83d7036e321c8d5858b16221bec3aa86b3249611f400381e30b5208f2003c25129be4cd41eb81b7030604a4b26808f20c2001c96041e397d62dea0bdd4df266a1d540bd8b79038f2fac05a417b83064cd45c9867b17321d4c0db8c8709aa11fc6798b8d038e05ec3d341c7ac9a26da0bdc6a3049a0b92094cb4516fa03268d584f50ea62a8c38a832f01c22e0a003c00702de04a485340b5a66a0f5c34b8755011e4f54a5a86dd0d624b740b3941b016a13949e194ad019250940bd816e83730f6c1a941b78f2630220c5c1b716aa062c3bc817e831706dc55982fb03160f5c58886fb0dc6537c34b8183266a27145db8b99179a13d40dc83db07c20f7c0658aff038e02ac12041c78b5e02b45d441b98bb613d43a781b90b5e2ea495a8b87124a23c43f29047139a264c5ea41b989ea1a846538781170e23b4a89813510dd06de0c58183266a06dc5c781b903c617ac3bc8b471252064c4938aa5038e4f34b8a83e1171a26dc05680ca838f1bfc311867b0e4223c447790eb1146224c24393270be25e3c64093730a1e13dc22f81c719f9078e37f81830c4619ec350933507ae0dac2d588f1202a43ac45184190be24d140e1880d16f106e60db933529be2e4a0dbc183266a06dc0dc8b4b199e0bec0f194df1761078e3a785db2e76188cb298cc7173e02b44dd41db85ae41820dccaa9036f060c99a83d7036e06e40ebc0db132d06e639086a10ef2321c3ce91ab2ad216ac8108fb90c4906de0db8183266a06e42d58c87256a537c0ddcb452b862d3a0dcc72103061a8481696a9168a4f545a741b78e021c840c186a10e9e4cd41eb82fb0576321c58894df0dc606dc81696a9256a2e020dbc7010e421d3c17d82bb190e13d43bc81b7069a26fc42889930bb64ad44e087bb2ec226d20dbc5af0e021c843a782fb0576321c0e682fb09ea4ad40db8af91746264c29c832f179106de27a95c305621c5429c8b7a83074cd41eb89c303062f6c1e98c091622537c36886e30e424bbc0db8b97037204d406d8bcb176a2d4c27a848710ea4ad4abb8b8483734cd434b83d703062f6c1e994df18121b440db89c316221b8c977879303421d54a898fe9080206140c380a907b61f1405480930e421bec37286e30dba14e4589895909861384122900f13c223c447783751006224c1b7874303d20acc4c741b793a6270a0c1c183178100fe01f819e836b43944e441b1acb622fa0d3c9b5137e26ec82789b6833f1cfc292419d83162eea0cdd62314c5065635483e106d62d520c9caf1168e140c5cc418f8b762e2a0c1c9c3030658fc99a81da831b16cc5b38c430b5230da0c5c59f23d5060e2d9817f87ae122a064c0c9058d05d623f84d50ca5056e08495e282a316b410d928f2119029e05380d282770fac856401f889e008400f854a8043113c010412b8d523062093c3bb004d046ea0584650d810226126835a8013002404440d38012034a08bc0090cc9) (q (ReplayFast.packedGroup 6 0x2ff2061c28d138e26fc4db899702ca034c4c285fd1f120724470881118fa270c4cf9487018505963ad89c7137e0ee488088e311b6227c7b4816517f22fac34e86ad131a270c4e0829d208e235c15280b282cb138c4e389bf077244044708811132e261463d81c9083231f425b899f1386059493a80c2851b1e344db89c50e0246043c989c9050a0a344dd84f5138a46043c989c90e9e270c9e983b90d2a401400384a9135626144cb82fb04921a0491889c10156494488488290b220e82146c9c50d2a0a144dd8779136e26e453c828d0e22270c350886d152e185c30e843f0bf227048028007095234241a6428d94f20a143bc8851138a26fc62689c2850b0a14034c0690f190a163bc89c329da26e439589c514f21e5c03489bf19ea10649d284e322b6057425b4069a9da01a2074c8e111de46da050c9c50a5214442ac80a10afe5b72050c9c50a2227244e38c1f13761cac294828500d226d489b88e110b656b2034c48f0eb21a449d291c726663e0c27184b30a1601a4074842f16d60284a3b825927f50a164e28559137e1a0c67281a913850a0642b885b1ed223848db427f8cb6147213ec2510532197c147427b807a307213bcbb70b6e2ec2136c9bb138e32244da426b8f2a3c62131c2491e9a09c404082e70f8502067a6808104ed095e470889311ca16a4392855d10e602fa125c44f0042152a121c6fd11de23b444987a924163f22120c2db05ba41fa0f9c485226a3e2c14684150d5a07ca11fc2ef0bf508a61ec92b91e31072e5a981cb17bd08863a9863a84331d4c45341f58f222e9a08bc0ad022d016e02d81f4842f1c0c19241c787ea071a03bc0770a8d083e0d08cd4819303242a84051a4be411411a844f0042152c1b286ad099e0b24107873b216a0144a064215907a1b12106c75304fd07fe30089a683fb1d3c1ab41fb933626c44c58f7313d107d638b843128b652e201fd511007d00e623c84e5007107ce348871708664eb489a8fbf210d07a639b906681c705c407141e381e62de20e9ccef11720eb20e7c8e311e21b1c83b41c78d5e08347b0815b05aa1134051809c838b19b480741c18d22041a0dfc623036f072413441b18d4a3dbc846417f8d622fe2041c007145d00ae0d88083005605fc5ac879701a600620d9c495107a22cc1d641b181062adc5ef867b000e17ac3d38be3222255545174083810606c4b2d90e0836300ac5ac40838056020c5ac418ba4ea521c09a83b919c1020e35a875b02fe2fac55b85eb173a3044041818b06760fa40d88be50c461d448d1897b1856005c51f41b1948631ac0d88c2a831713d42ed87510316290c6358b4103920f0417c910518564e1430b81b124be30ea0c5c4f50bb61d4431191f3142e30ac5a1408389ea176c3a88a4118d22f6c7c48c2b0c36238463090ab07d22cf2015cab717be020c1c78b9d0bd630440bf84970056422c517818b0ff21fec41e88e3092a454c635418b83663eb49a084f50bb60bec3a887bb0492072433d88fd19863d340c587c310660f9c1a3881717c906ce0e482fb220500ae0158083145e144c3118be280572e740bf867b05f6020c2f58c11092e06cc7d68a2f222207241dd824905b24d044e483db0152077c6c5802b21fd06ce44787f70d2a28bc1dd82491f0223f420c807b13b902be3cd80188107001c5f28ab717be2e7434182fb077a17ac608876111b6176c47088690e3e239c0bf80af1f5a0ef42f982fb0d06023c0038265092e176c3a8895514e20934b6988a7026e04e495a879f010606740e281b31d5a1ee45ec86171101020e3de80831af902be0bf89c9011e001c05792b5178d02be13285b30f362fac0548c7f015e32420d8d17918c9067624084830f41062e040806321e105fe0bf85eb1f29060e010937682ff2e745c590a5112e217c28c417b88323e020bac04b079e414c0df83f321c1012e1e7960f20a6012c0bd809714d6536457e8b85176a4014003872d08fe32645e581751451012e025817b87b606fa025d0532c1e4c2404b804b0ef21c4c802948d0dda23647b3865b000e006ca6c871304e6149c20c8383275e268c80888f121d6228c3f78301190105d62ed8f70812f2e5c0038097200a2e4a094c6a108fe05d42ca411f85de3b84086c8191439025e04b8101973a00044db4097971e040404b4107890a3072080c5b30d421de45cc879d06d6188c47888a3268a59d45bc40978cf62e3c5cc87210dfe188c04b8c81116620f42f88101154a072450e410187920c2c49c409797321c8433d89271252287416f82d905c2025c0808aa507920c2c7f085b72e25040631186ff0e421a840e4919b20fa04bc134888f023e118c7b497150f6d03ee0e4907d04d204bc08f837d2ef5032638087030dfe2b0a05ac5ab1379027e003800081171c2437e80f3156501c630e9369087e4a4c3be83db06ea0a12020c6ab0eae1cec227802101c2105c85a804100e1021e26a8c5a80b313dc2d780aa80af18742ee874f048e0eb434088b3116222bc92883891ed216343bd402383a6102c92d81fd1efd005635b885d0a31001e34b84a9266a001c06980152c7e06dc64380570e6a1aaca6f949107e2008c8158fe706f256ba02bd335002a06dc1eb8c87000e58fc069953d03061d54a6f949107e2008c491807b01f5008e971927725ea429c2c48448802b) (ReplayFast.packedGroup 6 0x263203cc051001226d402289c7136e01e41ed80dd131a5314083c009136a01144e3868911c61f2497e89c081bb01144e38009136a26dc4e28a37001226d423f89b72a9e04d4acf906f07ed01e60288009136a11fc02289c7136e01e406e94c511b6417caa7813520dd03760288985001226d44db8045138e263406e85fd000a53144c68051001226d402289c70d1226dc47188db11461f2482f89c11fe60bc408987c71385037600489b5008a271c34489b70ed2238c3e489c10e6a1aac1fc89c280f326142c58009136a01144e38689136e1c1c4d587f320b219bc13688e305fe267cacf82f10f922632028c009136a11fc02289c70d121d344db89c900a226343548079135606d412680dd130a1fcc8a984a7206d037600489b7008a271c03c89ab00a226344da8689036a539c4cb89c90d521d944dc87070522270c22c8183138101e602889b709ea01144e38707001226d403c87d3117d01e602880dd131a01142fe8005139226dc02289c70e0e00244da80a1161204944dc8135133e01e48b140dd931a272400489b5008a271c34489b70e0e31bc2118769137204d447188bf1146261412387c91382497c4e1861704de3202028c9c9136e01144e38707020e037402887f30bd25c7c91089c305ae185cb4540dd820e272400489b508fe01144e38689136e062c4cf872d024e0574aa781352612490435a85fd0d2603720aec9b7001226d40228a37138d049e27a87070e9a108c3b48ced026a238486582f723b9041e4e48009136a11fc4db84f5008a271c34487070e9a0ee46378769137223844498051078e062c4cb899f0e5a49ec4e0925f0c2e27144f7874480a326dc02289c7139200244da86890ed22384471870718de26e4211847f09ea1d344d58051138241741a640518bba1a94394839b1151011600489b5136e001c4c2868d00a21a3c02289bd2422401495389c9138a26ac1a6899713861c04390824905f61a84b7290e500ba26ec27a847f205a4424428905d138101160288007001226d44db85b3008a27244e28a33020e26eca9e89ab27a6003c4e1899f09aa27947a090931db2567c1374107938a01144e485b300a21c443478009136a001c4c2868d0eaa26dc4e184d519e6316c4dc89c10e6e5144a7181830082411436c850905860122022c9b7001226d44e180451f5202cc4dd40c18e4213d451e830e80a326dc00489b500a226f44df89c32c8e2712059cf8f1371014600489b5136e26fc2108007130a1a3402889c919b61e4c4dd8acd09ea11fc4cb84670392225c2f2884f0aaa07e424f4051937e01444dc872b001226d44db89c514f25d6c4e140518e9e26fc2ed8009136a001c4c2868d136e27144e186a12ba6188cac7888f1f1e26ec0d3847f03e101162d98009136a26dc09480b5153a26fa004c0452d1e0022022c0b3136e26ec27a8045137a002424b88f911ee2714519870100a2272405a91d50e4215ec0069027138e215c46485151f9242fc20c8617229a06a2028c9c513861214a28805102fe5384b2f83db138226144c69233133d02ce4db89bb09ea01144de80091372155c2d489c3138a15fc380872501661ac4060878b133e59d44e38b69044e3d9488789c110c6232c12740c182fe1e7c34a810705de09bc76c40b3938a26e44de89c90f3a29d2004c9c3135601144de89b701662724350800913721cac2d68f632c0e271c477869510ca3ebc21f846d07721cac2798753000e12a44c289972e6e049c38782fb133e2634adc8f611381002605989c9008a26ac4de89b70182265c38782fb29da26ec27a80b513ea02ac004899f1382271c0038985077607dc82e898c818303044dd84ab069903064e489bd016a0024ae689c680131a844d587070cfa073c94a95b113ea228c1ed90e50e52267c00489c0816701144db80b301825b32061d59f133d03064db8045016626ac34a84a9132e28cca7689bb09ea1d4c2429451138a014419789c0816702cc00380b3137a26e400889ab0d2a155c27987530952265c17d89c50e4a003c19782b1133e27044df87390d5632a430b959f041a0bbc1378cd0816726f44dc89c7008f1c1c5b488e110b63092022c0b3139226dc4e28045133e003c06089aa808b138c0229583090a011c25840c18166272414689c71386138c02286b10eae26dc38380c10022589c061906f04b605745f384b68187589c0bf89852cbe267c4e189c52b061ac43ab898d05de09bc61e81730d863b8433196ab13820f6c3c281ee8183138c0229583090a111ca70959c816726dc14689c70e0e1d3414289bb09ea15a44dc80b30d2203049188107138226342ee872913865d2c22c88e107b60f8c44990cb133e0bdc39f8b5f138903064e387070ad226e427a89ab138e1c1c3a688f7246227042ee8729138619f4ba5864711c6238445180c1138902ce14689c7050a26ec4db87070ad226e44df8683239e238c918889f090a138c4e090490166439435a88c30c362712059c9b7051a271c14289bb137e1a0c3838569137248c44e0904907b61a942718485239e238c44f80c302ca47341dc89c3053a02cc46186b504dd0596061830b136e0a344e38285137626fc34187070ad226e491889c120920f6c8f08165130a0a344e389bf136e0a144dd870709c6270c2b789f10d42238c4dc9165245e0a720b2c28d0ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x7e4106824d800e28aa106c4f12efa325423e8593026a345a0fcc1a921c206dc5aa8bdb15fe1c6c4778bcd0bb60bfc3a789cf10d6432c559870b01e6064a0dbc05103520ad4122867b21c21d3c4e78007018a06dc288820d03f255c41c084930e2906de0d48007056a06a412286230dfe4384350819304e603140d080f30ba2036c26881b6848b2d3c2818af883f314441d281a9139e438410680d12ae207e4191871507b6169a106c3a5035243843d3931b2e0907e606886b503da0c8a0f8c79703521e7a0f7c4f50e0e13fc3b041e9848e093450c41e7800e28ac123824914da296c5aa40bd83422b348ad85d30baa46045c3855504e613445e680c9017a2e62011c2530626008a0e7c1f51dc1071e17d8703219506e65aa8559168d06ae0a0805083531e4c03f8050834f46ac0d341158d5a123c617962b00ee112c08a41a78e021c842d584f5204e42f20cdc4f510820daa0c5c4f30155061e36a86d70c9905fe23f824905f6176c38187210e9e06ac9ab88a90b1e408a0b9cc1718822d44438800f05a22cda0b2c4d50cfe177430e869f18b61dc45b08a35171e22c43a982490605057631186ff24ad053e3fd90eb0bb609241dd8f812336445c47e86b909365df20a6c6b503d904ce1d9814f0cd60984099810e807300e483541278d6a01da092d40901a5041e00f810680e3049c5388f8f14c604945358a6d0f4e232c3908051029a297c38090051992007c534861d235201c20a6cf8f14c6049c5388a6b14da04944768051022e232c3d387f52a0e29a452491ad0c3a3f5c3ea8a44824b29b4093880f024a297c0a68a550a0629240add50700a105363d393d3077229b47eb8bfb148a29244d28670824b1e9c9e98a6d024e29c4092923114d256cc8028a5505f60f5452241278f2644b2092d03514ba01443bc9577026a13d4288875114d61a8433f812504221b2c52480db0e5a46ec8028a66824b04d452e847f0ea229540d0800707fe4adc4fc816f04920ee41ea96b91fd2048e1ed8186822f29c40618a490e5a3212089ca610b5e066c0284107a08a113c01096b1098e152c09185d08187030c8238a69020e16cc2d680e114c1041e0288a650186041c53085af0335041e823801f14d1030e9388a6c816b209c0d2934114de001c4fc40b38a2215140ba40a7897e2e7c2d58bac8143045c836409d838e056c7b0825904ba0c54aad4079815a297a02fc14102e901464e1805f00a226ec004807904e626f404e89b90022272435090fb11da40d489f89b50f3a4eda04ec09d00be002403c8273137a155400e89c529b226d4b4180a0813b017c004807904e601444dd809d016a028203cc05f0aaa01444e38079013a00844e28c0113810276008885080f3271c02f80511376002403c89bd0ae226e400889c5183e272203cc5b3138e017c4e2879f10862724896801080bf271402f80511376027446d8079014e26f43cf80b3132e44b412b89b8816703cc00440a7801203cc05389ab00be027446d80791f5a23844e386fd00a226ec3a889970bd20bec05989b909ee1c94adc87bb138257a4b0b40b3814e26ac02f809d11b601e4470881b11c6227c4e3867d001207a463980f7087e2b544e092fd07b6539c65780c31319029e2d9805f013a236c03c89c70012144447b80f3014e26d4059852903d22a3c4e08adf163902ce02889bb138e265c04e88e3113e23844dc861f16360492053c00901e6265c02f809d11b601e4470881111c643ac05389850bfa12544df871708663e2c8a58691275a070c09080f1071a085c0f3899e813b1f2c4e3407993921c84350805f0f2e01444dd80091ed221849e6971707b602d442884fd0fea270430e860715aa10fc2a4854b1fb61cfc1a685d318b2038c939405f80a226ec004805f137a01e4059847f136a485cb134079938a017c4de807913921c84350800901e6265c3818007130a1a0438980511376144447c88f7111e22bc4648495137e40144d5834d2dca0bec1ed81b501ba270484d8f612a360974857809c81bb1c8438186810c3a0164ac295eb2f1e1d0c17082df111102ce4e2805f137a01e44e48007130a1a0402889bb0ea200247b48861279a5c5c1ed885109fa060c4e0949315aa091c124843f131a26ac7ed83cf22bd01e6681800880bf271400389850d0200243898051137601e44da8cf31372463420c805f01430d9c4e440798b66001c4c2800901e6265c3aa93b729b232941dc89ab05f601e44df81a9013501e60f9800880bf11fc26a96330b2901467d88008808b1ca47be400980a226fc4e28045138e26dc00489b522da270a028c07900be26ac02889bb0eb226dc02289c70e0e00244e2800f133e12ac4dc8a7901421ce4acf924d13860bbc13780111db1017e03c805100be26ea03cc9b7008a271c383807900a226ec05080b280f301444dd89b700f2567c4cf89c5001e26ac0a6906e80f301444dd8997008a01e485983db2bde0e5a03cc009136e01144e389b50e0e44dc47089c5137229e4279947080a300244da8045138e26dca6280510d6203744c6807900a21d5c0048113132e0f14148840f0df209141fe8106822700244da89b711b6417c7f988e109ea270c4e28113024b270417892fd0372267a089c045138e26dc383874d11f223dc93d801681bb0374028407980a2261403c824701ba) (q (ReplayFast.packedGroup 6 0x22cc3d99011075a20cc1f240dd80aa01649bf809680bb012c02a805900ba04d401f86a1012e4cbc00a90fb11e243ac33480e701ba2e1c51591492ade05ec5e640e7a6fe2a8a06ec03f0096015402c805d026a19a435090fb11de13dc395874f012e1c4c10a83cf27a652d45c0405d812e1c4c188841a80b3015401f804b0352017402c8b5916962d145a380512a0e25f45a440598352012c01f801500aa0174034800700b21a3c06e80e7176e2e1c5158bcd08fe0924206815b1751039e00a81d7035200fc00a800700b21db434780dd0cf2012c02a805d00d2039c5108a1b12fa056c50f40e784920eec3228ced17022ec44df933b2a0e2e8a06ecbe3156e28bc3228bd080b3001c0d4804b007e005402a805d00d209cc7b383b900b22f8c55b8b8b17761c0c17d867f00a20684a838bad0e4a13dc2e880dd09a20f6c1fa966d222229c4458956681bb541c5d684f717c61c940d08b8b08fe28bc124875302c654a433f82ef222229c43518cd326ad01660288f670772001c02a8015007e012c0d481a12a0e063c33f8059176e079c5d4847f26761dd42ee80dd14d9016633f80db0ea61c8464e805914c60fd4081814d1765016606d8721193a1c0c33f82fb2a0e16cc23f805901ce037608180dc81cf11fc33f86a10ea616cc5308903120227e487d84f70b5e19a412488ef026e04e49ab84f90bc22b6a06eca69174a0fd4424866880b31c0c17d86a10ea6177402c892f125a287c124977d2926234445780dc80d32e3c5bc8b9d17322a9433f847f0e060bec0038a1d077601443ba8a5f015a2e3408180591729017602581a9007e001c02a801500ba2d645aa8b4b15422d1c50c874f0d421c84381868100a20684a838b4921f613dc47888ef042a228c4498b4f0866453430b927e80bb06a401f8007002a017402882730342589a02ecb9d17322a9450e96e500a20f8462f40559f1e01540d4818f2b7e01a202acf8f2cca142c24b80552b5210ec21a93d308e217440af95e680ab125cb3280552a7a001c01f804b0352588c7c6805d05de06d420180e71a3a082cb2583010c6e1e9c7648f1d05b212b4086405d9f1a1bacb11804b0626001c00a805d040e5444347939d02420dba034cfb100d1005602881f9002a00fc0dc804b00a2061418480070d421d3c07984a907aa4a9cae68b47143a2e645c786792dee2e4c5bc82490e4224e42ed847f0cb100560dc8051000e00fc02581ed041a005425486790cc6196c95383d50d4206143908701022a040ca968301115a0dd49b082d71655045639084a90cf24a9c1ea8309019604545a582772e11045695380cb095219e4ae6811507c206ea106c1f900a107b602881ed03f312a40a1963083db012c02883f507b606e41848007007e005439093cd03da288434083d5254e09da0f6c4a90cf204569e68721061212a41ea92a72b9a196c2db80cb17021f0408a4015800e00fc0258051030a2d545158bb704924a9cae68bcd002a2e1a0dcc1a9007e06e47c78bbb00a2012ca838b9d17c64a9cae68bd12b862e2a0dcc1a917c600fc5d6872501e64a9cae6818f173a124c5e8418587d6523a08ac3090e424f3447885b711462e8c512873f075a0fe4180403f80a206149538bcb0bb657345c284a90cf2198c32d83d5000e04540d48bdf17b61c840258755034207b41fa81b92a5a2e9cb01803e83db001c5148a6b005a3dc423f9623176906e65e5830917b61c8408183f517a60c04a9691732a22488c02a8bb4830b001c514811516a606a45ef8bdb0e42012c55882fb07761c0c9638a6b02de2ed402880ad174e01640818bd282df588c0284115809602ceb4c8050809706a487089cf022a02cc0b7818517b6012c00283c90d96523ca5a83db170a04d45d3953d02822ed44ea847f101649c2025d00517961bfc2ed8ab105f201441e7953d02823e5c9328bb500960f6cb3d8c84830b04548028184836f224c40887d52abe085a0c2c1b7070e05bc0598115035243840f688ef03722f341168aad174606143a785af09ee339c85541ed835243840b78115139e404482683db0f4e48f402841b9836e05bc0598115035243844e7953d11de224c476874f037253bc0eb41b995662ea45db84f7237506de05981150352273c8708005000e0f24365948f06163f5ca5a801b026a0f6c80881b70b6e2e1c5d486692a7a2eda0dbc13517462e043348185aa7a2ec20b7c1150352273c8708afd15fe05bc0d490e115fa1a840598af315fe04543a789cf153e06dc57c953d15ea43ec27b821511dd05be00383c9291e0c2c7eb801b07b615f457c40b3822a02cc0d586ca816701440db81150eaa001c1e78141034205bc0598fe9030a4adc34a94b519d2130c58941b7a00a04560288755035206dc34793d3077207e415a8007018a1a04106811511de224c87081cd037208cc3ea92a7154106e63aa81a9036e1a3c9e983b903f20ad400380c50d02083408a88ef1126204487081cd169212a406d87d510e6085c30b82870371045687081cd2e2e4f341ed931b1a6643843a789cf0d6a07b45a8811501a20d142d78b48841b06dc10692a7153d08360d481b727a60ee40fc82b5000e2b8c06290e12dca50040d0931b07b61c720fcd0e116aa2bfc5ed86a12e6e09320dbc1a921c206dc5aa8aff179a2f6c1ef871b0bb61a8447888ed104e) (ReplayFast.packedGroup 6 0x15746268bb480d31c0c9b3919a80cf1c8400a8baf17f6025c03386170c36497c5d94067a1ee466a02fcbb700ba2eec5d885db00ae2d2c3f08af524562ecc02f80670c2e3142033d25f173d017e17c8721002a2ebc3a787030aba21cc02888cb117a13cc02f405d976207245db805d0fc22bd4393907d176901765d88bb72b3e2ed402c81b314c5015e00d82651762015c02e87e12b3e016441f851280bb2ec41dd82fb21ea0166b868bb480af2edc1dd82fb071e0d145dd80670136185c30d80de8037001c5104015802a006c171805717b6005402c865b1fea59c41994059802a006c818801b002a01a47708059000e0174048807d025a52da048c01b002a01a4770800704e601f639889fc80bb006c02b805d1a060e92034c2d700ae006c9088015159a001c1778835119a0da40fd805d80360fc40734059803600545298057003600549088acd000e336c02e805900f601a45148ab117962ed45cb81c9094901a600a827320b605ac2ec40598036005402e92111ada0e0c02c897f06023d6a02ec0571709016623a94aa80af015c00d80150242115202bc01b002a004422280908037005400d85d50342014200dc01b0156014200dc00700fa1c4c02c805d00ae03ec00d8b53003601f437d84d100b2015c3508b4f16aa2a840df8a18803701f4389805900ba162c065801b0326138c034401b81961a8402b801b0192092403e86fb00b201743a8801509ea014406d82fb0342138c06e80bd08fe1c84bbb40cb81922f6c03e871300b2017402b8721172e13d45e58ab109a6138c14440c980fa1c4c02c805d0b16015c51580c5143a032c514407d825e015c00a911b024659a400a877300b21dbc34b86792236017402b81631fd203241dc85b301f605a40b6811b01ba11fc72c8f2f1afa37bc7098289095a01f4b1690d882372de45528b47172e2e4c08d8a1c825f00548a240dd97022e1c5518b8501ba286a091c273002a3402090c1690ba5046e17d870d0392053c40940fb80562f42073c0151f3d02ce3508c570d790176028805d015700541e781411119017600a8acd01b601740d0800700ae00545a582fb1762288412483bb176a174c8ad827316fa2e3c0a790b110563af41ce8cb30741019e39083bb05f64b1c531405d802a168202cc0151599015e00a918080ab0bbc41f8ee0809704fc01fc0a300cd0056025803f002a015402c805d00ae4f4c003801b015602cc06580510e42144406480db034203745d88b4f05f60eec6768869105223bc07340dd8e421a843118495107a43ac45991b4819728945018a2114325c0cb54970913f2032c02840ab80ae4f4c01f801500aa001c02e804b14562f3405580b316a902ae5db8ab30d420eec54c90fb00a22ea4073882b015a1fec6618a6c80af015c12683cf00ba015c1dc805900aa005402580070e021c845018a2114320bec27a8c9d00a227e406580ab0206289a065c5af00e302b450f4057877200fc02e86a100b2015400a804b0d0201c402880db0e1e037439083cf169603ec0658a550b5e0b645a4801f04662d449b081d30642015a07dc0fb0b5e04560568b4881f71c84350902d2ae22d1206ec3cf16a9032e02e803f2e2e23c403882650d42016400a83cf15422954b5481e905b203745a7407180a2032c85088f51052224c41588a3002a00fc340805d0d42016402a804b01b606843878071176e1c849e68cc724fe185c30e80dfa5c22eca038c01501b60bec02c870f0196428447a88291056092401f805d0d42012c27a90fb01be02b407d970900e103ee3fd8265077229b44e58cc301ba2f3206fc74f17525c249288a6102062e92065c015049200fc34083b900ba1a8402c8055009616cc02880db0342039c17d934101be23c447783e11146219444980fb022a298453680cb1206240439585af2daa2944436855901ba21a422d862f043e046c7298cac822b0ee4124801500a2036c17d83a126820684659411387b654a207dc8ef05f61d3c5cf8cc70346040c5d940e78492036c0d082fb2682037c1d083db07c21ff409a81890152044a02ec0590a22015400a803f009606a45f18ab717761d4427a802b17a21a3c38893d3000e28bc8028b590492014402e8bad0ab20cbc5ec8103222229c435180dd10ba234449d405d8096005402a8059035214445dd802b17a24f4c02e8b8b000e2f8c56483b9200a2d6455b82fb145e01440d084f50ea2037c414925124622f6206fc24905f64d041d083db2bf5037634083b90ff6228c0ee827080bb06a404181a9002a01642888055177600ac5e893d307721c443478be3156e012c3aa900516b20bec1248051034201747f480dd175a1cfc06f854b097a174206ed0a900a204d43a891a126b620a4091961680bb06a45ac82fb049242a4028813500ba2eb48d0882903120f6c9a0405d9f460ffa02cc055002a00fc02581a900b2025c5fd932f00ba2f8c51780dd200a2f4206ecbad0e4a2eec27b8751156e188c10a88b3075a596c538405d80b2015404b804b17f6005401f85b300ba2ea406e937f16f503763908097265e287c496892f154e1a8406e900517450376381862301f5017601f86a100b2015404b932f00960e3c00a833b0e5601745548bb7126a24cc510870301ba2df4802970d176245f424a812f20fa09a4447883d0ac615841be84d71ed2))) (q (ReplayFast.packedGroup 6 0xd43c18879227e16eca5a95cd03e60ee41e78a0312122ab4550877f0d0e0924031876b11da2a7c02887fb104e0e741cf8307060a04e403b87752d5e29140818aae80ef16a427b8867006221e489f87ab090206743d180bf06621ef42af855b28a602043d8822304e900d602b803501e629141f083e315420144b4c8a9e806b1de43898529002a00d40c7913f10f2201c39585a911e641dc06e40358d6a1d5434a848500ee19dc12c809101da0092018c035006214f206ec057156103364128b928197005402b8aaa8187015c55b40b5802a0bbc4e5879d1dc102ae1c38f070f9a3d62038c3db2cee04240718f7500e258a404d81a102d23c647ac8e13072608dc037409b8dbe2eea038c10901c63dd40d08169020a03fc07a905b1e3201c404d86df035e0e9a04dc109070e038c0bb80ff07b659dc12f960f076604cc0f58f070f9a26946cf82a91d5101c608483db2cee4382036c00100a101a65da953d16a5019e036860e80c70f7ca6a8f851121015e00d80512c462edc00a8bc3000e015c000801500bb1e747ac40578b5600045f1404b802a15fc0aa401b803600ee04f80508037001c055872102de0144381831d002a017404d80b50186006c50c8b4b0b56015c5a3804b00762d3c0818b51211a23bc4768893206a1d0c3a380670c2e0dd480693b9063500ee01d80688097157408a403b8c2e186c4d9401b800e006c0b78a2105f6014404d80b5019613dc038401b8156030c00a801b007616ac02b879d172e19148c08b928077006c17d80ab018602d404d816f00a21c0c5c78103176600ec053818b173d00ee028809b015a02d200dc0c300a2026c05a83f5000e02ac0b78703063a00ec00d81031766012c0568b9e8097054430b81df201900ee38982fb0156030c028809b016a0fd4003831d00c6032c27886d509ee033402581df01da5444b258b8100765952025c04b01b903362d582490e9e11fc34680ad020606c45d2404b8e261d5421984291746012c06640dd815a16ea065c0c3015616ac39087030c9903163a78f6924021eea031c5ab07760bec390874f0e06176c0e48cf103920eec12482fb0e0613c427d82c10ff220a444388fd0742018c06288951f01031628884191fde58ba061c05d000e02ac0b78015190e288c5d78b4d07761e745e093b723021a845188b7f02fe2ef205ac05d000e02ac3908015016a288c5a688a514c902d605a809b00ba02ac390816f018603145a5819514a9030eb4a80c2818b02d4055805d02de331c523802c816b017400380ab02de23b441380c5016a16ac5a58a6307c2032a062c01514462d343109340816b0174055816f016a03146638b4a818b02d40558007002a015c06282fb07c227e41dd800713f20bac03e8a66818b02ac04d805d000e00543aa8a1914aa2d1c35481e90e2623641dc80c5017a0bdc175807d169d031600a805d168e23641dc80071432247c05588ed206a23bc44988f10ff643ac39087031692019c2ae8a97227e086c5a7874708b6037205ac0ab11da209c81a88ef112623c43fd90eb00ba001c390816f0e0600540658057018a02d448f8a1914aa2d245a380670d5207a42ae8a97227e086c46c8b4f0e8e116c1dc80dd83921a1c3158f8106fe3d342048e82816b209c00380150169032e0988b4a818b02ac4768827000e1c8400a8057018a02d69a080b5143a153c64e40c5802a02ac02b88ef1126026c02e80070e421c0c3aa8a1914aa2d1c38988d9017a13f41dc82f705d62d3c8f68f771689026e02e8007015605bc381801506e20d1406285ab00ae064c46c83b901364c6c93882bd11de261c31a8ae28137005402e8371015605bc1a285ab00ae064c46c816302d2014404d811324e1026e0658555002a01741b880ab02de0d142d5805703261c4c2ae809b231a106427e88d90772001c062872100a21c0c18e88f111de43ac40888931f02091434791ed036e2bbc571868d05f609240c3923701ce0c9a065c01500ba0dc4055816f068a16ac02b819311b20ee400380c50e420144381831d01960f6c1a591ad01be0df41bb898705f6092406e88f111de23b444988270e860e8430b813901ce1fec8758249000e0c7402881df201a2be42ed81c9092a1a1c91b826281cf1d3c32586a521962bec27b80d10651037600a805d01560dc40b780dd0689037e00a80ab00ba0dc40b783450e421c0c3a388c91ed2037652382b481971c843819271057a23bc4c3921480bb02ac0b780510e060c7400a814100ba0f3cb4c8175190e49948d580cb0b56015a065ca63028a1f8424e40c9a35618ca05ec73f0a4502ae0b7831d177602f400a80aa817b005405e8bad00a24384b4c8bc7000e05bc5c580c90d1e1e745ef80191fea059426a809d02e503260038015145e2e2c3468bc702de2eec87080bd175a1cfc02881092d322d641dd824905f6126418e87030eaa2f4407d81c90e26236427e830d03ca15546db832b21e243fc89d881500f60e641688d2d02d21eac0ac85c4817b00540b78bbb178e02f45c58cf317bd02f600a816f17760c74055c79d276e460407d409b9692140c579409794320b6452a40918852595203ec01513a1019e5a4821b227e185c89a818e80bf025c02ec0152105015e38191ab0336193c11e401b803600545d88bb700ae2d2c5d7805d1776017c0338b9f014e) (q (ReplayFast.packedGroup 6 0x4fe3c088bb20262de209cc0f30035016e34983c50216453c0ec805b085a03bc0128149275104de0d0803a8267002c55441318dfe186c0a8412f8e0e0a0428b412d8d92484a094c1a511da0ef45f9909d1f0d038605780b100aa0bbc770862903ea038465a41278236049c0328bb6824f049c55980410236016416b9063170e33044718709025229b4351867d07960b5c691923705420a8c7528d9d27f632dc66f8fe682530f2c7ff90ad2c7e2bfc1ed972321c1049e08d8123835613b2090c265023503e681a87a901f104761418056823701641d84115872a0142039c05900e5041e30c8771203a31da01bc037020d039e0d680bc81c31c249cb40b181ce0872055c01f01c101c66f7807102123d4469180ab1e4205e40be81810ba639647ac8f751c26367408e80b11786066402b8af7175e1f745e086fd0b22431cb91867d2e964a7c8c884db11b6194410c8197237e2d42055c3db2cee01c408480ab1c2605c42e9814100dd02ae09a967700e204247dd8c8701e602aa038c43902f201c47904001800209aa057c001015d044e00081bc820b000484a40038002000a05bc001016d002e000800a8203000466c40ff800221fa07ac001219d02e600080b881db00041d3402f800200ba06ac00101a900a6000802881cf000489240e3800230c206fc001188d0376000879a819b000462540cb80022f3a064c0011299030e0008a2c818300045c440bf8002253a05ec001160102d60008a6e813f000462e409b8002300a04cc001188902460008bd6810f000462740838002318a040c001167d01fe0008c6a80fb00045ab407780022f92036c00117b901ae0008ab480d3000434d40638002306a030c0011735017e18c802480b300040f8405780022f12025c001177101060008be0801f02ec17d83bd09e61c3c025872500ae003c02040578c92195432340418e9a1b3c1d086431f65004617d874d11de23b486587a90f49003e00781352bcd003e025872501760bec1de874d09e61c3c02b800f00961c9405d82fb077a13cc98c864711b619547d6839d013627c4870400f8096003c2ac87250082321c05d84f30a5206a400880bb0e1e13cc0258725077a0bec3a680578c86432c4708762802346fc32385dd1a360044598404b8082321c05d84f3009606a48df80590e66015c32385dd19ad01662798b330bba1cbc32380578cfa2f6a025c0bb00ae012c5a089f11641015e05d82fb077a13cc387805716821cac96496231351015e05d804b8c624382020c0bb077a13cc38785290b66155c95e857f11c201040258d130441012e294804b0e3e1ba45a0875700ae0f6ca0d4057877a4af4470885b0e1e2ba420c88db1f5a417c2ab82fb073a23147778657149e282445a8b212a0a2c342088af9091e1502025c3bd257a23842ab82fb0e9a13cc3878d132195010605d83bd257a2384279855728e100ee1258021208a497c07f85d1046a039201bc183208a113c03040358002180a015c001040a2f9200dc001045100560008b34801b00045d54007800201fa002c0010f3608fa000c051013e00040038015000a321c5e1802b00362812002c035000a000400380151456069c00640358002001c0b78a20801b00040038057143a00ac5014005810600060068005000e040402b800d006a00dc0798aa70186001c0008366806f001c0368bde801b001401a80150eaa1de4006803b00ae00dc5cb871311b20ee41ea8063154e2a8455985ab00a2140c54f80bd05ee07dc0568a44806f1de401b403b8ef2001400a8b91019600ae00a83d511b100360028035001a1a84340874f02de00acae680f3171e2de423f812909aa165442688a32bf25e4413380cc8057015c0158779002a018c5538aa5155a16ac38988d9156600748c7901480571de403e400d800a00545c880f30195001600295cd00d6001400a8f3900821a54006801b0a2200ecae6801513a200aa006c701235613d439085ab204e003442b84d1019210648434041800a57340314005802a3ce40258035000a018c1ea851102de00543aa8b9f16fa2edc667868d2356067c2788041176201642e740418eaa067c284850702de2edc5be85110d1e3ee404c805f176a021c5d986ab2cce00543aa81270081017e00a879c800b00d402580151e72018c1ea800502de2e7c5db96a702de2df41c785110e6e01a402f96471761018e0b780571551012e031803b006a00540258bad034e2ea2025c04b00c600ec03b80ad00a101de00380150f3a02d40d3801880e70bbc0e7406b80ae2aca025c04b00c601ac01d90e080d700540358073034e2f6a039c4f5061e21e447985ab153a415c57c406b825203045ed40638a220054643405f8d1e01aa025c511002a01cc0258511000e2e2c00080088097069c5c3402b80562b6201bc16f00bd00d600a80350752032a01ac035006e05bc02b8aa90b5214a40254037806a00dc27b85a92b9a0014294846100c6020489f807710ea417c34791a111065db45ed4081ab9a2e145c38725254e05745c040778b52435c5e68cf31795018e5cc8b9719e62de201bd5cd02de2e3c5be8bb502de3ea401d8bba806b015c0b783b70e26015c01a80f301862ac40318695296a2acc03b8037155901de2ae872519ea1064879406380ae2ac45518cf3156500d639585a90e26015c29480070eaa) (ReplayFast.packedGroup 6 0x1d602c8074811b00d402880e707de01f201ac38f01ba02343ce8051006a00141fa8139071e02e2046c03501ba01dc046803500a20f6cb11804b0d4203a40608203012203cc0d0803b00c21d9400640e9aae2039e02c80b0811b030c01ac0dd07b6014401a808d0d421fb407980e701d22822073c0f307ea0434046867d07b6046c07f93cc811b0f6c7fb83f501e628bc5ce9751160500d606e8035145e014406e803507b6016400c83f5011a0bfc58140358d420f6c3f6867d01ba014407980e7144606840788a0907ea00d44fc80f92dae03fe47687a9262903e63958729143e00ec5134035871e00d454289fa81e31a843f6805101d328749cf88ed0f520bfc39686a10fda0e3c3839115298a533450d95bf13b5039e33e83db0b661e7477082ef07ea28249cf88ed0f524c5450e40dd8006014206dc05902b102ee39585af0e1231c2007cbbb169618c457a40078016001c4f7400b93de438407c87e1001603fc045800f01c20ca407386e901d1003e87080f90fc2265406e81ae8017208407f80db13de002c0a18853017602dc95e88db1f5a261c00783292c9a2c3c91289a4801703fc04587e101b627bc1ca800b0ec6236c7d680bb01e2261c19487372c9a2694912941a81e3208407f80bb001e261a06dc0f921c2208407f808b02aa1f844e795b100a23ce40d0803b01b603c41ed84590011036e0aa882101b606843f084f521c203fc04589cf007603c40878aff02260bec190831f130e1d8c856820f11c6282452487fb19de0022089c0ff01161d3492888e12e960022087c2f906ee18c488a8b5507c6083c53640f9ac4627ba078caaf15f60ddc5ea40e98b5e31c400440e7865227bc07f800b01ce2acc37e80db132a4e5c1ca90e081cf002c07f870901ce034c4c195db21c258fc4f740e781fe0f04515837701cd002e07f800b077a261a04ac0e92c5203a404a954714c5025608a8a71001202d4522814101d23dec4fc8f8911b63da408b88e10e12097cb8a8a6104222924b588a692e620252074c11500120f6c05a811711da1ea40748cc1148903a605a867d01e64c5452f40c5890a138c7c184b127f6132c3568ffd1d2d025609089fe80bf0c5c02f4093817a2da4578408b81162372008c7090021019e376806680471a4c011406d816e04ca022c6fd022500f6350904711e2228c40182ad0c920aac049829f2c2a07fa01cc5a90c2500260628bdf00122e5c01c8afd008a0144074806d04220c440a090692a4a459c5d383b914d600f45ed85af2db500e60628bdf001200e40798b96807301440228095041e03c404a80e9001201b43a68b9714d6075c5e986a907c61fd45d384f70b5e2c5c47788ed0f9e40d45e590ed00722e12078c051008a025410780e900da03c45d38a6b03ae13dc38481fc81e300245cb809500a2038602c9328808b2d4c0708045012a0144a83806d01e603c457e863103ad03c60628bde81c303145ef8059012a01440d0915b174e01b45ed86fd01d2576c5c240c5800e014204ec3c103ad02560288007008a03140288bdb012a2f7c03686fd09fa027489b875f007a0ad40928b84813b236c7b4809d06862c9c0a0904d03062a2c68c95210426402a04ec0e90b5642340c18bd2812b03cc062805101d201b404a80f115c216ac04e88ed20261ea48e780e081e3031402880f3012a2f7c03680e9042216ac04e88ed01f20ef45a9409d81d22f6c2d5836b211a1aa45e9809d14d50256108806d012a314c5678b6f193602b454540c580a2001c062403d80da00f451d40c5974e2f04074858b031a01b4062913117b50316036800901e21c145cb80c5170903c6074806d0ad22f7a070c00901c22b12074cbb51f620112070cac100722b4a062c0391795025603686830bea00e4624404580122e5a01ec039243d00b6074874d018a432c46d812c801314440048095176a001c016806d0e0e00f45ef9397174d00f627a802d0b66001c04a803d00da1c1c5ef89f51596011457e8f6517a623b404e812b14d50256b608ba7012a001c5ef4095805a155c279806d0b5a1cac097403d8a2200f41dc800916a602540888bb4812b01b40ad8bdf16a61444004802d0e0e13d49cb8f7d174e1cb41088afc807b056c0ab813500da00b42d987070a2203743b18f1911b62c8c5a9803d001200b42d980dd02be01b401685b30e0e0f2c02a80e1012900f601685b324ea00f456589d8807b49d47b480f113b2548418b835f07de49d43ad908d17a61abc8058d1901a200f411882d30c72033c087979282af00b42d9815d01e2056c06e8b5302ae384a0afc3cb015d0576036802d0e0e2ed4078815d00da00b4383876311b6417c92385ab000e063410889d882bb1d8c46d905f248e16ac0038b7481c30844b2f949501ba0382016cbc100da1c1c078815b02ba2f7cb118bb5198a01b410880ad003e2d4c0168bd309c21fb48248a290d1208ba0aed623034201b43838bb517be2bf4396815d0282083c0af8a6b174e0f8c01d8bd3222a412417b868b22ce28a20afc9f100d9057657e8bdf0e5a2ed40368b53039608220adc00701e314440044039890a3e2c89a823b01e200e20acd275117e02c20aad0e101fe1f8441089f1065105460288143009503d607a807c829f0164770414d8e421d3c27992272ac20d0445e4149a8ae1cfc2a58473075d)))) (q (q (ReplayFast.packedGroup 6 0x304350803100220f6c5be803d14250046008805100620504060802d00c619f43508f7b243201fca4093950e5a1cac5bd8211161900c60088051028200b43bc80830f3a00c41ed8f7b04be01a4040835f04f500c6028803100c9020e008808300a1006600c9628810700a402c820f01030bbc04040638e0e078c55e403d827e23b43d4803c805b0144008802d07b6030435090ad2c5201fc0318b790e0e1c6446d8f69010608445bd872b13e207145be40838022021c107802d07b600448568083002200b40a083db215a021ca9086ed0dca0304b14807f00c62de4383871911c6228c12f867d05ae52fc64086172ac646941098d1880c7030401683db002258a4856807f0116021c031808305ae023430b8b64811b050412f90ad2c5252fca90825b2baa0d8432d866100be054c051908f2821022ea92925505de053a031c011005a0f6cb1490ad00fe018a043c02d0ef21f9a031c16f018219f4031805911b64ca47b48b7b2e2a2df2016c011005a2de438b805100ca00a4079805102de2df40d080110282030403f8087084e5a34a6685af0e3e1ca45bd80eb00762c2a043c0c10e12075a032cb7901e6030433e80110ef21e74032808702762dfc5be8aa315de1c2467b40878ef21e74008808304723c82041c7790f3a0044770900b24a901960a0907500ca0fbc11c8081a4aa3b8201ec0f3018219f4008802900fe018a016c02d00a200c60608707002200c45be883702220ee4a668aee8063030438380110b5616bc5bd972308b208445838137161500b606087070022328421383b92b022df2008c051005a02040188b7b2a0e04240a48011168a030452e8b870d520f8454490cd1322286c0eb91f7170100c60b7800900222d14060867d00622de4079802f007900c606089f116f90046008816f01062dec2d78b7c802301443f18081005a2d1406080ad00122decaf089f10e5613dc5bc801101e6075a016cb45006201441f0808101822e1c5bf8a5d0dfa00b4043837501162dec2d6880911923da408180c681172d1401883e114ba020e02880ad010100b60608b45170e1bf401883e114ba0144040802d01062dfc06093971f622df2043c0c1168a0f8452e805101020c2414b8b7b0b5a040c5c186a502622e04b0f921f2e6a286a016cb79168a00c402883e1010203045518b7f14ba0bec0168083815a2dea016c7070e5613cc2d6802c806300c43bc805c806302040188b7b168a020c643808701562fda043c0c1208e23b40d280f31575020e0188b7b0b560144b608b7c806300c42d785ad02de2fc2018c72b01821dfc47788f310b621943d5808316f21c1c2798031190e17b47b18f991f26146c1218b86810702040608b4502521cac3bf8b7f11de224c0798ab30116086c9cb8617157251040a3814b04f22afc30e800881032bbc5a281cd170d01fe551822b018101ee55983c10081001608a879d0052001402a80af076216ac421406da5d65682031c08b0ec1010e03b8bad171613745f1403d950a2972017c3bd00d900a6091800903560454014916706224382014c029011600bc05c80430079016e27b95bd09b1010e12a80e2807b5c8c57f402f80fe02e40178029011632e49e6402f8052022c069802f19064f32017c3cb07b642b4a78837a8053095407180430052019407380d300f6026404d8081010e185c01785af00a22ea48569483012a040492f83db024e00f4041402f8c2e1cb403280990d42045406f902d0ef6018c477805b013e00bc64684f70fea2ea2043c07b0102010c39680d3013619fc02890ad29060f6c093822480f7001c02180e70e061a840148051215a06841ed805901ae2782024c61d012100a60148043822a01da014c0d301820f2c069806500f619fc0218f391722023c1ed8049005202ca024c10b04aa1d6c30b86230c3a033404386930e2e4c1c0244043811e1a841e580d301ce019403d872107b6403c47888a32f22213433f84d5016604540008255094201fc046952b01b6012c09a8042811b1a84390900f11de224c40d862d0e060e3c13283c31062045420280b5017e02f417b8119048101fea41805080f7045403f809901362f0c350847f0cfe13548c485951752213445195f9268a5e4403d861705ae049c66f828b011a09f401782c92439039e0358ab3022a02e43e588db1ed24f3455b405b8e2e0f2c983805a81c754ac02840b987b6023e8568050808b230455680d3008a01640368f18808b19ec55986231182011404783b901c645fc2f88419038612dc0c884d105ae190445887a90171038e1dc867b107a238405cc76100d5025e015801a811b493c14996e104fd00d6058803500365494028403581620144a9280510272018405888cd00ee1a840568103001a038c04880350ef623bc44995fd008100d62d7804b25de050c2d1850d03a900ae02880dd006a0234015801900b2025a00cc05907d60254177867d07b6006477082d914124e7c47687a9262a03cc08f409785de025c770402b811a00d406e83db00a20fbc1fa802b0f3a04e45ac8ae30b4a2d1a015c05900a2588c01a805101ba023405c80f300a20fbc0d095710ba62d142aa867d00561a8465e8b4a805700ac5b081ef16d902e61f7867d07b602e4ab880d1168a2d4434f805902721b9c89b88e311b6228c7b486bd208e08cc5bb40b989a2) (q (ReplayFast.packedGroup 6 0x2304009400181ba05bc008800b001a0004028800f171e249c366847f2c5a16ac00a893e801f01440058001001e05bc008801714421b3423f962d0b56287c0708a22802f03cc0288001001e05bc008801d002e007c010847f2c5a0164039820f0271008602c8139041e015200fc6a102de0044005867d00420edc384801e8043002c366847f2c5a16ac5d0401f975e323c5cf401d8002003c0b780110016104c1e0809d0d9a16ac555401781e6014400780590272001e108800711a90006007800d02de00445dd8b9d00a228bc00b8bad001603cc55b83c10001005e0058a2f01e62adc7c488db1f5a417c471847f227e166c5e381350342005c10780652a51005e0058a2f0cfa29c41778ff70d46091c411400f801a05bc008800b0cfa1d34014800f1776254c4aa8b9d16b211fc079802f156e1c2417d876111c2236c82f8051002e2eb427b913f0b3656e45e3813517b20684018821904421ed200bc00f001a2e7401480f300162d6401780510003438427e873f2a0e0424000801d0a99003e014816f001619f400b801f15522d2c0078c9b14c60944028800b0cfa4c6446d8f6911c2224c47188a3113e326c53187090d420fd4b128bb30bba1ca4846864709e2008439f9143176d00865cf85330c12535a00fc01700161a8401480110cfa1b3463685ab00a2007c5a48aa7174218c464d81a115e629841fa95c104a25b8ca6b813d0042028200fc00b0cfa0034014801700221a846368051003e1b342d5802301c22aac57b806f1339008ea8380ad178603b431085f6803f2a945a38b8d0c62326c03c8af0802f002c350800d02de00440798b8f124e1b3463685ab127e014400acb8d034200ec5ca8a8f1731003600a84f5001a002c33e931500a20684470885b0e0e145c2aa80590ba5005600a800b0cfa4c5446d8f6911c6228c006816f17761a8436082d7002e2e7c3958051202206841ed801f041e5a84b7196f90dbe008610080fd01c9007e1ed8cc71d7a42b45a54017801619f4008931511c600540b78017176607445db40179146002c33e816f177658f4bc7401582de0054268800b0cfa4c54470885b001a1c1c00b8037173e13cc02881a12c11005e0b7801509a200345d9800b00a206842e8855518022eda00ac011002a002c64591a308fe134433e931511c6228c44f88db001a14440b7805917c6438400b8bd9003e1ab439e88510086068408186bb0ba23b8493b9194802f12644aa800b0cfa1d34afa9493002e561415086b514e10056008800b0cfa4c5446d905f2aee04d427a84d11ed22384449885b001a1c1c288856900a206842e885550a2a106400a81a1006e0d7401183db031254a405280208047002c9e6845917a900860d083db2af6577415f8024802b016426881a10ba215540058ba9010a1c849e686f107b61aec0c495290ece3b82006c511190e002c33e8011262a23943d5851102de1e7426a8c9710b200340288cff00c500360538c8b1f322e7a005c051000601640208077002a03cc03587030016008c01c88f121d6228c0108035001a4d1400888c101960354034400d801614a402086170c3a0032010c04100ee002c011803911de224c294801501e601ac38180208047002c00a805900ae4ca40284021817a001c3ea95eb0c2e003603880908017010400a80f300d61c0c03b87210d42016406480bf001a008402b807f11de224c0118745001600d4014807d004e0bec38187210e9e13dc02d81c700a204d40d0803c8047185c00a80410c46032c89a801100ee1a84006802100ae01fc47780f300d601640b7804b0cd204d401181390162083c028402389ee015c02087210e9e032405f802903b21f4403e8431038e03bc01e4021801a010400a80f300d61c0c03b872100b215742d69607189a23bc47680cb112640d438b880900ba086c00580110c2e187401a8023005a0244a2081d9009a2a4c97094172c41005603b804100c2008402b8049001a00542d6861700a5012603080410042015c03b8721007223bc44990bf0de6185c92f80908073291c02581511ee90086030804100ee1a8402c8081279a01fc1ed800d00a2012401c88d10042227c04886e1016200a407a408180c201dc477889301020124006408180c20104b1b801480930104380872100b200e42aa802100921d0a01ccfbb00a1005603080770d4200e400a801100fe23b481a9071004d01fe87d802680730184020886d004f05bc0254015808201dc02c86230c3a032c0488691004e321c00a802901621abc06c90d300a1005602c8015256a00d2013c0410c3a024431180cb00c2156427985290e021c843a780590b6616b4b03857f11de23b44798d1b10ca224c86587a9029a00e417b8093009600d4970804f2d8a02d403580b7004e01f2038d25f001901a6079806b0bde466c20c816701850176079806b0e0631343a1933d019500ce2d9805c800b16cc2c58004802716cc5ac8105156e2f4438482fb0bb61a0c88088e311b643ac451805100121e740098bd9006629c404482190b223d62019c8db20be238c451825101a22eb401988b51606193cb124013820e004c98f801109a210648ed406587b63372031c01109aa16cc0388f4901ee152c48e8438807b17842ef971b194500c62f085df193e5d0c658402d801a44fc0254011801203745c5800902de) (ReplayFast.packedGroup 4 0x23c447687a9001e2a940028012801f1ea40058f89001e287200ec00b00062e8408e80bb1555005e0058015000603cc00b8ba113e22e4200bc0f30002121400592b509c601b400b80c504b605848b14015822a002c33e8bad002a03cc5ce931511c2216c00e4017822a41b400c4015822a00040018bc7256a28bc271800b156e3e2447187fb002a005a00ed5ad17c5005e08a8001001603ec55b869103820f0496e878914e1005600092b5022a28bc00580f322922adc5e88a9117c5003e3d4800b00024ad40799149000a280c51281e114550016005872b01e600048a48b2d18e21a847c48aad1d5601ea001c00100a2000c0928141000a402c68c80a907de08c40678188800701440068003001e2d62009c001008a280a006c00100a20034008c4e300e900360288003071e002c0068013002a00440578017008e2eb200bc003015a438200ac58b00061e7409c8b9d127e00ca009c05100061e741c7800d0272004c5c8400d80a2000c3ce8001001619f40068bc700262e4407980451a4e326c5f58a64802701440018bc7071e002c33e931513e2236c5d08f690e362bdc05680ab0c42411c5df400d80a2000c1c7800b001a00440098be321c2089c1684013800600ca008c0510006003a006c003001a003e2d58032801b00040058b9d01e6))) (q (ReplayFast.packedGroup 3 0x19f45db8345001a0c741de8c9b2632006c2fb8a6311c601441ed8251113e228cb12800e801b000c5db800b001a238c3e5400d80060edc5c780dd068a2aa41848bbb176e1c8400586fd000a227c451800d14420154b678051012e23844499693001f1b845d9400d80062edc000800b0cfa013c1e88bb12e1a172c64081db198d001e02c8054800b000c0b78b4a80070004001800d000a2d340088050800b00140078059000e0142007c00b0052003cac68050801f045400c8050800b04542c580010016121400a801701a600742718005143e2a9c7c488db1ed21ff4428906d00e5001600080d300161a844f890fb0b5e) (q (ReplayFast.packedGroup 2 0x4005867d17762884350800715ea1cb42098aa90e123e248d388e3028a43ac01f90d306be1b9402f94cb17622b1c8cd8bb30c2e1abc033400f805658a2003c005000600340289525000d0036014800582de037400280030002002c5dd800d0f3a4ad45108a891f8e0142006c0dd00062eec35080050016) (ReplayFast.packedGroup 0 0x48001000a5a3c002800d00a2003c0a081150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38957 : (runProg 6 (evenMask 217) (s38957,get4 s38957 0) p38957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h74 h78 h96 h103 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s38957 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z948,Z5073,Z948,Z948⟩,⟨(R Z1602 u96 96),(R Z5704 u120 120),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2613,Z7347,Z2613,Z2613⟩⟩,⟨⟨(R Z250 u14 14),Z3756,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1110,Z5283,Z1110,Z1110⟩,⟨(R u53 Z1888 53),Z6046,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2757 53),(R (R Z7562 u46 46) u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z529,(R (R Z4201 u32 32) u96 96),Z529,Z529⟩,⟨(R u57 Z1250 57),(R (R Z5441 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2117 121),Z6634,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2949 57),(R Z7726 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z748,(R Z4724 u124 124),Z748,Z748⟩,⟨(R Z1415 u32 32),(R (R Z5592 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2290,Z6904,Z2290,Z2290⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R (R Z5119 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1729,Z5797,Z1729,Z1729⟩,⟨Z2673,(R (R Z7419 u46 46) u110 110),Z2673,Z2673⟩⟩,⟨⟨(R u103 Z317 103),Z3792,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1130,(R (R Z5327 u32 32) u96 96),Z1130,Z1130⟩,⟨(R Z1946 u46 46),Z6286,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2808 53),(R Z7626 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R Z4372 u32 32) u96 96),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1290,(R Z5485 u124 124),Z1290,Z1290⟩,⟨Z2176,(R (R Z6694 u46 46) u110 110),Z2176,Z2176⟩,⟨(R u57 Z3000 57),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z788 78),(R Z4954 u15 15),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1472,(R (R Z5618 u32 32) u96 96),Z1472,Z1472⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7036 u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3317⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3644,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),(R Z5189 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1787 u39 39),Z5831,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2721 53),Z7462,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3839,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1165,(R Z5359 u120 120),Z1165,Z1165⟩,⟨(R u103 Z2016 103),Z6394,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2883 u64 64),Z7646,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4447 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1344,(R Z5507 u124 124),Z1344,Z1344⟩,⟨Z2219,Z6773,Z2219,Z2219⟩,⟨Z3072,(R (R Z7833 u46 46) u110 110),Z3072,Z3072⟩⟩,⟨⟨Z859,(R (R (R Z4986 u15 15) u32 32) u96 96),Z859,Z859⟩,⟨Z1518,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1518,Z1518⟩,⟨(R (R Z2477 u46 46) u64 64),Z7227,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3716,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),(R Z5865 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),Z7504,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3876,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1198,(R Z5414 u120 120),Z1198,Z1198⟩,⟨(R u103 Z2057 103),Z6514,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2932 121),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R Z4608 u120 120),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1378,Z5550,Z1378,Z1378⟩,⟨Z2250,(R Z6828 u64 64),Z2250,Z2250⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z913 u66 66),(R Z5037 u15 15),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1568,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7268 u46 46) u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3548,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,(R (R Z5089 u32 32) u96 96),Z956,Z956⟩,⟨(R u1 Z1663 1),(R Z5764 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z7371,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z263 78),Z3761,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1117,Z5290,Z1117,Z1117⟩,⟨(R u117 Z1905 117),Z6078,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2761 53),Z7582,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z538,(R (R Z4261 u32 32) u96 96),Z538,Z538⟩,⟨(R u121 Z1265 121),Z5448,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z6654,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R (R Z7731 u64 64) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z755 u111 111),(R Z4915 u15 15),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5596 u32 32) u96 96),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2294 u124 124),(R (R Z6942 u46 46) u110 110),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R Z3258 u111 111)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3593,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1743,(R Z5804 u124 124),Z1743,Z1743⟩,⟨Z2680,Z7428,Z2680,Z2680⟩⟩,⟨⟨(R u103 Z327 103),Z3805,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1146,(R (R Z5344 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1954,Z6305,Z1954,Z1954⟩,⟨(R u53 Z2821 53),(R (R Z7631 u64 64) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R (R Z4431 u32 32) u96 96),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨(R Z1312 u10 10),(R Z5491 u124 124),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2189,(R Z6702 u111 111),Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z7806,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4963 u15 15) u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1479,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1479,Z1479⟩,⟨Z2402,Z7192,Z2402,Z2402⟩,Z3331⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3671,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R (R Z5209 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z1802 103),(R Z5839 u120 120),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2725 53),(R (R Z7470 u46 46) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3858,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1172,Z5381,Z1172,Z1172⟩,⟨(R u103 Z2026 103),Z6430,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2916 57),Z7658,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1349,(R (R Z5512 u32 32) u96 96),Z1349,Z1349⟩,⟨(R Z2236 u111 111),Z6787,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3076,(R (R (R Z7839 u46 46) u64 64) u110 110),Z3076,Z3076⟩⟩,⟨⟨Z882,(R (R (R Z4990 u15 15) u32 32) u96 96),Z882,Z882⟩,⟨Z1533,(R (R Z5638 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2498,Z7236,Z2498,Z2498⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3725,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1087,(R (R Z5242 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u68 Z1848 68),(R Z5871 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),(R Z7511 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3880,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1209,Z5425,Z1209,Z1209⟩,⟨(R u103 Z2065 103),Z6526,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2936 121),(R (R Z7693 u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z4624,(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1388,Z5560,Z1388,Z1388⟩,⟨Z2258,Z6837,Z2258,Z2258⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z917,(R (R Z5043 u15 15) u120 120),Z917,Z917⟩,⟨Z1590,Z5665,Z1590,Z1590⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7285,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z966,Z5095,Z966,Z966⟩,⟨(R u65 Z1694 65),(R Z5776 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,(R (R Z7393 u46 46) u110 110),Z2661,Z2661⟩⟩,⟨⟨(R Z277 u66 66),Z3776,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1121,(R Z5299 u120 120),Z1121,Z1121⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6100 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2785 117),(R Z7596 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z544,(R (R Z4320 u32 32) u96 96),Z544,Z544⟩,⟨(R u121 Z1274 121),Z5453,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,(R Z6670 u64 64),Z2136,Z2136⟩,⟨(R u121 Z2977 121),Z7746,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4927 u15 15),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1448,(R (R Z5610 u32 32) u96 96),Z1448,Z1448⟩,⟨Z2310,(R (R Z7012 u46 46) u110 110),Z2310,Z2310⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3602,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),Z5131,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1752,Z5809,Z1752,Z1752⟩,⟨Z2689,Z7434,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z339 4),Z3827,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1154,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1154,Z1154⟩,⟨(R Z1972 u110 110),(R (R Z6333 u46 46) u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7636,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4436 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1327,(R Z5499 u120 120),Z1327,Z1327⟩,⟨Z2198,Z6716,Z2198,Z2198⟩,⟨(R u57 Z3014 57),(R (R Z7816 u64 64) u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4975 u15 15) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1496,(R (R Z5626 u32 32) u96 96),Z1496,Z1496⟩,⟨(R (R Z2426 u15 15) u39 39),Z7204,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3351⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3690,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1053 117),Z5220,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1815,(R (R Z5847 u120 120) u124 124),Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R (R Z7479 u46 46) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3862,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1179,Z5403,Z1179,Z1179⟩,⟨Z2030,Z6473,Z2030,Z2030⟩,⟨(R u57 Z2921 57),(R Z7666 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z638,(R (R Z4464 u32 32) u96 96),Z638,Z638⟩,⟨Z1361,(R (R Z5516 u32 32) u96 96),Z1361,Z1361⟩,⟨(R Z2240 u111 111),Z6798,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z895,(R (R Z5017 u15 15) u120 120),Z895,Z895⟩,⟨(R u78 Z1543 78),(R (R Z5642 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R Z7244 u46 46) u110 110),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3733,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1098,(R (R Z5246 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u68 Z1857 68),Z5974,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),Z7523,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 (R u74 Z479 74) 78),Z3884,(R u78 (R u74 Z479 74) 78),(R u78 (R u74 Z479 74) 78)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5433 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2083,Z6562,Z2083,Z2083⟩,⟨(R u121 Z2941 121),Z7706,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z732,Z4644,Z732,Z732⟩,⟨Z1392,Z5571,Z1392,Z1392⟩,⟨Z2269,(R (R Z6859 u46 46) u110 110),Z2269,Z2269⟩,Z3206⟩,⟨⟨Z930,(R (R (R Z5051 u15 15) u120 120) u124 124),Z930,Z930⟩,⟨Z1594,Z5680,Z1594,Z1594⟩,⟨Z2582,(R Z7292 u64 64),Z2582,Z2582⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R (R Z5102 u32 32) u96 96),Z970,Z970⟩,⟨Z1712,(R (R Z5783 u120 120) u124 124),Z1712,Z1712⟩,⟨Z2667,Z7405,Z2667,Z2667⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3784,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1126,Z5305,Z1126,Z1126⟩,⟨Z1928,(R Z6222 u111 111),Z1928,Z1928⟩,⟨(R u117 Z2789 117),Z7616,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4356 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1280 121),(R Z5477 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u10 10) u46 46),Z6682,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u121 Z2981 121),(R (R (R Z7765 u46 46) u64 64) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4945 u15 15),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1459,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1459,Z1459⟩,⟨(R Z2319 u46 46),(R (R (R Z7031 u46 46) u110 110) u111 111),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5168 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1762 u66 66),(R Z5814 u124 124),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R (R Z2714 u120 120) u124 124),Z7442,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3832,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1160,Z5355,Z1160,Z1160⟩,⟨(R u103 Z2004 103),(R Z6345 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2866,(R Z7640 u111 111),Z2866,Z2866⟩⟩,⟨⟨Z619,(R (R Z4441 u32 32) u96 96),Z619,Z619⟩,⟨Z1336,(R (R Z5503 u120 120) u124 124),Z1336,Z1336⟩,⟨Z2212,Z6752,Z2212,Z2212⟩,⟨(R u121 Z3038 121),(R Z7826 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4982 u15 15) u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1500,(R (R Z5630 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2463,Z7219,Z2463,Z2463⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3708,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1062 117),Z5228,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1827 4),Z5856,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3868,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1186,Z5407,Z1186,Z1186⟩,⟨Z2047,(R Z6490 u64 64),Z2047,Z2047⟩,⟨(R u57 Z2928 57),(R (R Z7678 u46 46) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z651,(R Z4576 u120 120),Z651,Z651⟩,⟨Z1368,(R (R Z5520 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2245,Z6818,Z2245,Z2245⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z903,(R Z5029 u15 15),Z903,Z903⟩,⟨(R Z1548 u96 96),(R (R Z5646 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2506 u110 110),Z7251,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3443⟩⟩,⟨⟨⟨Z225,Z3739,Z225,Z225⟩,⟨Z1104,(R Z5274 u124 124),Z1104,Z1104⟩,⟨(R u68 Z1863 68),(R (R Z6013 u46 46) u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,Z7540,Z2753,Z2753⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4071 u15 15) u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u57 Z1239 57),(R (R Z5437 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),Z6606,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2945 121),(R Z7717 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z737,Z4692,Z737,Z737⟩,⟨Z1403,(R (R Z5588 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2275,(R (R (R Z6878 u46 46) u110 110) u111 111),Z2275,Z2275⟩,Z3211⟩,⟨⟨Z941,(R (R Z5060 u32 32) u96 96),Z941,Z941⟩,⟨Z1598,(R Z5689 u120 120),Z1598,Z1598⟩,⟨Z2608,Z7314,Z2608,Z2608⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z950,(R (R Z5075 u32 32) u96 96),Z950,Z950⟩,⟨(R Z1603 u96 96),(R Z5705 u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2623,Z7351,Z2623,Z2623⟩⟩,⟨⟨(R Z253 u14 14),Z3758,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1113,Z5284,Z1113,Z1113⟩,⟨(R u53 Z1891 53),Z6050,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2758 53),Z7567,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z531,(R (R Z4203 u32 32) u96 96),Z531,Z531⟩,⟨(R u57 Z1251 57),(R (R Z5442 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2119 121),(R (R Z6638 u46 46) u110 110),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2950 57),(R (R (R Z7727 u46 46) u110 110) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z752,(R Z4906 u15 15),Z752,Z752⟩,⟨(R Z1419 u32 32),(R (R Z5593 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2291 u124 124),Z6906,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3587,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R (R Z5120 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1734,(R Z5798 u120 120),Z1734,Z1734⟩,⟨Z2677,Z7421,Z2677,Z2677⟩⟩,⟨⟨Z321,Z3800,Z321,Z321⟩,⟨Z1132,(R (R Z5340 u32 32) u96 96),Z1132,Z1132⟩,⟨(R Z1948 u46 46),(R Z6289 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2810 53),(R (R (R Z7627 u46 46) u110 110) u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4423 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1299,Z5487,Z1299,Z1299⟩,⟨(R u74 Z2177 74),(R (R (R Z6697 u46 46) u64 64) u110 110),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z3001 57),(R Z7796 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z791,(R Z4959 u15 15),Z791,Z791⟩,⟨Z1473,(R (R Z5619 u32 32) u96 96),Z1473,Z1473⟩,⟨(R (R Z2345 u110 110) u111 111),Z7182,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3319⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3645,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1018,(R Z5191 u124 124),Z1018,Z1018⟩,⟨(R Z1788 u39 39),(R Z5834 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2722 53),(R (R Z7464 u46 46) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3840,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1166,Z5376,Z1166,Z1166⟩,⟨(R u103 Z2022 103),(R Z6398 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2884 u64 64),(R (R Z7648 u46 46) u110 110),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4448 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1346,Z5508,Z1346,Z1346⟩,⟨Z2223,Z6777,Z2223,Z2223⟩,⟨(R Z3073 u64 64),(R Z7836 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z864,(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),Z864,Z864⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R (R Z5635 u32 32) u96 96) u124 124),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7230,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3718,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1070,(R (R Z5239 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u4 Z1836 4),(R Z5866 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),Z7506,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3877,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u32 32),(R (R Z5418 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2058 103),(R (R Z6517 u46 46) u110 110),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2933 121),(R Z7685 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R Z4612 u124 124),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1379,Z5552,Z1379,Z1379⟩,⟨Z2252,Z6831,Z2252,Z2252⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z914 u66 66),(R (R Z5039 u15 15) u124 124),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1571,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7270,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,Z5090,Z958,Z958⟩,⟨(R u1 Z1668 1),(R Z5770 u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2649,Z7375,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z268 78),Z3762,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1118,(R Z5294 u120 120),Z1118,Z1118⟩,⟨(R u117 Z1907 117),Z6082,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),(R (R Z7584 u46 46) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z540,(R (R Z4263 u32 32) u96 96),Z540,Z540⟩,⟨(R u121 Z1268 121),Z5449,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R (R Z6657 u46 46) u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2954 57),(R Z7732 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4917 u15 15) u120 120),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5597 u32 32) u96 96),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2295,(R (R Z6955 u46 46) u110 110),Z2295,Z2295⟩,Z3259⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3594,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1744,Z5805,Z1744,Z1744⟩,⟨Z2681,Z7429,Z2681,Z2681⟩⟩,⟨⟨Z328,Z3806,Z328,Z328⟩,⟨Z1150,(R (R Z5345 u32 32) u96 96),Z1150,Z1150⟩,⟨Z1963,Z6322,Z1963,Z1963⟩,⟨(R u117 Z2843 117),(R Z7632 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R Z4432 u32 32) u96 96),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨(R Z1313 u10 10),Z5493,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2191,(R (R Z6706 u64 64) u111 111),Z2191,Z2191⟩,⟨(R u57 Z3011 57),(R (R (R Z7812 u46 46) u110 110) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z809 u96 96),(R (R (R Z4966 u15 15) u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1485,(R (R Z5623 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2404,Z7196,Z2404,Z2404⟩,Z3337⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3672,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1036 53),Z5215,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z1803 103),Z5841,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2726 53),(R (R Z7475 u46 46) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3859,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1176,(R Z5386 u120 120),Z1176,Z1176⟩,⟨(R (R u103 Z2027 103) u111 111),Z6442,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u57 Z2917 57),Z7661,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1352,(R (R Z5513 u32 32) u96 96),Z1352,Z1352⟩,⟨(R Z2237 u111 111),(R (R Z6789 u46 46) u110 110),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3078 u64 64),(R Z7840 u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z885,(R Z4995 u15 15),Z885,Z885⟩,⟨(R u78 Z1534 78),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2499,Z7238,Z2499,Z2499⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3727,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1088,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1088,Z1088⟩,⟨(R u68 Z1851 68),(R Z5872 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),Z7514,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 (R u74 Z472 74) 78),Z3881,(R u78 (R u74 Z472 74) 78),(R u78 (R u74 Z472 74) 78)⟩,⟨Z1211,(R Z5427 u120 120),Z1211,Z1211⟩,⟨Z2067,(R Z6530 u64 64),Z2067,Z2067⟩,⟨(R u121 Z2937 121),(R Z7696 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4632,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1389,Z5564,Z1389,Z1389⟩,⟨Z2259,Z6842,Z2259,Z2259⟩,Z3197⟩,⟨⟨Z922,(R (R Z5044 u15 15) u124 124),Z922,Z922⟩,⟨Z1591,(R Z5669 u124 124),Z1591,Z1591⟩,⟨Z2560,(R (R (R Z7287 u46 46) u110 110) u111 111),Z2560,Z2560⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,Z5096,Z967,Z967⟩,⟨(R u65 Z1700 65),(R Z5779 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,(R (R (R Z7394 u46 46) u64 64) u110 110),Z2663,Z2663⟩⟩,⟨⟨Z281,Z3778,Z281,Z281⟩,⟨Z1123,(R Z5300 u124 124),Z1123,Z1123⟩,⟨(R u117 Z1914 117),Z6185,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2786 117),Z7599,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z546,Z4333,Z546,Z546⟩,⟨(R u121 Z1276 121),(R Z5470 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2138,(R (R Z6673 u46 46) u110 110),Z2138,Z2138⟩,⟨(R u121 Z2978 121),(R (R Z7755 u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4936 u15 15),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1450,(R (R Z5611 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2313,(R (R Z7023 u46 46) u110 110),Z2313,Z2313⟩,Z3293⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3611,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5134 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1755,Z5810,Z1755,Z1755⟩,⟨Z2695,Z7436,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z340 4),Z3828,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1155,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1155,Z1155⟩,⟨(R Z1974 u110 110),(R (R Z6334 u46 46) u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2847 117),Z7637,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4437 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u74 Z1328 74),(R Z5500 u124 124),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2200,Z6719,Z2200,Z2200⟩,⟨(R u57 Z3015 57),(R (R Z7819 u46 46) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z833,(R (R Z4976 u15 15) u124 124),Z833,Z833⟩,⟨Z1497,(R (R Z5627 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2454,Z7207,Z2454,Z2454⟩,Z3352⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3691,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),Z5221,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1818,(R Z5849 u120 120),Z1818,Z1818⟩,⟨(R u53 Z2731 53),(R Z7480 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3863,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1180,(R Z5404 u120 120),Z1180,Z1180⟩,⟨Z2042,(R (R Z6477 u46 46) u110 110),Z2042,Z2042⟩,⟨(R u57 Z2922 57),(R Z7672 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z639,(R (R Z4465 u32 32) u96 96),Z639,Z639⟩,⟨Z1363,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1363,Z1363⟩,⟨(R Z2241 u111 111),Z6800,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7847 u64 64) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z897,(R Z5023 u15 15),Z897,Z897⟩,⟨Z1544,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1544,Z1544⟩,⟨(R (R Z2503 u110 110) u111 111),Z7246,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3735,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1099,Z5256,Z1099,Z1099⟩,⟨(R u68 Z1859 68),Z5982,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),Z7525,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 (R u74 Z485 74) 78),Z3885,(R u78 (R u74 Z485 74) 78),(R u78 (R u74 Z485 74) 78)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5434 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2086 57),Z6582,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),(R (R Z7708 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z733,Z4656,Z733,Z733⟩,⟨Z1393,Z5572,Z1393,Z1393⟩,⟨Z2270,Z6861,Z2270,Z2270⟩,(R Z3207 u110 110)⟩,⟨⟨Z935,(R (R Z5053 u15 15) u120 120),Z935,Z935⟩,⟨Z1595,Z5681,Z1595,Z1595⟩,⟨Z2585,Z7301,Z2585,Z2585⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R (R Z5115 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1720,(R Z5786 u124 124),Z1720,Z1720⟩,⟨Z2668,(R (R Z7407 u46 46) u110 110),Z2668,Z2668⟩⟩,⟨⟨Z310,Z3786,Z310,Z310⟩,⟨Z1127,Z5306,Z1127,Z1127⟩,⟨Z1931,Z6238,Z1931,Z1931⟩,⟨(R Z2805 u120 120),(R Z7617 u64 64),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z563 4),Z4364,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1282,(R Z5478 u124 124),Z1282,Z1282⟩,⟨(R (R Z2162 u10 10) u46 46),(R Z6685 u64 64),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨(R u121 Z2982 121),(R (R Z7767 u64 64) u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4948 u15 15) u120 120),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1464,(R (R Z5615 u32 32) u96 96),Z1464,Z1464⟩,⟨(R Z2320 u46 46),(R (R Z7032 u46 46) u110 110),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5179 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1763 u66 66),(R Z5815 u124 124),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2716 u124 124),Z7445,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3833,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1161,Z5356,Z1161,Z1161⟩,⟨(R u103 Z2007 103),Z6350,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2878,Z7641,Z2878,Z2878⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4443 u32 32) u96 96),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1341,(R Z5504 u120 120),Z1341,Z1341⟩,⟨Z2213,Z6753,Z2213,Z2213⟩,⟨(R u121 Z3039 121),(R (R Z7828 u46 46) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4983 u15 15) u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1505,(R (R Z5631 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2472,Z7220,Z2472,Z2472⟩,Z3359⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3710,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1064 117),Z5233,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),(R Z5859 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),(R (R Z7487 u64 64) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3873,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1189,(R Z5408 u120 120),Z1189,Z1189⟩,⟨Z2050,Z6497,Z2050,Z2050⟩,⟨(R u57 Z2929 57),(R Z7679 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z4584,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1373,Z5526,Z1373,Z1373⟩,⟨Z2247,Z6821,Z2247,Z2247⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7851 u46 46) u64 64) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z905,(R (R Z5032 u15 15) u120 120),Z905,Z905⟩,⟨Z1553,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7253 u46 46) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3445⟩⟩,⟨⟨⟨Z228,Z3741,Z228,Z228⟩,⟨Z1105,Z5278,Z1105,Z1105⟩,⟨(R u68 Z1864 68),(R (R Z6014 u46 46) u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),Z7544,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4072 u15 15) u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5438 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),(R (R Z6613 u46 46) u110 110),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2946,(R (R Z7719 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨Z739,Z4707,Z739,Z739⟩,⟨Z1404,(R (R Z5589 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2279,(R (R Z6879 u46 46) u110 110),Z2279,Z2279⟩,(R Z3232 u64 64)⟩,⟨⟨Z944,Z5063,Z944,Z944⟩,⟨Z1599,Z5696,Z1599,Z1599⟩,⟨Z2609,Z7326,Z2609,Z2609⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3543,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z952,Z5081,Z952,Z952⟩,⟨(R Z1604 u96 96),(R Z5757 u120 120),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2634,(R Z7352 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R Z254 u14 14),Z3759,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1114,(R Z5288 u120 120),Z1114,Z1114⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6058,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2759 53),(R (R Z7574 u46 46) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z532,(R (R Z4204 u32 32) u96 96),Z532,Z532⟩,⟨(R u57 Z1253 57),Z5445,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2121 121),(R Z6642 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2951 57),(R (R Z7728 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z753 u111 111),(R (R (R Z4908 u15 15) u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1441 u96 96),(R (R (R Z5594 u32 32) u96 96) u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2292 u124 124),Z6934,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3244⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3589,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u4 Z984 4),(R (R Z5121 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1736,(R Z5799 u124 124),Z1736,Z1736⟩,⟨Z2678,Z7423,Z2678,Z2678⟩⟩,⟨⟨(R u103 Z322 103),Z3801,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1134,(R (R Z5342 u32 32) u96 96),Z1134,Z1134⟩,⟨(R Z1949 u46 46),Z6301,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2817 53),(R (R (R Z7629 u46 46) u64 64) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4424 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1310,Z5489,Z1310,Z1310⟩,⟨(R u74 Z2178 74),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u57 Z3002 57),Z7801,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z793,(R Z4960 u15 15),Z793,Z793⟩,⟨Z1474,(R (R Z5620 u32 32) u96 96),Z1474,Z1474⟩,⟨(R Z2346 u110 110),Z7186,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3321⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3647,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1023,(R (R Z5195 u32 32) u96 96),Z1023,Z1023⟩,⟨(R Z1790 u39 39),(R Z5835 u124 124),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2723 53),Z7466,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3841,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1167,(R Z5378 u120 120),Z1167,Z1167⟩,⟨(R (R u103 Z2024 103) u111 111),Z6402,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R Z2885 u64 64),(R Z7651 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4451 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1347,(R (R Z5509 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2224,Z6781,Z2224,Z2224⟩,⟨(R Z3074 u64 64),(R (R (R Z7837 u46 46) u110 110) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z873,(R (R (R (R Z4988 u15 15) u32 32) u96 96) u124 124),Z873,Z873⟩,⟨Z1531,(R (R Z5636 u32 32) u96 96),Z1531,Z1531⟩,⟨(R Z2479 u64 64),Z7232,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3719,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1076,(R (R Z5240 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u4 Z1837 4),(R Z5867 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),(R (R Z7508 u46 46) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3878,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1205,Z5423,Z1205,Z1205⟩,⟨(R u103 Z2060 103),(R (R Z6519 u46 46) u110 110),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2934 121),(R (R Z7686 u64 64) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4616,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1384,Z5553,Z1384,Z1384⟩,⟨Z2254,Z6833,Z2254,Z2254⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z915 u66 66),(R Z5040 u15 15),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5652 u32 32) u96 96),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7279 u46 46) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,Z5093,Z961,Z961⟩,⟨(R u65 Z1689 65),(R Z5771 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R (R Z7384 u46 46) u110 110),Z2658,Z2658⟩⟩,⟨⟨(R u78 Z269 78),Z3763,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1119,Z5297,Z1119,Z1119⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z6086 u46 46) u110 110),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2763 53),Z7586,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z541,(R (R Z4264 u32 32) u96 96),Z541,Z541⟩,⟨(R u121 Z1270 121),(R Z5451 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R (R Z6658 u46 46) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),Z7742,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4924 u15 15) u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5608 u32 32) u96 96),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2306,Z6971,Z2306,Z2306⟩,(R Z3260 u111 111)⟩⟩,⟨⟨⟨Z88,Z3595,Z88,Z88⟩,⟨(R u4 Z990 4),(R (R Z5125 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1746,(R Z5807 u120 120),Z1746,Z1746⟩,⟨Z2683,(R (R Z7430 u46 46) u110 110),Z2683,Z2683⟩⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,⟨Z1151,(R (R Z5346 u32 32) u96 96),Z1151,Z1151⟩,⟨Z1966,Z6325,Z1966,Z1966⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7634,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R Z4433 u32 32) u96 96),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨(R u74 Z1320 74),Z5494,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2194,(R Z6710 u64 64),Z2194,Z2194⟩,⟨(R u57 Z3012 57),(R (R Z7813 u46 46) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z811,(R Z4972 u15 15),Z811,Z811⟩,⟨Z1487,(R (R Z5624 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2407,(R (R Z7198 u46 46) u110 110),Z2407,Z2407⟩,Z3339⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3675,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1038 53),(R Z5218 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1805,(R Z5844 u124 124),Z1805,Z1805⟩,⟨(R u53 Z2727 53),(R Z7476 u111 111),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3860,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1177,(R Z5393 u120 120),Z1177,Z1177⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z6446 u64 64),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u57 Z2918 57),(R (R Z7663 u46 46) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4461 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1355,(R (R Z5514 u32 32) u96 96),Z1355,Z1355⟩,⟨(R Z2238 u111 111),Z6791,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7841 u64 64) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z887,(R Z4996 u15 15),Z887,Z887⟩,⟨Z1535,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1535,Z1535⟩,⟨Z2500,Z7240,Z2500,Z2500⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3729,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1090,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1090,Z1090⟩,⟨(R u68 Z1853 68),Z5954,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),Z7516,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 (R u74 Z473 74) 78),Z3882,(R u78 (R u74 Z473 74) 78),(R u78 (R u74 Z473 74) 78)⟩,⟨(R Z1229 u96 96),(R Z5428 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2071,(R (R Z6553 u46 46) u110 110),Z2071,Z2071⟩,⟨(R u121 Z2938 121),Z7699,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R Z4636 u120 120),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1390,Z5565,Z1390,Z1390⟩,⟨Z2261,(R Z6847 u64 64),Z2261,Z2261⟩,Z3199⟩,⟨⟨Z924,(R (R Z5048 u15 15) u124 124),Z924,Z924⟩,⟨Z1592,Z5674,Z1592,Z1592⟩,⟨Z2576,(R (R Z7288 u46 46) u110 110),Z2576,Z2576⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z968,Z5097,Z968,Z968⟩,⟨(R u65 Z1703 65),(R Z5780 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,(R Z7397 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3780,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1124,(R Z5303 u120 120),Z1124,Z1124⟩,⟨(R u117 Z1917 117),Z6206,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2787 117),Z7600,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4336,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1277 121),Z5473,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2157 u46 46),(R (R Z6674 u46 46) u110 110),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2979 121),(R Z7762 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4937 u15 15),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1453,(R (R Z5612 u32 32) u96 96),Z1453,Z1453⟩,⟨(R Z2316 u46 46),Z7025,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3613,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),Z5156,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1760 u66 66),(R (R Z5811 u120 120) u124 124),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2696,Z7438,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z341 4),Z3829,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1157,(R (R Z5350 u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z1975 u110 110),(R Z6337 u111 111),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7638,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z599,(R (R Z4439 u32 32) u96 96),Z599,Z599⟩,⟨(R u74 Z1331 74),Z5501,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2207,Z6725,Z2207,Z2207⟩,⟨(R u121 Z3036 121),(R Z7820 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4979 u15 15) u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1498,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1498,Z1498⟩,⟨Z2459,Z7209,Z2459,Z2459⟩,Z3353⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3692,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1822 4),(R Z5854 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),(R (R (R Z7483 u46 46) u110 110) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z384,Z3864,Z384,Z384⟩,⟨Z1181,(R Z5405 u124 124),Z1181,Z1181⟩,⟨Z2044,(R (R Z6478 u46 46) u110 110),Z2044,Z2044⟩,⟨(R u57 Z2926 57),(R (R Z7674 u46 46) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z640,(R (R Z4467 u32 32) u96 96),Z640,Z640⟩,⟨Z1364,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1364,Z1364⟩,⟨Z2242,(R Z6805 u64 64),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7848 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z899,(R (R Z5025 u15 15) u120 120),Z899,Z899⟩,⟨(R u78 Z1545 78),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z7247 u64 64),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3737,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1100,Z5268,Z1100,Z1100⟩,⟨(R u68 Z1860 68),Z6002,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),(R Z7530 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u74 (R Z490 u66 66) 74),Z3886,(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5435 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u57 Z2089 57),(R Z6597 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2943 121),Z7710,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z734,Z4668,Z734,Z734⟩,⟨Z1394,(R Z5583 u120 120),Z1394,Z1394⟩,⟨Z2272,Z6872,Z2272,Z2272⟩,(R Z3208 u110 110)⟩,⟨⟨Z938,(R (R Z5054 u15 15) u124 124),Z938,Z938⟩,⟨Z1596,(R Z5683 u120 120),Z1596,Z1596⟩,⟨Z2599,(R (R Z7303 u46 46) u110 110),Z2599,Z2599⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3579,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R (R Z5117 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1724,Z5791,Z1724,Z1724⟩,⟨Z2671,Z7409,Z2671,Z2671⟩⟩,⟨⟨Z315,Z3787,Z315,Z315⟩,⟨Z1128,(R Z5310 u124 124),Z1128,Z1128⟩,⟨Z1937,Z6250,Z1937,Z1937⟩,⟨Z2806,(R (R Z7619 u46 46) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z564 4),Z4367,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1288,Z5480,Z1288,Z1288⟩,⟨Z2164,(R Z6686 u64 64),Z2164,Z2164⟩,⟨(R Z2998 u124 124),Z7774,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4952 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1469,(R (R Z5616 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2321,(R (R (R Z7033 u46 46) u64 64) u110 110),Z2321,Z2321⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),Z5182,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1764 u66 66),(R Z5819 u120 120),(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7447,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3835,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1163,Z5357,Z1163,Z1163⟩,⟨(R u103 Z2010 103),Z6354,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2880 u64 64),Z7643,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4444 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1342,(R Z5505 u120 120),Z1342,Z1342⟩,⟨Z2215,Z6758,Z2215,Z2215⟩,⟨(R u121 Z3040 121),(R (R Z7831 u64 64) u111 111),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4984 u15 15) u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1507,(R (R Z5632 u32 32) u96 96),Z1507,Z1507⟩,⟨(R (R Z2475 u46 46) u64 64),Z7221,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3712,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),(R Z5860 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),(R Z7488 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3874,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1192,(R Z5409 u124 124),Z1192,Z1192⟩,⟨(R Z2052 u39 39),Z6510,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2930 121),(R (R (R Z7682 u46 46) u110 110) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4592,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1374,Z5530,Z1374,Z1374⟩,⟨Z2248,Z6823,Z2248,Z2248⟩,⟨Z3158,(R (R Z7852 u64 64) u111 111),Z3158,Z3158⟩⟩,⟨⟨Z908,(R (R Z5033 u15 15) u124 124),Z908,Z908⟩,⟨Z1564,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7256 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3469⟩⟩,⟨⟨⟨Z244,Z3750,Z244,Z244⟩,⟨Z1107,(R Z5281 u120 120),Z1107,Z1107⟩,⟨Z1871,(R Z6026 u64 64),Z1871,Z1871⟩,⟨(R u53 Z2755 53),(R Z7554 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z525,(R (R Z4139 u32 32) u96 96),Z525,Z525⟩,⟨(R u57 Z1244 57),(R (R (R Z5439 u32 32) u96 96) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2112 121),(R (R Z6614 u46 46) u110 110),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2947 57),Z7721,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z743,Z4708,Z743,Z743⟩,⟨Z1409,(R (R Z5590 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2281,(R (R (R Z6880 u46 46) u64 64) u110 110),Z2281,Z2281⟩,(R Z3233 u64 64)⟩,⟨⟨Z945,(R Z5069 u120 120),Z945,Z945⟩,⟨(R Z1600 u96 96),Z5697,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2610,Z7332,Z2610,Z2610⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3547,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z954,Z5088,Z954,Z954⟩,⟨Z1659,(R Z5758 u124 124),Z1659,Z1659⟩,⟨Z2635,Z7368,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z262 78),Z3760,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1116,(R Z5289 u124 124),Z1116,Z1116⟩,⟨(R u117 Z1903 117),Z6074,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),Z7576,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z535,Z4248,Z535,Z535⟩,⟨(R u57 Z1254 57),Z5447,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2123 121),Z6646,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),(R (R (R Z7729 u46 46) u64 64) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4914 u15 15),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R (R Z5595 u32 32) u96 96) u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2293 u124 124),Z6940,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3246⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5122 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1738,Z5802,Z1738,Z1738⟩,⟨Z2679,Z7426,Z2679,Z2679⟩⟩,⟨⟨(R u103 Z323 103),Z3803,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1135,(R (R Z5343 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z1950 u46 46),Z6302,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2819 53),(R Z7630 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4429 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1311 u10 10),(R Z5490 u120 120),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2183 u110 110),(R (R (R Z6700 u46 46) u64 64) u110 110),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3003 57),(R (R Z7804 u46 46) u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4961 u15 15),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1476,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1476,Z1476⟩,⟨(R Z2347 u111 111),Z7190,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3323⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3651,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),Z5208,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z1796 103),Z5837,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2724 53),Z7468,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3854,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1169,(R Z5379 u124 124),Z1169,Z1169⟩,⟨(R (R u103 Z2025 103) u111 111),Z6422,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u57 Z2914 57),(R (R Z7656 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4452 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1348,(R (R Z5511 u32 32) u96 96),Z1348,Z1348⟩,⟨Z2225,Z6782,Z2225,Z2225⟩,⟨(R Z3075 u64 64),(R (R Z7838 u46 46) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z879,(R (R (R Z4989 u15 15) u32 32) u96 96),Z879,Z879⟩,⟨(R u78 Z1532 78),(R (R Z5637 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2497,(R (R Z7234 u46 46) u110 110),Z2497,Z2497⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3722,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1079,(R (R Z5241 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u4 Z1838 4),(R (R Z5869 u120 120) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),Z7510,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3879,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u32 32),Z5424,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2061 103),(R Z6521 u111 111),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u121 Z2935 121),(R Z7687 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z4619,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1386,Z5557,Z1386,Z1386⟩,⟨Z2256,(R (R Z6835 u46 46) u110 110),Z2256,Z2256⟩,(R Z3183 u46 46)⟩,⟨⟨(R Z916 u66 66),(R Z5042 u15 15),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5663,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7281,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z964,Z5094,Z964,Z964⟩,⟨(R u65 Z1692 65),Z5772,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z7386,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z274 78),Z3775,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1120,Z5298,Z1120,Z1120⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6094,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2784 117),(R Z7587 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z543,(R (R Z4317 u32 32) u96 96),Z543,Z543⟩,⟨(R u121 Z1271 121),Z5452,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2131,Z6666,Z2131,Z2131⟩,⟨(R u57 Z2956 57),(R (R Z7744 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z758,(R Z4925 u15 15),Z758,Z758⟩,⟨Z1447,(R (R Z5609 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2308,(R (R Z6988 u46 46) u110 110),Z2308,Z2308⟩,(R Z3261 u111 111)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5126 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1750,(R Z5808 u124 124),Z1750,Z1750⟩,⟨Z2684,Z7432,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z335 4),Z3826,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1153,(R (R Z5347 u32 32) u96 96),Z1153,Z1153⟩,⟨(R Z1971 u110 110),Z6326,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2845 117),Z7635,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4435 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u74 Z1326 74),(R Z5495 u120 120),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2196,(R Z6712 u64 64),Z2196,Z2196⟩,⟨(R u57 Z3013 57),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4973 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1495,(R (R Z5625 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2413,Z7200,Z2413,Z2413⟩,Z3341⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3677,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1039 53),(R Z5219 u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z1808 103),Z5845,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2728 53),Z7477,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3861,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1178,(R Z5399 u120 120),Z1178,Z1178⟩,⟨(R (R u103 Z2029 103) u111 111),Z6454,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u57 Z2920 57),Z7665,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z637,(R (R Z4463 u32 32) u96 96),Z637,Z637⟩,⟨Z1358,(R (R Z5515 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2239,Z6794,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7843 u46 46) u110 110) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z891,(R Z5014 u15 15),Z891,Z891⟩,⟨(R u78 Z1536 78),(R (R Z5641 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2501 u110 110) u111 111),Z7242,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3730,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1093,(R (R Z5245 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u68 Z1854 68),Z5970,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),Z7520,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 (R u74 Z478 74) 78),Z3883,(R u78 (R u74 Z478 74) 78),(R u78 (R u74 Z478 74) 78)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5431 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2082 u120 120),(R (R Z6554 u46 46) u110 110),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2940 121),(R (R Z7701 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4640 u124 124),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1391,(R Z5568 u120 120),Z1391,Z1391⟩,⟨Z2264,Z6857,Z2264,Z2264⟩,(R Z3205 u110 110)⟩,⟨⟨Z928,(R Z5050 u15 15),Z928,Z928⟩,⟨Z1593,(R Z5677 u124 124),Z1593,Z1593⟩,⟨Z2581,(R (R (R Z7289 u46 46) u64 64) u110 110),Z2581,Z2581⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,Z5101,Z969,Z969⟩,⟨Z1706,Z5782,Z1706,Z1706⟩,⟨Z2666,Z7400,Z2666,Z2666⟩⟩,⟨⟨(R Z304 u39 39),Z3782,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1125,(R Z5304 u124 124),Z1125,Z1125⟩,⟨Z1924,Z6214,Z1924,Z1924⟩,⟨(R u117 Z2788 117),(R (R Z7608 u46 46) u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4348,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1279 121),Z5475,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2159 u10 10) u46 46),(R Z6678 u111 111),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u121 Z2980 121),(R (R Z7764 u46 46) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z4939 u15 15) u32 32) u96 96),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1455,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1455,Z1455⟩,⟨(R Z2318 u46 46),(R (R Z7027 u46 46) u110 110),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3620,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),Z5166,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1761 u66 66),(R Z5813 u120 120),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z7440 u46 46) u110 110),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3830,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1158,(R (R Z5351 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z1976 u110 110),Z6342,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2865,(R (R Z7639 u46 46) u110 110),Z2865,Z2865⟩⟩,⟨⟨Z618,(R (R Z4440 u32 32) u96 96),Z618,Z618⟩,⟨(R u74 Z1334 74),Z5502,(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨Z2210,Z6751,Z2210,Z2210⟩,⟨(R u121 Z3037 121),Z7821,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4981 u15 15) u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1499,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1499,Z1499⟩,⟨Z2461,(R (R Z7211 u46 46) u110 110),Z2461,Z2461⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3707,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),Z5225,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1825 4),Z5855,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),(R (R Z7484 u46 46) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,⟨Z1182,Z5406,Z1182,Z1182⟩,⟨Z2046,Z6486,Z2046,Z2046⟩,⟨(R u57 Z2927 57),Z7676,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z641,(R (R Z4468 u32 32) u96 96),Z641,Z641⟩,⟨Z1367,(R (R Z5519 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2243,Z6812,Z2243,Z2243⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7849 u46 46) u110 110) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z901,(R Z5028 u15 15),Z901,Z901⟩,⟨(R u78 Z1546 78),(R (R Z5645 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2505 u111 111),Z7249,(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3738,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1101,(R Z5273 u120 120),Z1101,Z1101⟩,⟨(R u68 Z1862 68),Z6010,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),Z7531,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z493,(R (R (R Z4069 u15 15) u32 32) u96 96),Z493,Z493⟩,⟨Z1235,(R (R Z5436 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z6598 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),Z7712,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z736,Z4676,Z736,Z736⟩,⟨Z1398,(R Z5585 u124 124),Z1398,Z1398⟩,⟨Z2273,(R (R Z6874 u46 46) u110 110),Z2273,Z2273⟩,(R Z3209 u110 110)⟩,⟨⟨Z940,(R (R Z5055 u15 15) u124 124),Z940,Z940⟩,⟨Z1597,Z5688,Z1597,Z1597⟩,⟨Z2607,Z7312,Z2607,Z2607⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3585,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R (R Z5118 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1726,(R Z5792 u120 120),Z1726,Z1726⟩,⟨Z2672,Z7416,Z2672,Z2672⟩⟩,⟨⟨(R u103 Z316 103),Z3789,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1129,(R (R Z5314 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z1945 u46 46),(R (R Z6277 u46 46) u110 110),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2807 53),(R Z7620 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4371 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1289,(R Z5484 u120 120),Z1289,Z1289⟩,⟨(R u74 Z2166 74),(R (R (R Z6690 u46 46) u110 110) u111 111),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2999,(R Z7790 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z786 78),(R (R (R Z4953 u15 15) u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1471,(R (R Z5617 u32 32) u96 96),Z1471,Z1471⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7035 u64 64) u111 111),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3642,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),Z5186,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1765,Z5823,Z1765,Z1765⟩,⟨(R (R Z2718 u120 120) u124 124),(R (R Z7449 u46 46) u110 110),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3837,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1164,Z5358,Z1164,Z1164⟩,⟨(R u103 Z2013 103),Z6382,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2881 u64 64),Z7644,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4445 u32 32) u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1343,(R Z5506 u124 124),Z1343,Z1343⟩,⟨Z2217,(R (R Z6760 u46 46) u110 110),Z2217,Z2217⟩,⟨(R u121 Z3041 121),(R Z7832 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4985 u15 15) u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1509,(R (R Z5633 u32 32) u96 96),Z1509,Z1509⟩,⟨(R Z2476 u46 46),(R (R Z7223 u46 46) u110 110),(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3373⟩⟩,⟨⟨⟨Z175,Z3713,Z175,Z175⟩,⟨(R u117 Z1067 117),(R (R Z5237 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),(R (R Z5863 u120 120) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),Z7493,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3875,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1195,(R (R Z5412 u120 120) u124 124),Z1195,Z1195⟩,⟨(R Z2053 u39 39),Z6513,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2931 121),(R (R Z7683 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4596,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1375,(R Z5548 u124 124),Z1375,Z1375⟩,⟨Z2249,(R (R Z6825 u46 46) u110 110),Z2249,Z2249⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R Z911 u66 66),(R Z5036 u15 15),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1566,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7259,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3470⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3754,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1108,(R Z5282 u124 124),Z1108,Z1108⟩,⟨(R u53 Z1879 53),(R Z6028 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2756 53),Z7555,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z526,(R (R Z4140 u32 32) u96 96),Z526,Z526⟩,⟨(R u57 Z1248 57),(R (R (R Z5440 u32 32) u96 96) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z6622,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2948 57),(R (R Z7723 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z745,(R Z4720 u120 120),Z745,Z745⟩,⟨Z1410,(R (R Z5591 u32 32) u96 96),Z1410,Z1410⟩,⟨(R Z2289 u124 124),(R Z6883 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R Z3234 u64 64)⟩,⟨⟨Z947,(R Z5070 u124 124),Z947,Z947⟩,⟨(R Z1601 u96 96),Z5701,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2611,Z7335,Z2611,Z2611⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38957 ok38957)
