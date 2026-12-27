import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s23602 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117024657909678192) (lf 155653) (lf 155653)) (node (lf 15906218125) (lf 1035951066443415630) (lf 15906218125) (lf 15906218125)) (node (lf 16711885001) (lf 7231979443291280621590) (lf 16711885001) (lf 16711885001)) (lf 3178765)) (node (node (lf 1171595) (lf 123151745400860) (lf 1171595) (lf 1171595)) (node (lf 99517816152213) (lf 1044959917650018318) (lf 99517816152213) (lf 99517816152213)) (node (lf 66527500755045) (lf 7674701309857208188966) (lf 66527500755045) (lf 66527500755045)) (lf 3457359)) (node (node (lf 117657878806662) (lf 8855473077860397006892) (lf 117657878806662) (lf 117657878806662)) (node (lf 139650796044462) (lf 15235416144) (lf 139650796044462) (lf 139650796044462)) (lf 8523735087) (lf 3359103)) (node (node (lf 56628540153895) (lf 9150611980239078457396) (lf 56628540153895) (lf 56628540153895)) (node (lf 12322920481182758551566) (lf 7305658328797149446158) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8121147479) (lf 1080962875541815348))) (node (node (node (lf 1597579) (lf 1035922479140667420) (lf 1597579) (lf 1597579)) (node (lf 131403519221927) (lf 9372081014206750490710) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332287299617) (lf 127553416003606) (lf 53332287299617) (lf 53332287299617)) (lf 3440927)) (node (node (lf 783705509597364358) (lf 1080987063388209180) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 66524279136309) (lf 15234940950) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904835899561) (lf 11811913776) (lf 136904835899561) (lf 136904835899561)) (lf 3318163)) (node (node (lf 12416393365) (lf 1080959575597170734) (lf 12416393365) (lf 12416393365)) (node (lf 1614019) (lf 5903633720499123699724) (lf 1614019) (lf 1614019)) (lf 13577312605488510795824) (lf 95666571690012)) (node (node (lf 3825541159) (lf 123151745400886) (lf 3825541159) (lf 3825541159)) (node (lf 132506252353737) (lf 114358739402766) (lf 132506252353737) (lf 132506252353737)) (lf 66527500640313) (lf 138547391594550))) (node (node (node (lf 319495) (lf 1144009971319816220) (lf 319495) (lf 319495)) (node (lf 11216124826914660876304) (lf 9372026978707803340900) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1859747) (lf 7969849211738563002400) (lf 1859747) (lf 1859747)) (lf 3440943)) (node (node (lf 10805715087) (lf 1135043453861691420) (lf 10805715087) (lf 10805715087)) (node (lf 1414197357163462698) (lf 124805576359972) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1941731) (lf 118760007204926) (lf 1941731) (lf 1941731)) (lf 3506535)) (node (node (lf 4228128791) (lf 1135002771931119662) (lf 4228128791) (lf 4228128791)) (node (lf 5436416071) (lf 8560181039900245147660) (lf 5436416071) (lf 5436416071)) (lf 958515) (lf 136348502523932)) (node (node (lf 15637815465) (lf 1117018059967332406) (lf 15637815465) (lf 15637815465)) (node (lf 48934106587159) (lf 7010510426915794632724) (lf 48934106587159) (lf 48934106587159)) (lf 1121530463204868280) (lf 131950455947342))) (node (node (node (lf 1384581) (lf 125351036895260) (lf 1384581) (lf 1384581)) (node (lf 12148170915) (lf 1022413881831981068) (lf 12148170915) (lf 12148170915)) (node (lf 57731273252903) (lf 6789194542823244169252) (lf 57731273252903) (lf 57731273252903)) (lf 3277113)) (node (node (lf 12013723795) (lf 1116987273641377836) (lf 12013723795) (lf 12013723795)) (node (lf 138550948823212) (lf 11812167728) (lf 138550948823212) (lf 138550948823212)) (node (lf 16175177901) (lf 1044949469739319376) (lf 16175177901) (lf 16175177901)) (lf 3473779)) (node (node (lf 123156108083344) (lf 9372062977818008420398) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564335817) (lf 6493929531958414721038) (lf 14564335817) (lf 14564335817)) (lf 8121131061) (lf 837765197128482862)) (node (node (lf 6862972516324592599178) (lf 8855446063959214129210) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526963769431) (lf 7674566193072293806102) (lf 66526963769431) (lf 66526963769431)) (lf 17114783983) (lf 1117015861950873696)))) (node (node (node (node (lf 548883) (lf 1135043454465704056) (lf 548883) (lf 548883)) (node (lf 34637904994343) (lf 1080990361923141710) (lf 34637904994343) (lf 34637904994343)) (node (lf 9150593986187843141784) (lf 855766398747000854) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3162383)) (node (node (lf 80999653353768227677749252) (lf 136347495546908) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148056213) (lf 1022405086275698708) (lf 12148056213) (lf 12148056213)) (node (lf 66527500754985) (lf 114360350015526) (lf 66527500754985) (lf 66527500754985)) (lf 3342673)) (node (node (lf 3825410071) (lf 810743594062610478) (lf 3825410071) (lf 3825410071)) (node (lf 12819308705) (lf 1859676) (lf 12819308705) (lf 12819308705)) (lf 16175194287) (lf 3473791)) (node (node (lf 96218610196643) (lf 9298239976024551850036) (lf 96218610196643) (lf 96218610196643)) (node (lf 62128917192783) (lf 7674638246268285353998) (lf 62128917192783) (lf 62128917192783)) (lf 8523800631) (lf 1135006071070359604))) (node (node (node (lf 7158066364012550996100) (lf 1144008871808172060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7010555477762724118670) (lf 8855473106447699329120) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1585320401054597152) (lf 90170691190816) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211553)) (node (node (lf 1187857) (lf 1035953265466703900) (lf 1187857) (lf 1187857)) (node (lf 11511308765289750265880) (lf 1022418281220735008) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9150666052579048063144) (lf 104465953177656) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473761)) (node (node (lf 14564139161) (lf 837765193437495342) (lf 14564139161) (lf 14564139161)) (node (lf 1630279) (lf 6493974566855176880140) (lf 1630279) (lf 1630279)) (lf 132507057856721) (lf 98965106622492)) (node (node (lf 7046766629) (lf 1035945568885194806) (lf 7046766629) (lf 7046766629)) (node (lf 5839151123) (lf 5903633724897170210836) (lf 5839151123) (lf 5839151123)) (lf 136905775456473) (lf 963872583899070522))) (node (node (node (lf 1368199) (lf 963869282075574300) (lf 1368199) (lf 1368199)) (node (lf 16174686383) (lf 9372026979807314968678) (lf 16174686383) (lf 16174686383)) (node (lf 107598678076773038304280612) (lf 7305793446681575456800) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244337)) (node (node (lf 11879456909) (lf 6862972516317008347180) (lf 11879456909) (lf 11879456909)) (node (lf 1532075) (lf 1022425978204897318) (lf 1532075) (lf 1532075)) (node (lf 1859755) (lf 108864805060676) (lf 1859755) (lf 1859755)) (lf 3391851)) (node (node (lf 157234323783694) (lf 8486511175887282241582) (lf 157234323783694) (lf 157234323783694)) (node (lf 5973286981) (lf 118756651761676) (lf 5973286981) (lf 5973286981)) (lf 679987) (lf 783720902088310828)) (node (node (lf 3154485291) (lf 1144040757645852726) (lf 3154485291) (lf 3154485291)) (node (lf 12618104419557713788998) (lf 104463537258516) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 14020088513050675347548) (lf 138547525812302))) (node (node (node (lf 1646737) (lf 138546787041308) (lf 1646737) (lf 1646737)) (node (lf 837768498751226002) (lf 124803965747212) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 108203214782563297027211302) (lf 855774095328395300) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440955)) (node (node (lf 10182836929063844724740) (lf 8855274919476792344620) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823216705591) (lf 1044959920468590648) (lf 69823216705591) (lf 69823216705591)) (node (lf 2072813) (lf 14496268376) (lf 2072813) (lf 2072813)) (lf 3424633)) (node (node (lf 11476983971) (lf 1116991671687888948) (lf 11476983971) (lf 11476983971)) (node (lf 14027366541) (lf 675618015605342222) (lf 14027366541) (lf 14027366541)) (lf 16980582645) (lf 1080959575597105157)) (node (node (lf 11068532859376786292772) (lf 8486529196882861523002) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12691900403601495359512) (lf 87970996813846) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293443) (lf 1080989263820882020)))) (node (node (node (node (lf 1335429) (lf 783720896249823260) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 1144052852273938510) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 2089185) (lf 891795195766030358) (lf 2089185) (lf 2089185)) (lf 3277077)) (node (node (lf 11610988683) (lf 1026938369496236060) (lf 11610988683) (lf 11610988683)) (node (lf 65425170178103) (lf 15234924564) (lf 65425170178103) (lf 65425170178103)) (node (lf 108807751456828358694338600) (lf 8560118009296671146032) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490135)) (node (node (lf 3825475609) (lf 8486313017503677579310) (lf 3825475609) (lf 3825475609)) (node (lf 12416589985) (lf 6493893502061884063756) (lf 12416589985) (lf 12416589985)) (lf 1144046262788341934) (lf 9060335621)) (node (node (lf 783718705347707014) (lf 963872580610506806) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12396716465226540187664) (lf 101164599672846) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 17114800375) (lf 9060335670))) (node (node (node (lf 565253) (lf 95662746484764) (lf 565253) (lf 565253)) (node (lf 8781505959783715618958) (lf 9298240000213807661152) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709622460577) (lf 7674638256163890004000) (lf 123709622460577) (lf 123709622460577)) (lf 3260709)) (node (node (lf 5435957263) (lf 1144039658134208540) (lf 5435957263) (lf 5435957263)) (node (lf 136901614280857) (lf 1022435873407041568) (lf 136901614280857) (lf 136901614280857)) (node (lf 9150666052578913616040) (lf 12348784696) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391845)) (node (node (lf 12483444874) (lf 8486340039101441851438) (lf 12483444874) (lf 12483444874)) (node (lf 127008023060679) (lf 90169349013516) (lf 127008023060679) (lf 127008023060679)) (lf 1085498367919587536) (lf 9060335644)) (node (node (lf 11342766245) (lf 1026943867054456886) (lf 11342766245) (lf 11342766245)) (node (lf 16443285653) (lf 82473304375316) (lf 16443285653) (lf 16443285653)) (lf 136905641238713) (lf 1080966174076698682))) (node (node (node (lf 598023) (lf 1080962874132037660) (lf 598023) (lf 598023)) (node (lf 16174686353) (lf 9372063014101892137072) (lf 16174686353) (lf 16174686353)) (node (lf 134705812644005) (lf 936836689597956128) (lf 134705812644005) (lf 134705812644005)) (lf 3424565)) (node (node (lf 14027202705) (lf 9150395803058917769260) (lf 14027202705) (lf 14027202705)) (node (lf 1532077) (lf 1022418282294476848) (lf 1532077) (lf 1532077)) (node (lf 8389533805) (lf 127556503011396) (lf 8389533805) (lf 8389533805)) (lf 3408241)) (node (node (lf 2214830105) (lf 9371954891426951331886) (lf 2214830105) (lf 2214830105)) (node (lf 7047159881) (lf 5903624714399380570126) (lf 7047159881) (lf 7047159881)) (lf 2007219) (lf 1026915281966759980)) (node (node (lf 11745468587) (lf 1144050653250650166) (lf 11745468587) (lf 11745468587)) (node (lf 16577667287) (lf 936830092528189460) (lf 16577667287) (lf 16577667287)) (lf 14020088513050675347548) (lf 1117010364258517078))) (node (node (node (lf 7379454317793767374980) (lf 1008908577555300380) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 64325255864341) (lf 1022407284896333838) (lf 64325255864341) (lf 64325255864341)) (node (lf 135805189808295) (lf 11006607396) (lf 135805189808295) (lf 135805189808295)) (lf 3350935)) (node (node (lf 810731505810817156) (lf 8412724198492798189612) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228309039) (lf 1022431477910601798) (lf 4228309039) (lf 4228309039)) (lf 7584211047) (lf 3219847)) (node (node (lf 55528894341157) (lf 9297996781644673400884) (lf 55528894341157) (lf 55528894341157)) (node (lf 13960249484) (lf 6789122473134578204686) (lf 13960249484) (lf 13960249484)) (lf 16980549861) (lf 1135002772669693998)) (node (node (lf 11611234445) (lf 9371981919621785370682) (lf 11611234445) (lf 11611234445)) (node (lf 16711885015) (lf 8560036930209727168534) (lf 16711885015) (lf 16711885015)) (lf 3514795) (lf 1135032459483644004)))) (node (node (node (node (lf 1335431) (lf 94563234840604) (lf 1335431) (lf 1335431)) (node (lf 91277957943849737030778894) (lf 8855473100950141190230) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1843297) (lf 8560262110191096102934) (lf 1843297) (lf 1843297)) (lf 3293463)) (node (node (lf 43433863553039) (lf 1135024762163740700) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 1022431474689376278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506789404841) (lf 107763951239216) (lf 132506789404841) (lf 132506789404841)) (lf 3277145)) (node (node (lf 10805780631) (lf 963865983540707374) (lf 10805780631) (lf 10805780631)) (node (lf 124258103099587) (lf 6051198665889813790732) (lf 124258103099587) (lf 124258103099587)) (lf 62129454063665) (lf 136348368306183)) (node (node (lf 1035923583015338118) (lf 1080966172666970166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174948553) (lf 104463134605326) (lf 16174948553) (lf 16174948553)) (lf 17114783959) (lf 131950321729590))) (node (node (node (lf 1613957) (lf 1035923578652311580) (lf 1613957) (lf 1613957)) (node (lf 62125695672361) (lf 9298194966416557129828) (lf 62125695672361) (lf 62125695672361)) (node (lf 843875) (lf 7674674284960909033504) (lf 843875) (lf 843875)) (lf 3457325)) (node (node (lf 3288604689) (lf 1144040757645852700) (lf 3288604689) (lf 3288604689)) (node (lf 1531963) (lf 1022408385884373028) (lf 1531963) (lf 1531963)) (node (lf 909355) (lf 7969930293024530235454) (lf 909355) (lf 909355)) (lf 3359079)) (node (node (lf 51129237020685) (lf 9371783754641110941742) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466154191170060422) (lf 792710506405560332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1085498367650955440) (lf 125353386082332)) (node (node (lf 11879653541) (lf 1135030259721961526) (lf 11879653541) (lf 11879653541)) (node (lf 134154915709076) (lf 7674566191972782178324) (lf 134154915709076) (lf 134154915709076)) (lf 1121531563521933496) (lf 123154362794062))) (node (node (node (lf 1384583) (lf 102258474139676) (lf 1384583) (lf 1384583)) (node (lf 3959857203) (lf 1022399588180606988) (lf 3959857203) (lf 3959857203)) (node (lf 8707908163813707907236) (lf 118757993938976) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473719)) (node (node (lf 10134659219) (lf 1008900880973873196) (lf 10134659219) (lf 10134659219)) (node (lf 1482925) (lf 1044959919931719728) (lf 1482925) (lf 1482925)) (node (lf 8389500973) (lf 13288308806) (lf 8389500973) (lf 8389500973)) (lf 3506545)) (node (node (lf 6509830161) (lf 9298194936729743179822) (lf 6509830161) (lf 6509830161)) (node (lf 15638012103) (lf 8559955861018387841038) (lf 15638012103) (lf 15638012103)) (lf 135256306630834) (lf 1135001673023848492)) (node (node (lf 11745452195) (lf 1080966172667134010) (lf 11745452195) (lf 11745452195)) (node (lf 16577650839) (lf 127553281785876) (lf 16577650839) (lf 16577650839)) (lf 14093884496544902529086) (lf 1144031962157006934))) (node (node (node (lf 5033271307) (lf 1116994970222805020) (lf 5033271307) (lf 5033271307)) (node (lf 101716973740197) (lf 1022425976594284558) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076843046387410583718) (lf 96768163708966) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293509)) (node (node (lf 83573018345606) (lf 8855464070661142249516) (lf 83573018345606) (lf 83573018345606)) (node (lf 12819325103) (lf 15235334214) (lf 12819325103) (lf 12819325103)) (lf 8523735143) (lf 3441021)) (node (node (lf 8412490009117514285188) (lf 9150593965840568942644) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535523139599) (lf 8560009904213916385294) (lf 44535523139599) (lf 44535523139599)) (lf 2007221) (lf 98964972617780)) (node (node (lf 11879686285) (lf 9372062984415078187066) (lf 11879686285) (lf 11879686285)) (node (lf 136903762043033) (lf 7010591492808599076886) (lf 136903762043033) (lf 136903762043033)) (lf 3227913) (lf 1117019160351539302))))) (node (node (node (node (node (lf 155655) (lf 1117024658043895920) (lf 155655) (lf 155655)) (node (lf 8707655931444491223180) (lf 1080987063388209230) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16711884953) (lf 7305766419586253045782) (lf 16711884953) (lf 16711884953)) (lf 3195149)) (node (node (lf 11476787339) (lf 125351037091868) (lf 11476787339) (lf 11476787339)) (node (lf 12416622757) (lf 9530269710) (lf 12416622757) (lf 12416622757)) (node (lf 57731273498665) (lf 855775194840023078) (lf 57731273498665) (lf 57731273498665)) (lf 3490127)) (node (node (lf 1253401) (lf 9150666019036560490540) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 124809066020952) (lf 1564857) (lf 1564857)) (lf 7449731119) (lf 3383707)) (node (node (lf 56628540203047) (lf 8855473082258443518004) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920481182758518798) (lf 8560036925811680657422) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 8121147447) (lf 1116991672560844852))) (node (node (node (lf 1335443) (lf 1080958476085461020) (lf 1335443) (lf 1335443)) (node (lf 131403519221903) (lf 8486529217773582450784) (lf 131403519221903) (lf 131403519221903)) (node (lf 1585320401323098192) (lf 6493992592248802672672) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3473695)) (node (node (lf 79174434898054) (lf 1117015860944044060) (lf 79174434898054) (lf 79174434898054)) (node (lf 11511025036863824265240) (lf 1022407286104293408) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136905372803273) (lf 127555160834096) (lf 136905372803273) (lf 136905372803273)) (lf 3375457)) (node (node (lf 14563877013) (lf 1116988373153005614) (lf 14563877013) (lf 14563877013)) (node (lf 1646789) (lf 7010438364923710062604) (lf 1646789) (lf 1646789)) (lf 132507192074449) (lf 98959536390149)) (node (node (lf 7046766631) (lf 125351037091894) (lf 7046766631) (lf 7046766631)) (node (lf 132506252353681) (lf 118756785979406) (lf 132506252353681) (lf 132506252353681)) (lf 13872496543863466164312) (lf 138547525812278))) (node (node (node (lf 581639) (lf 98959670804508) (lf 581639) (lf 581639)) (node (lf 11879702701) (lf 9298276031209849946212) (lf 11879702701) (lf 11879702701)) (node (lf 1876069) (lf 855771896305139744) (lf 1876069) (lf 1876069)) (lf 3457327)) (node (node (lf 11879456911) (lf 1144050653250650140) (lf 11879456911) (lf 11879456911)) (node (lf 11585104751532957909034) (lf 1044959919126413348) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1941675) (lf 1044939574134669374) (lf 1941675) (lf 1941675)) (lf 3539303)) (node (node (lf 4228128783) (lf 8265105211006091182126) (lf 4228128783) (lf 4228128783)) (node (lf 5973286983) (lf 108861046964236) (lf 5973286983) (lf 5973286983)) (lf 1007735) (lf 138547391594524)) (node (node (lf 15637881001) (lf 1135032458745249846) (lf 15637881001) (lf 15637881001)) (node (lf 48934106488855) (lf 792714904452071444) (lf 48934106488855) (lf 48934106488855)) (lf 1024123) (lf 136348368306254))) (node (node (node (lf 1646725) (lf 126450682740764) (lf 1646725) (lf 1646725)) (node (lf 12148170899) (lf 1022418279878557708) (lf 12148170899) (lf 12148170899)) (node (lf 108203214782563847118798918) (lf 8560081973902582349860) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309881)) (node (node (lf 1466515) (lf 1135001672419295276) (lf 1466515) (lf 1466515)) (node (lf 1564735) (lf 1022425979412856888) (lf 1564735) (lf 1564735)) (node (lf 16980484325) (lf 13959397456) (lf 16980484325) (lf 16980484325)) (lf 3252619)) (node (node (lf 2617548835) (lf 9372080992216517935150) (lf 2617548835) (lf 2617548835)) (node (lf 15638077641) (lf 7010438366023221690382) (lf 15638077641) (lf 15638077641)) (lf 8389566565) (lf 95666571952174)) (node (node (lf 1417261) (lf 9150593969139103825978) (lf 1417261) (lf 1417261)) (node (lf 66526426882121) (lf 7969714098252183502870) (lf 66526426882121) (lf 66526426882121)) (lf 17114783935) (lf 1144037459715145824)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144050653720461432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 1117024657037197390) (lf 26941189316623) (lf 26941189316623)) (node (lf 68725987057693) (lf 8560145016600784257046) (lf 68725987057693) (lf 68725987057693)) (lf 3178773)) (node (node (lf 9887580933094851559428) (lf 138546787237916) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9002839869819446395028) (lf 1022431474555158548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66528037642341) (lf 118758396592166) (lf 66528037642341) (lf 66528037642341)) (lf 3408215)) (node (node (lf 5972893719) (lf 810743595673223214) (lf 5972893719) (lf 5972893719)) (node (lf 1515697) (lf 15571116136) (lf 1515697) (lf 1515697)) (lf 17114718439) (lf 3506559)) (node (node (lf 127004935774371) (lf 9372026952319524274228) (lf 127004935774371) (lf 127004935774371)) (node (lf 53331750412305) (lf 8560081961807954444302) (lf 53331750412305) (lf 53331750412305)) (lf 7986798679) (lf 1135006071204577332))) (node (node (node (lf 106501) (lf 810743593928343580) (lf 106501) (lf 106501)) (node (lf 8781505959783715651750) (lf 9150621011627589025888) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101272273) (lf 91270202834976) (lf 15101272273) (lf 15101272273)) (lf 3244321)) (node (node (lf 1140973581) (lf 1080989262411497500) (lf 1140973581) (lf 1140973581)) (node (lf 11511308765289616048152) (lf 1022424878290599968) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8855486620552901755048) (lf 107764488110136) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490145)) (node (node (lf 7969822190145161576596) (lf 7896044228741662457902) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 56630687899719) (lf 7674566187574735667212) (lf 56630687899719) (lf 56630687899719)) (lf 132507057856689) (lf 9060139036)) (node (node (lf 3825606697) (lf 1080981565829988406) (lf 3825606697) (lf 3825606697)) (node (lf 16443449541) (lf 6789077440436839301140) (lf 16443449541) (lf 16443449541)) (lf 136905775456441) (lf 1026922978548154426))) (node (node (node (lf 1630343) (lf 1008905279020367900) (lf 1630343) (lf 1630343)) (node (lf 16174686381) (lf 9298276032309361573990) (lf 16174686381) (lf 16174686381)) (node (lf 107598678076771388835266596) (lf 7674728328156437577760) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309873)) (node (node (lf 14026940557) (lf 8412499018511429255212) (lf 14026940557) (lf 14026940557)) (node (lf 12819325107) (lf 1022431475763118118) (lf 12819325107) (lf 12819325107)) (node (lf 130857723248810) (lf 7969930296323065118788) (lf 130857723248810) (lf 130857723248810)) (lf 3457387)) (node (node (lf 1288063580436086798) (lf 8855446057362144362542) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 7047028805) (lf 9395994636) (lf 7047028805) (lf 7047028805)) (lf 111830139851395718072385586) (lf 810742499852582956)) (node (node (lf 3959791659) (lf 1117024657037197366) (lf 3959791659) (lf 3959791659)) (node (lf 12618104419557713690646) (lf 107762072190996) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 1711436586065756268) (lf 139647037456462))) (node (node (node (lf 1384601) (lf 139646432886812) (lf 1384601) (lf 1384601)) (node (lf 1482805) (lf 1044959917515800588) (lf 1482805) (lf 1482805)) (node (lf 131407277777063) (lf 104464611000356) (lf 131407277777063) (lf 131407277777063)) (lf 3473723)) (node (node (lf 10182836931263069331460) (lf 9371783753541599313964) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4228341807) (lf 15235219512) (lf 4228341807) (lf 4228341807)) (node (lf 16980484269) (lf 127557845188696) (lf 16980484269) (lf 16980484269)) (lf 3449251)) (node (node (lf 12013854883) (lf 1144013269854765108) (lf 12013854883) (lf 12013854883)) (node (lf 15906513037) (lf 8559964868217642598414) (lf 15906513037) (lf 15906513037)) (lf 16712114405) (lf 1080959577006932014)) (node (node (lf 11068532859376786292748) (lf 8855464078357723643962) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12691900407449987383320) (lf 7010501420816051503126) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3416479) (lf 1117018060839911524)))) (node (node (node (node (lf 1597573) (lf 810742494416699420) (lf 1597573) (lf 1597573)) (node (lf 91277957880799342247591950) (lf 8855446079352376918102) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 17114603735) (lf 8560181045397803286550) (lf 17114603735) (lf 17114603735)) (lf 3293461)) (node (node (lf 11611021453) (lf 1035945568885194780) (lf 11611021453) (lf 11611021453)) (node (lf 31339772698647) (lf 1022405086409916438) (lf 31339772698647) (lf 31339772698647)) (node (lf 132506789404901) (lf 101166881374256) (lf 132506789404901) (lf 132506789404901)) (lf 3539287)) (node (node (lf 5972959257) (lf 9150395804158429397038) (lf 5972959257) (lf 5972959257)) (node (lf 104465954111648) (lf 7010402336126691033100) (lf 104465954111648) (lf 104465954111648)) (lf 1974385) (lf 125353386082309)) (node (node (lf 8486285992611741450374) (lf 1008908577555300406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 101553901350691461298454544) (lf 7674701296663068655630) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16712130791) (lf 123154362794038))) (node (node (node (lf 1155205) (lf 963865983540641820) (lf 1155205) (lf 1155205)) (node (lf 8781505959233624260750) (lf 9372026976508780085344) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709555343520) (lf 792721501521838112) (lf 123709555343520) (lf 123709555343520)) (lf 3162407)) (node (node (lf 2214731789) (lf 1080990361923141660) (lf 2214731789) (lf 2214731789)) (node (lf 16711622825) (lf 124805307924512) (lf 16711622825) (lf 16711622825)) (node (lf 909421) (lf 127555697705016) (lf 909421) (lf 909421)) (lf 3424613)) (node (node (lf 18143888187405) (lf 8855274920576303972398) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023044291) (lf 6789194529629104635916) (lf 127008023044291) (lf 127008023044291)) (lf 1085498367919587504) (lf 117656804573212)) (node (node (lf 11879653543) (lf 1035951066443415606) (lf 11879653543) (lf 11879653543)) (node (lf 16376332484) (lf 6051252713483388846100) (lf 16376332484) (lf 16376332484)) (lf 136905641107641) (lf 1116994971095728186))) (node (node (node (lf 79791760605869320014184452) (lf 1116991671687872540) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8855234388183685070992) (lf 9372081028500401651824) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 128108474179749) (lf 8560226086891635212320) (lf 128108474179749) (lf 128108474179749)) (lf 3473717)) (node (node (lf 7674638256168252850316) (lf 837764092583657516) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2072763) (lf 1022425978875985968) (lf 2072763) (lf 2072763)) (node (lf 7584194605) (lf 114362497499206) (lf 7584194605) (lf 7584194605)) (lf 3441009)) (node (node (lf 2214830097) (lf 8855464071760653877294) (lf 2214830097) (lf 2214830097)) (node (lf 13490512069) (lf 6124985643284297842702) (lf 13490512069) (lf 13490512069)) (lf 2023651) (lf 1035922481221517356)) (node (node (lf 11611234467) (lf 1144052852273938486) (lf 11611234467) (lf 11611234467)) (node (lf 14564384919) (lf 114359142055956) (lf 14564384919) (lf 14564384919)) (lf 16980541676) (lf 1135024762768031830))) (node (node (node (lf 1138699) (lf 1026922976333217820) (lf 1138699) (lf 1138699)) (node (lf 11363716797751741530148) (lf 1022408384407977998) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076870068535266394310) (lf 127554355527716) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567)) (node (node (lf 5838675991) (lf 9150593961442522431532) (lf 5838675991) (lf 5838675991)) (node (lf 69823216672815) (lf 1022435875957178438) (lf 69823216672815) (lf 69823216672815)) (lf 8523751535) (lf 3375485)) (node (node (lf 88253503491431971867082756) (lf 1116991671688085556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15839395980) (lf 7010483402019495477262) (lf 15839395980) (lf 15839395980)) (lf 2072821) (lf 1144009971924451374)) (node (node (lf 11879686309) (lf 9150666026733141884986) (lf 11879686309) (lf 11879686309)) (node (lf 14564384921) (lf 91269531746326) (lf 14564384921) (lf 14564384921)) (lf 3383707) (lf 1144039658604183652)))) (node (node (node (node (lf 1597575) (lf 963864884028997660) (lf 1597575) (lf 1597575)) (node (lf 97318524510375) (lf 9150666042126304673878) (lf 97318524510375) (lf 97318524510375)) (node (lf 53332555800657) (lf 118757322850326) (lf 53332555800657) (lf 53332555800657)) (lf 3490077)) (node (node (lf 43433863536651) (lf 1144031961552699420) (lf 43433863536651) (lf 43433863536651)) (node (lf 93696104703966975552176150) (lf 1022435872735952918) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136904835915945) (lf 108863462883376) (lf 136904835915945) (lf 136904835915945)) (lf 3342681)) (node (node (lf 12416393367) (lf 1008901980485500974) (lf 12416393367) (lf 12416393367)) (node (lf 1613893) (lf 6493920523659648335884) (lf 1613893) (lf 1613893)) (lf 13577312605488510992464) (lf 94567060045852)) (node (node (lf 1384489) (lf 1116994970222805046) (lf 1384489) (lf 1384489)) (node (lf 16175079633) (lf 107761669537806) (lf 16175079633) (lf 16175079633)) (lf 16577781975) (lf 131948911968263))) (node (node (node (lf 1105927) (lf 1080959575597105180) (lf 1105927) (lf 1105927)) (node (lf 62125695672337) (lf 9371981942711529554020) (lf 62125695672337) (lf 62125695672337)) (node (lf 1876195) (lf 7969822190140798730272) (lf 1876195) (lf 1876195)) (lf 3522861)) (node (node (lf 5436088337) (lf 1117024657037197340) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957909034) (lf 1022413883442593828) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 614443) (lf 936853182272372798) (lf 614443) (lf 614443)) (lf 3408231)) (node (node (lf 1279072873855819796) (lf 1008901980485697582) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 1035945575462789254) (lf 96766418878476) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1085497268139327664) (lf 126452897726492)) (node (node (lf 12416524453) (lf 1144037459110920246) (lf 12416524453) (lf 12416524453)) (node (lf 16376168596) (lf 8560009907512451268628) (lf 16376168596) (lf 16376168596)) (lf 1121531563521802424) (lf 125353386082382))) (node (node (node (lf 1646727) (lf 5234933788) (lf 1646727) (lf 1646727)) (node (lf 3959873587) (lf 1022405085738827788) (lf 3959873587) (lf 3959873587)) (node (lf 9003056068993060733092) (lf 1044923081460252704) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3506487)) (node (node (lf 1220755) (lf 1026915279751790636) (lf 1220755) (lf 1220755)) (node (lf 2072757) (lf 1044931878828441648) (lf 2072757) (lf 2072757)) (node (lf 16175177957) (lf 127556637229126) (lf 16175177957) (lf 16175177957)) (lf 3359091)) (node (node (lf 10625756950164750401552) (lf 9150666020136072118318) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14027399365) (lf 81373390077966) (lf 14027399365) (lf 14027399365)) (lf 2007157) (lf 1135001673158066220)) (node (node (lf 12550791339) (lf 8486466146488078221370) (lf 12550791339) (lf 12550791339)) (node (lf 135804116066455) (lf 6493974572352735019030) (lf 135804116066455) (lf 135804116066455)) (lf 1720444884832141374) (lf 1035951068658057312))) (node (node (node (lf 9597722763) (lf 1135009369000722460) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 1022431474152505358) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076870067985174806694) (lf 7674674288259443916838) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342661)) (node (node (lf 963853893275631750) (lf 9150611975841031946284) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17114325179) (lf 1022435876628267088) (lf 17114325179) (lf 17114325179)) (lf 7449927759) (lf 3473789)) (node (node (lf 8412526037914533249156) (lf 9298167918430513791028) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535523106831) (lf 87970459942926) (lf 44535523106831) (lf 44535523106831)) (lf 2023543) (lf 1008905281503756340)) (node (node (lf 15906250925) (lf 9372080998813587701818) (lf 15906250925) (lf 15906250925)) (node (lf 15101272265) (lf 7674674279463350894614) (lf 15101272265) (lf 15101272265)) (lf 3260681) (lf 1135033558861054054))))) (node (node (node (node (node (lf 548871) (lf 1135039056419192944) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 1117015860944044110) (lf 1433647) (lf 1433647)) (node (lf 136904298930377) (lf 7674701301061115166742) (lf 136904298930377) (lf 136904298930377)) (lf 3244301)) (node (node (lf 1400971) (lf 126450682937372) (lf 1400971) (lf 1400971)) (node (lf 12416622741) (lf 15234875406) (lf 12416622741) (lf 12416622741)) (node (lf 66528037642343) (lf 104464745218086) (lf 66528037642343) (lf 66528037642343)) (lf 3244369)) (node (node (lf 1677910037) (lf 9298239971626505338924) (lf 1677910037) (lf 1677910037)) (node (lf 1564849) (lf 1044959922616074328) (lf 1564849) (lf 1564849)) (lf 16175194343) (lf 3408255)) (node (node (lf 88859811084653856798556166) (lf 9150620987438333214772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920480632667160590) (lf 91268994875406) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8523800679) (lf 1116991671687872519))) (node (node (node (lf 1597587) (lf 1116987273641295900) (lf 1597587) (lf 1597587)) (node (lf 105015105872015) (lf 8855464099248444571744) (lf 105015105872015) (lf 105015105872015)) (node (lf 1585320401323098144) (lf 6789140497428692369440) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3490079)) (node (node (lf 95667176464518) (lf 1135030259721961500) (lf 95667176464518) (lf 95667176464518)) (node (lf 11511308765289750364184) (lf 1022408385615937568) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 136905372803241) (lf 7674701319752812838968) (lf 136905372803241) (lf 136905372803241)) (lf 3408225)) (node (node (lf 12416458905) (lf 1135002771930923054) (lf 12416458905) (lf 12416458905)) (node (lf 15369576645) (lf 675616916093714444) (lf 15369576645) (lf 15369576645)) (lf 132507192074417) (lf 98964972404764)) (node (node (lf 3288670245) (lf 131948912164918) (lf 3288670245) (lf 3288670245)) (node (lf 1080987069898621072) (lf 9530212366) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 13872496543863466164280) (lf 139647037456438))) (node (node (node (lf 1171591) (lf 837768490630152220) (lf 1171591) (lf 1171591)) (node (lf 132503030849709) (lf 9150666050922397696102) (lf 132503030849709) (lf 132503030849709)) (node (lf 57731139018789) (lf 8560145022098342395936) (lf 57731139018789) (lf 57731139018789)) (lf 3506479)) (node (node (lf 14026940559) (lf 1144052852273938460) (lf 14026940559) (lf 14026940559)) (node (lf 1564859) (lf 15235055652) (lf 1564859) (lf 1564859)) (node (lf 1958115) (lf 12751437886) (lf 1958115) (lf 1958115)) (lf 3260777)) (node (node (lf 4228046863) (lf 8855401021365870575662) (lf 4228046863) (lf 4228046863)) (node (lf 7047028807) (lf 936825694481678348) (lf 7047028807) (lf 7047028807)) (lf 974899) (lf 138547525812252)) (node (node (lf 8560118009301034123428) (lf 1144039658134208566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 47834326425623) (lf 96766955749396) (lf 47834326425623) (lf 47834326425623)) (lf 1040507) (lf 136348502523982))) (node (node (node (lf 1253521) (lf 131948911968284) (lf 1253521) (lf 1253521)) (node (lf 12550824099) (lf 1022425976460066828) (lf 12550824099) (lf 12550824099)) (node (lf 108203214782563847118798886) (lf 96768029491236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035)) (node (node (lf 1220629) (lf 1144008871808253996) (lf 1220629) (lf 1220629)) (node (lf 34638576148527) (lf 1022431476971077688) (lf 34638576148527) (lf 34638576148527)) (node (lf 1941733) (lf 127557308317776) (lf 1941733) (lf 1941733)) (lf 3375481)) (node (node (lf 11208532131) (lf 1026919677798301748) (lf 11208532131) (lf 11208532131)) (node (lf 15638143177) (lf 7305586271203111387150) (lf 15638143177) (lf 15638143177)) (lf 8389566517) (lf 963865986829303854)) (node (node (lf 26941055082509) (lf 9298167921729048674362) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882073) (lf 720658409925640214) (lf 66526426882073) (lf 66526426882073)) (lf 17114718399) (lf 1035953267547095140)))) (node (node (node (node (lf 1138821) (lf 1144052852743716988) (lf 1138821) (lf 1138821)) (node (lf 34637904994319) (lf 1135039055815114830) (lf 34637904994319) (lf 34637904994319)) (node (lf 191321466445852) (lf 104463671476246) (lf 191321466445852) (lf 191321466445852)) (lf 3195157)) (node (node (lf 9887652990688889487364) (lf 139646433083420) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638441930791) (lf 124804502618132) (lf 34638441930791) (lf 34638441930791)) (node (lf 66527500738633) (lf 127554489745446) (lf 66527500738633) (lf 66527500738633)) (lf 3424599)) (node (node (lf 2214797333) (lf 8264952088618760306734) (lf 2214797333) (lf 2214797333)) (node (lf 1515681) (lf 5460875833932270125068) (lf 1515681) (lf 1515681)) (lf 16040911023) (lf 3539327)) (node (node (lf 127005338443943) (lf 9298276004821570879540) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434513) (lf 96766553096206) (lf 62127843434513) (lf 62127843434513)) (lf 7986798647) (lf 1144013270325116980))) (node (node (node (lf 172037) (lf 95661135872028) (lf 172037) (lf 172037)) (node (lf 8781442908838841073806) (lf 9371981940512506298464) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101272225) (lf 6789194540624220913696) (lf 15101272225) (lf 15101272225)) (lf 3277089)) (node (node (lf 2214731791) (lf 1117018059967332380) (lf 2214731791) (lf 2214731791)) (node (lf 16711622837) (lf 1022425977802244128) (lf 16711622837) (lf 16711622837)) (node (lf 9150634525732254580904) (lf 108863999754296) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3514795)) (node (node (lf 1532051) (lf 8264979110216524578862) (lf 1532051) (lf 1532051)) (node (lf 56630687948871) (lf 87970325725196) (lf 56630687948871) (lf 56630687948871)) (lf 132507057660081) (lf 102263507337244)) (node (node (lf 7046832169) (lf 1135024762163740726) (lf 7046832169) (lf 7046832169)) (node (lf 14564237461) (lf 7010438369321756573716) (lf 14564237461) (lf 14564237461)) (lf 136905775325369) (lf 1035930177802911802))) (node (node (node (lf 204807) (lf 1026919677798285340) (lf 204807) (lf 204807)) (node (lf 132503030833297) (lf 9372081023002843512934) (lf 132503030833297) (lf 132503030833297)) (node (lf 130307766132933) (lf 7674737335355692335136) (lf 130307766132933) (lf 130307766132933)) (lf 3375413)) (node (node (lf 11879587985) (lf 9371729710346070769708) (lf 11879587985) (lf 11879587985)) (node (lf 12819325099) (lf 124805710577702) (lf 12819325099) (lf 12819325099)) (node (lf 1941613) (lf 8560226106682844512324) (lf 1941613) (lf 1941613)) (lf 3285391)) (node (node (lf 157234323701774) (lf 9150593962542034059310) (lf 157234323701774) (lf 157234323701774)) (node (lf 5973352521) (lf 127552744914956) (lf 5973352521) (lf 5973352521)) (lf 2023669) (lf 94566925910060)) (node (node (lf 3959808043) (lf 1135039055815114806) (lf 3959808043) (lf 3959808043)) (node (lf 12618104419007622332438) (lf 8560181044298291658772) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1711436586065756252) (lf 1008923973335646294))) (node (node (node (lf 1646745) (lf 102259816349724) (lf 1646745) (lf 1646745)) (node (lf 31339638579221) (lf 15234859020) (lf 31339638579221) (lf 31339638579221)) (node (lf 128108608413863) (lf 108862657576996) (lf 128108608413863) (lf 128108608413863)) (lf 3506491)) (node (node (lf 12147925139) (lf 1026915279751987244) (lf 12147925139) (lf 12147925139)) (node (lf 69823216705583) (lf 12751495230) (lf 69823216705583) (lf 69823216705583)) (node (lf 1941677) (lf 15570108508) (lf 1941677) (lf 1941677)) (lf 3506553)) (node (node (lf 8338730055520019054755) (lf 8855274923874838855732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906414733) (lf 82472901722126) (lf 15906414733) (lf 15906414733)) (lf 2040053) (lf 1116988374025961518)) (node (node (lf 97318390292645) (lf 8855473085556978401338) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101272279) (lf 7010510428015306260502) (lf 15101272279) (lf 15101272279)) (lf 3449251) (lf 1117018059967332359)))) (node (node (node (node (lf 1138823) (lf 94561624227868) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169870) (lf 9150593984532266614870) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2089175) (lf 108861718052886) (lf 2089175) (lf 2089175)) (lf 3162391)) (node (node (lf 774698310208405636) (lf 1080981565829988380) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638307581975) (lf 1022408384944848918) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904835916005) (lf 855780692398161968) (lf 136904835916005) (lf 136904835916005)) (lf 3211609)) (node (node (lf 5973155865) (lf 9371756733043346669614) (lf 5973155865) (lf 5973155865)) (node (lf 4765294659) (lf 639588119074684940) (lf 4765294659) (lf 4765294659)) (lf 62129856913457) (lf 126452897726469)) (node (node (lf 1035920284480454790) (lf 1026922976333217846) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12396716473473078722576) (lf 855762000700489742) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16712130775) (lf 126452897726518))) (node (node (node (lf 1220741) (lf 1008901980485435420) (lf 1220741) (lf 1220741)) (node (lf 1450033) (lf 9298276029010826690656) (lf 1450033) (lf 1450033)) (node (lf 1859683) (lf 96767761055776) (lf 1859683) (lf 1859683)) (lf 3309863)) (node (node (lf 3288473613) (lf 1117019159478976540) (lf 3288473613) (lf 3288473613)) (node (lf 16711622809) (lf 1044959918857977888) (lf 16711622809) (lf 16711622809)) (node (lf 893003) (lf 882809986743828542) (lf 893003) (lf 893003)) (lf 3457381)) (node (node (lf 51129505521685) (lf 9150422825756193669166) (lf 51129505521685) (lf 51129505521685)) (node (lf 963880284776317062) (lf 7010555458514021908492) (lf 963880284776317062) (lf 963880284776317062)) (lf 8892402629997261095088) (lf 123154362794012)) (node (node (lf 12416524455) (lf 1080987063388209206) (lf 12416524455) (lf 12416524455)) (node (lf 14497120404) (lf 6493974571253223391252) (lf 14497120404) (lf 14497120404)) (lf 136904835801273) (lf 1135009369605242938))) (node (node (node (lf 1187975) (lf 1135006070465789980) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 1022395190134030348) (lf 1466419) (lf 1466419)) (node (lf 9003074085041039229124) (lf 114359947362336) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408183)) (node (node (lf 1204243) (lf 94563234922540) (lf 1204243) (lf 1204243)) (node (lf 12550840493) (lf 1022431476434206768) (lf 12550840493) (lf 12550840493)) (node (lf 8389501029) (lf 8560262136579375169606) (lf 8389501029) (lf 8389501029)) (lf 3457393)) (node (node (lf 6509830173) (lf 9371972905825460846638) (lf 6509830173) (lf 6509830173)) (node (lf 14027399367) (lf 7010429358823966933006) (lf 14027399367) (lf 14027399367)) (lf 2023603) (lf 1080958477495304236)) (node (node (lf 12550774955) (lf 1008908577555464250) (lf 12550774955) (lf 12550774955)) (node (lf 119311441649815) (lf 118757188632596) (lf 119311441649815) (lf 119311441649815)) (lf 2089087) (lf 1135024762902249558))) (node (node (node (lf 1006739467) (lf 1035930175722176540) (lf 1006739467) (lf 1006739467)) (node (lf 11363716796102272647188) (lf 1022413881966198798) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076870068535266394278) (lf 6789194543922755797030) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195205)) (node (node (lf 5838921751) (lf 9298167914032467279916) (lf 5838921751) (lf 5838921751)) (node (lf 8523341879) (lf 124807858061382) (lf 8523341879) (lf 8523341879)) (lf 7584211023) (lf 3391869)) (node (node (lf 125906229502117) (lf 9150548929844295155764) (lf 125906229502117) (lf 125906229502117)) (node (lf 15839297676) (lf 7674566188674247294990) (lf 15839297676) (lf 15839297676)) (lf 2007269) (lf 98964972421172)) (node (node (lf 97318390243469) (lf 9298239979323086733370) (lf 97318390243469) (lf 97318390243469)) (node (lf 136904298930391) (lf 7010555464011580047382) (lf 136904298930391) (lf 136904298930391)) (lf 3178761) (lf 1144039658738401380)))) (node (node (node (node (lf 1204363) (lf 1008900880973791260) (lf 1204363) (lf 1204363)) (node (lf 97318524510351) (lf 9298239994716249522262) (lf 97318524510351) (lf 97318524510351)) (node (lf 53332555800609) (lf 1044917583902113814) (lf 53332555800609) (lf 53332555800609)) (lf 3359007)) (node (node (lf 5301985295) (lf 1026943867054456860) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730988573316399126) (lf 124804636835862) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136905372803301) (lf 114361021104176) (lf 136905372803301) (lf 136905372803301)) (lf 3244381)) (node (node (lf 14563877015) (lf 1026916379263418414) (lf 14563877015) (lf 14563877015)) (node (lf 1459205866317692932) (lf 7674512144379207122956) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 13577312605488510992432) (lf 95660598853637)) (node (node (lf 2751782949) (lf 1135009369000722486) (lf 2751782949) (lf 2751782949)) (node (lf 15101206673) (lf 8560181040999756775438) (lf 15101206673) (lf 15101206673)) (lf 1144050661371723990) (lf 131950455947318))) (node (node (node (lf 122887) (lf 1116988373152940060) (lf 122887) (lf 122887)) (node (lf 11215841098488869093392) (lf 9150666049822886068324) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1892579) (lf 101165807632416) (lf 1892579) (lf 1892579)) (lf 3359023)) (node (node (lf 5436219409) (lf 1135039055815114780) (lf 5436219409) (lf 5436219409)) (node (lf 1414197357364863026) (lf 1022425978070679588) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 109412288176133264657432618) (lf 114361960628286) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424615)) (node (node (lf 1279072873855819788) (lf 1026916379263615022) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 1035945575395639430) (lf 101164465455116) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 974965) (lf 131950455947292)) (node (node (lf 15637749925) (lf 1035953265466703926) (lf 15637749925) (lf 15637749925)) (node (lf 1761367) (lf 87970862596116) (lf 1761367) (lf 1761367)) (lf 9187586568371679461560) (lf 126452897726542))) (node (node (node (lf 1187973) (lf 117653515976732) (lf 1187973) (lf 1187973)) (node (lf 3959840803) (lf 1022407284762116108) (lf 3959840803) (lf 3959840803)) (node (lf 9003074083391570215076) (lf 10738171936) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522871)) (node (node (lf 12013707411) (lf 1035922479140749356) (lf 12013707411) (lf 12013707411)) (node (lf 2072749) (lf 11811971120) (lf 2072749) (lf 2072749)) (node (lf 16980517101) (lf 8560262142076933308496) (lf 16980517101) (lf 16980517101)) (lf 3391859)) (node (node (lf 15100813465) (lf 9298239972726016966702) (lf 15100813465) (lf 15100813465)) (node (lf 14564270277) (lf 5903633721598635327502) (lf 14564270277) (lf 14564270277)) (lf 8389599349) (lf 810743599364210734)) (node (node (lf 11745452171) (lf 8855401027962940342330) (lf 11745452171) (lf 11745452171)) (node (lf 1108004270018969750) (lf 6789122477532624715798) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1720444884832075838) (lf 1080987064931844192))) (node (node (node (lf 1155211) (lf 1144016568389681180) (lf 1155211) (lf 1155211)) (node (lf 12148170917) (lf 1022435872199081998) (lf 12148170917) (lf 12148170917)) (node (lf 1908841) (lf 8560118003799113007142) (lf 1908841) (lf 1908841)) (lf 3227975)) (node (node (lf 963853893275631750) (lf 9298185928430976794668) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17114325167) (lf 124808529150032) (lf 17114325167) (lf 17114325167)) (lf 7449927727) (lf 3506557)) (node (node (lf 8412526040113757855876) (lf 8486529193584326639668) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 43435743043599) (lf 8560027918612425900046) (lf 43435743043599) (lf 43435743043599)) (lf 8523817079) (lf 1026919677798285319)) (node (node (lf 11611185293) (lf 1080981565829988430) (lf 11611185293) (lf 11611185293)) (node (lf 16711950553) (lf 7969822184643240591382) (lf 16711950553) (lf 16711950553)) (lf 3293449) (lf 1135033558995271782))))) (node (node (node (node (node (lf 155659) (lf 1144046255673950320) (lf 155659) (lf 155659)) (node (lf 26941189349391) (lf 1080989262411497550) (lf 26941189349391) (lf 26941189349391)) (node (lf 136904298930329) (lf 7969849206241004863510) (lf 136904298930329) (lf 136904298930329)) (lf 3260685)) (node (node (lf 1155085) (lf 131948912164892) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 9530466318) (lf 101716973625493) (lf 101716973625493)) (node (lf 66527500755017) (lf 108862791794726) (lf 66527500755017) (lf 66527500755017)) (lf 3260753)) (node (node (lf 2214797335) (lf 9372026947921477763116) (lf 2214797335) (lf 2214797335)) (node (lf 1564833) (lf 127558583386204) (lf 1564833) (lf 1564833)) (lf 17114734831) (lf 3441023)) (node (node (lf 88859811120685952419553286) (lf 9150666023434607001652) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1712209) (lf 7010555459613533536270) (lf 1712209) (lf 1712209)) (lf 8523800663) (lf 1116991672695062580))) (node (node (node (lf 1597603) (lf 1135001672419213340) (lf 1597603) (lf 1597603)) (node (lf 131404458746023) (lf 9150612004428334268512) (lf 131404458746023) (lf 131404458746023)) (node (lf 1585320401323032608) (lf 738678305993293856) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3522847)) (node (node (lf 95667109314694) (lf 1144037459110920220) (lf 95667109314694) (lf 95667109314694)) (node (lf 94300641405253634983526424) (lf 1022413883174158368) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9150666052579048063176) (lf 855785090444673080) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440993)) (node (node (lf 14563942553) (lf 1144009971319881774) (lf 14563942553) (lf 14563942553)) (node (lf 1876165) (lf 82472767504396) (lf 1876165) (lf 1876165)) (lf 132507191877809) (lf 98959536390151)) (node (node (lf 3825541157) (lf 1026938369496236086) (lf 3825541157) (lf 3825541157)) (node (lf 5839151171) (lf 127552879132686) (lf 5839151171) (lf 5839151171)) (lf 13872496543863466033208) (lf 102263507501114))) (node (node (node (lf 1237127) (lf 98961281417244) (lf 1237127) (lf 1237127)) (node (lf 11879702697) (lf 9298240003512342544486) (lf 11879702697) (lf 11879702697)) (node (lf 107598678076773038304280644) (lf 104464342564896) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211569)) (node (node (lf 10805715085) (lf 783720896786710572) (lf 10805715085) (lf 10805715085)) (node (lf 1532083) (lf 1022413883576811558) (lf 1532083) (lf 1532083)) (node (lf 1958059) (lf 127556100358206) (lf 1958059) (lf 1958059)) (lf 3359083)) (node (node (lf 157234323783702) (lf 8412724199592309817390) (lf 157234323783702) (lf 157234323783702)) (node (lf 5436416069) (lf 114358605185036) (lf 5436416069) (lf 5436416069)) (lf 811091) (lf 139647037456412)) (node (node (lf 1400875) (lf 1080990361923141686) (lf 1400875) (lf 1400875)) (node (lf 65426780905495) (lf 101165002326036) (lf 65426780905495) (lf 65426780905495)) (lf 1007675) (lf 138547391594574))) (node (node (node (lf 1384593) (lf 136347495350300) (lf 1384593) (lf 1384593)) (node (lf 12550824083) (lf 1022431474018287628) (lf 12550824083) (lf 12550824083)) (node (lf 108202919607636519910162470) (lf 8560118002699601379364) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3391803)) (node (node (lf 10182728842672787832836) (lf 8412553061706957799468) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4228341815) (lf 124806918537272) (lf 4228341815) (lf 4228341815)) (node (lf 15906676909) (lf 1044953867785830488) (lf 15906676909) (lf 15906676909)) (lf 3408249)) (node (node (lf 12013838499) (lf 1080962874132054068) (lf 12013838499) (lf 12013838499)) (node (lf 15906513093) (lf 7674521152677973508110) (lf 15906513093) (lf 15906513093)) (lf 7852564533) (lf 1035923580733145134)) (node (node (lf 59926672416781) (lf 9371954898024021098554) (lf 59926672416781) (lf 59926672416781)) (node (lf 12691792317210438467608) (lf 8560009908611962896406) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 140204243271870) (lf 1035953267681312868)))) (node (node (node (node (lf 1204357) (lf 1144052852877934716) (lf 1204357) (lf 1204357)) (node (lf 34637770711055) (lf 1144046255204073550) (lf 34637770711055) (lf 34637770711055)) (node (lf 1843415) (lf 7969885235038023893014) (lf 1843415) (lf 1843415)) (lf 3227925)) (node (node (lf 9887652997286160605188) (lf 1008923970718318620) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 34638441930775) (lf 1044959918052671508) (lf 34638441930775) (lf 34638441930775)) (node (lf 66527500738601) (lf 828759094633889840) (lf 66527500738601) (lf 66527500738601)) (lf 3473751)) (node (node (lf 3825410069) (lf 8412526041208705155118) (lf 3825410069) (lf 3825410069)) (node (lf 1450145) (lf 5903597691702104670220) (lf 1450145) (lf 1450145)) (lf 17114718383) (lf 9060139013)) (node (node (lf 127005338427555) (lf 9372062981116543303732) (lf 127005338427555) (lf 127005338427555)) (node (lf 12396644407632502259728) (lf 8560117990604973473806) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 7986667575) (lf 102263507337270))) (node (node (node (lf 303109) (lf 837765192095219740) (lf 303109) (lf 303109)) (node (lf 8781505959783715651726) (lf 9150666047623862812768) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206689) (lf 7010555469509138186272) (lf 15101206689) (lf 15101206689)) (lf 3195173)) (node (node (lf 3288473615) (lf 1135032458745249820) (lf 3288473615) (lf 3288473615)) (node (lf 136901614280873) (lf 1022431475360464928) (lf 136901614280873) (lf 136901614280873)) (node (lf 9150666052579047833768) (lf 118759604551736) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375461)) (node (node (lf 1532043) (lf 8412553062806469427246) (lf 1532043) (lf 1532043)) (node (lf 98531217821735768226848774) (lf 7231862344203410636812) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 132506789224625) (lf 102263641554972)) (node (node (lf 7046897705) (lf 1144031961552699446) (lf 7046897705) (lf 7046897705)) (node (lf 16443449493) (lf 675621314140225556) (lf 16443449493) (lf 16443449493)) (lf 136905641238745) (lf 1035930177937129530))) (node (node (node (lf 335879) (lf 1035926877187244060) (lf 335879) (lf 335879)) (node (lf 16174686377) (lf 9298276037806919712880) (lf 16174686377) (lf 16174686377)) (node (lf 130307766132901) (lf 108862389141536) (lf 130307766132901) (lf 130307766132901)) (lf 3391797)) (node (node (lf 14027071633) (lf 810742494550982700) (lf 14027071633) (lf 14027071633)) (node (lf 1532085) (lf 1044959919260631078) (lf 1532085) (lf 1532085)) (node (lf 7584194661) (lf 8560262135479863541828) (lf 7584194661) (lf 7584194661)) (lf 3375473)) (node (node (lf 1318945) (lf 9298167915131978907694) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 5534689832924518449166) (lf 7047094345) (lf 7047094345)) (lf 2007267) (lf 837764097616855084)) (node (node (lf 3959775243) (lf 1144046255204073526) (lf 3959775243) (lf 3959775243)) (node (lf 14564384967) (lf 108861583835156) (lf 14564384967) (lf 14564384967)) (lf 1711436586065690716) (lf 1080981567239487574))) (node (node (node (lf 1646761) (lf 963872580610506780) (lf 1646761) (lf 1646761)) (node (lf 31339638464533) (lf 1022399588314824718) (lf 31339638464533) (lf 31339638464533)) (node (lf 131407143297191) (lf 114360215797796) (lf 131407143297191) (lf 131407143297191)) (lf 3522875)) (node (node (lf 12147957909) (lf 8412679162496524402732) (lf 12147957909) (lf 12147957909)) (node (lf 8523341883) (lf 15235317828) (lf 8523341883) (lf 8523341883)) (lf 1957999) (lf 3187075)) (node (node (lf 1351717) (lf 9150422829054728552500) (lf 1351717) (lf 1351717)) (node (lf 15839396036) (lf 6493974567954688507918) (lf 15839396036) (lf 15839396036)) (lf 16712114357) (lf 1135002772535476270)) (node (node (lf 11611234469) (lf 9298194943326812946490) (lf 11611234469) (lf 11611234469)) (node (lf 14564384969) (lf 7674593214670058078230) (lf 14564384969) (lf 14564384969)) (lf 3482023) (lf 1135032459349426276)))) (node (node (node (node (lf 1204359) (lf 837764092583575580) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122137102) (lf 8855464093750886432854) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 17047486678) (lf 114359276273686) (lf 17047486678) (lf 17047486678)) (lf 3277079)) (node (node (lf 1171471) (lf 1117010363385823260) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 1022425977131155478) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136905372803303) (lf 104465416306736) (lf 136905372803303) (lf 136905372803303)) (lf 3227993)) (node (node (lf 10268893333) (lf 837765192095285294) (lf 10268893333) (lf 10268893333)) (node (lf 13356277955) (lf 78074720927756) (lf 13356277955) (lf 13356277955)) (lf 62129722695729) (lf 131950455947269)) (node (node (lf 1035923583082487942) (lf 1035930175722176566) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15101206729) (lf 8560145012202737745934) (lf 15101206729) (lf 15101206729)) (lf 17114783975) (lf 131948911968261))) (node (node (node (lf 1351813) (lf 1026916379263352860) (lf 1351813) (lf 1351813)) (node (lf 62125695688749) (lf 9372063005305799114848) (lf 62125695688749) (lf 62125695688749)) (node (lf 827491) (lf 7305739403486046912544) (lf 827491) (lf 827491)) (lf 3440941)) (node (node (lf 5435957261) (lf 1135033558256893980) (lf 5435957261) (lf 5435957261)) (node (lf 1116994424494424216) (lf 15235022880) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 892971) (lf 108864402407486) (lf 892971) (lf 892971)) (lf 3506533)) (node (node (lf 51129505521677) (lf 9297996778346138517550) (lf 51129505521677) (lf 51129505521677)) (node (lf 1035937878814244998) (lf 7674638245168773726220) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1085498367919390896) (lf 125353251864604)) (node (node (lf 15637749927) (lf 1117015860944044086) (lf 15637749927) (lf 15637749927)) (node (lf 16376332436) (lf 6789122476433113088020) (lf 16376332436) (lf 16376332436)) (lf 1121531563521933528) (lf 117656804573262))) (node (node (node (lf 1253511) (lf 1144013269854748700) (lf 1253511) (lf 1253511)) (node (lf 3691421747) (lf 1022398488668962828) (lf 3691421747) (lf 3691421747)) (node (lf 9003074085041039229092) (lf 8560262115688654241824) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424567)) (node (node (lf 1543675923) (lf 963864884029079596) (lf 1543675923) (lf 1543675923)) (node (lf 16980074677) (lf 124806381666352) (lf 16980074677) (lf 16980074677)) (node (lf 7315693613) (lf 118760544075846) (lf 7315693613) (lf 7315693613)) (lf 3482023)) (node (node (lf 6509830169) (lf 8855473078959908634670) (lf 6509830169) (lf 6509830169)) (node (lf 14564270279) (lf 666610816350584846) (lf 14564270279) (lf 14564270279)) (lf 1859763) (lf 1116987274514333740)) (node (node (lf 11611234443) (lf 1035930175722340410) (lf 11611234443) (lf 11611234443)) (node (lf 14430036119) (lf 9932865556) (lf 14430036119) (lf 14430036119)) (lf 1720444884832141422) (lf 1144031962022789206))) (node (node (node (lf 2885787659) (lf 1080966172666970140) (lf 2885787659) (lf 2885787659)) (node (lf 12416622771) (lf 1022418280012775438) (lf 12416622771) (lf 12416622771)) (node (lf 8781695141208057757862) (lf 8560081975002093977638) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227973)) (node (node (lf 84023517546404981246148614) (lf 8486529189186280128556) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341871) (lf 1044959921408114758) (lf 8523341871) (lf 8523341871)) (lf 7584210991) (lf 3416479)) (node (node (lf 6641602578041397330052) (lf 8855446060660679245876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535523139655) (lf 720654011879129102) (lf 44535523139655) (lf 44535523139655)) (lf 16443547829) (lf 837768495663366196)) (node (node (lf 130304007577765) (lf 9372026955618059157562) (lf 130304007577765) (lf 130304007577765)) (node (lf 136903762043081) (lf 96767089967126) (lf 136903762043081) (lf 136903762043081)) (lf 3211529) (lf 1080990363332509798)))) (node (node (node (node (lf 1335435) (lf 1026915279751708700) (lf 1335435) (lf 1335435)) (node (lf 97318524477583) (lf 9372026971011221946454) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332555735073) (lf 10067083286) (lf 53332555735073) (lf 53332555735073)) (lf 3408159)) (node (node (lf 81605370723237347941498886) (lf 1035951066443415580) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1515577) (lf 1044959918186889238) (lf 1515577) (lf 1515577)) (node (lf 136904835899593) (lf 118759067680816) (lf 136904835899593) (lf 136904835899593)) (lf 3277149)) (node (node (lf 10805780629) (lf 1035923578652377134) (lf 10805780629) (lf 10805780629)) (node (lf 1459221259681832964) (lf 81373255860236) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 111225344864161882050265136) (lf 95666437472284)) (node (node (lf 3288670247) (lf 1144016568389681206) (lf 3288670247) (lf 3288670247)) (node (lf 16174948497) (lf 108861181181966) (lf 16174948497) (lf 16174948497)) (lf 2039929) (lf 138546787041285))) (node (node (node (lf 188423) (lf 1135002771930857500) (lf 188423) (lf 188423)) (node (lf 11216124826914795094032) (lf 9298240002412830916708) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1859779) (lf 7674701306558673305632) (lf 1859779) (lf 1859779)) (lf 3408175)) (node (node (lf 9731956877) (lf 1144046255204073500) (lf 9731956877) (lf 9731956877)) (node (lf 1414197357364863018) (lf 1022431475628900388) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 1958125) (lf 972881979291402302) (lf 1958125) (lf 1958125)) (lf 3457383)) (node (node (lf 2214780943) (lf 1035923578652573742) (lf 2214780943) (lf 2214780943)) (node (lf 4899528773) (lf 104463000387596) (lf 4899528773) (lf 4899528773)) (lf 958547) (lf 136348368306204)) (node (node (lf 12416589993) (lf 1080989262411497526) (lf 12416589993) (lf 12416589993)) (node (lf 48934106587207) (lf 90169885884436) (lf 48934106587207) (lf 48934106587207)) (lf 1121531562716496056) (lf 131950321729614))) (node (node (node (lf 1253509) (lf 123151745204252) (lf 1253509) (lf 1253509)) (node (lf 12550840499) (lf 1022408384273760268) (lf 12550840499) (lf 12550840499)) (node (lf 1892455) (lf 127554087092256) (lf 1892455) (lf 1892455)) (lf 3211577)) (node (node (lf 1237139) (lf 1080958476085542956) (lf 1237139) (lf 1237139)) (node (lf 16980025517) (lf 15235153968) (lf 16980025517) (lf 16980025517)) (node (lf 1974509) (lf 118761215164496) (lf 1974509) (lf 1974509)) (lf 3424627)) (node (node (lf 15100813457) (lf 9372026949020989390894) (lf 15100813457) (lf 15100813457)) (node (lf 15638012101) (lf 6124994650483552600078) (lf 15638012101) (lf 15638012101)) (lf 8121131109) (lf 95666437537838)) (node (node (lf 12550758563) (lf 8486511182484352008250) (lf 12550758563) (lf 12550758563)) (node (lf 1777753) (lf 7010483406417541988374) (lf 1777753) (lf 1777753)) (lf 14093884496544902529086) (lf 1117015861816655968))) (node (node (node (lf 11476770955) (lf 117653516173340) (lf 11476770955) (lf 11476770955)) (node (lf 12148170901) (lf 124804099964942) (lf 12148170901) (lf 12148170901)) (node (lf 62129454243941) (lf 101166210285606) (lf 62129454243941) (lf 62129454243941)) (lf 3440975)) (node (node (lf 117657945956486) (lf 9371972904725949218860) (lf 117657945956486) (lf 117657945956486)) (node (lf 140200551866543) (lf 1044959922079203408) (lf 140200551866543) (lf 140200551866543)) (lf 8523735119) (lf 3539325)) (node (node (lf 1368103) (lf 8855464075059188760628) (lf 1368103) (lf 1368103)) (node (lf 12322920481182758551622) (lf 90169483231246) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8121147495) (lf 1035926879268028468)) (node (node (lf 15906218149) (lf 1026943867054456910) (lf 15906218149) (lf 15906218149)) (node (lf 15101272217) (lf 101165136543766) (lf 15101272217) (lf 15101272217)) (lf 3326217) (lf 1144040758250029158))))))
set_option maxRecDepth 524288 in
private def p23602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c2f8862505ee103c4ba8973013a053407a89689b470bdc2808d8e8bbb17ac38285dc870302741c04da186be01c26cfcd5d00a5198e35086629b3b137c2984d9b89e6175a365c5090a6d12f636584bc9b3314241154d978bd61bd26cac1db0995364e193836e9b1f17142ee4d8d80d201b40b04d8b9afe25a26c4c4ff0bb935fe2c485da8d5717c43554d5f80a6357c1554d7b8816214a6bbc0df020135a61688d689ae3060c4b44d6f8ae60eda363c4d90d8e175a6b4c8d109b2173a6a6c5010b8a162417985d895b717142c284f90bb11b2621c84688d8f0de42e7464385fe179a21ac1b70362115a10bc43d0882064a0eac5f30d8e12f20c4c17f031207540ed88d1122613cc2e282f70bba35946c54189842e23440c4817f09da132c2798435087610f44c089850b0a11fc6b746419b221c1a10bc4d309e617140c487870f0604b4097863f099617bc10b86f28c7f10fc22080288bdf13a4272898d0bde260231ec5870bad085e2f98701042e175a2f7c5630b95150e37a86f70da1147e25486ce88cf13b46a6437d89e60dde2e285d88427311c0c6cbc902662cfa0c4c189031a263c103c2f512d1062625f84c5040e06dc0d88189131a0ddc26a821286f335b43804377897e131410381b7036206244c68377031a263c10b85c309de176438085f30de6172a1bbc55b0ac6115c4c042139afe26020c6c189131a081c0d984ef02fe141c287850b12e6261c489898509a225a4178818d12de0bec28389870a1e244c6b48c96831b16342e181cd04b60aec0c5c4390cce19ac2f585ef0c7e1aec365821908d20df425e41899b1a06240c58217131d062e0c48543040e06c40db8d711302135c21b84ef02fe141c287850b12e6261c4898985039208dc6bd818b0c7a18fc32085f30bd617b436786c90d7a147c25e837708cd062e287891312e613bc0bf809d0425062610381b1036e35c44c084d7086e06cc277817f0312263c283850f0a1625cc4c38913130a072411b8d7b15b6119435c86bb0d7a17cc2f585ed0d9e1b24320851f097a0de4109418992d20bd42e28207036206dc6b88981086e13bc0bf85df0e0e1c242f685ef0d7a190c0c48913031a14244c289871af611920c4c1890f0e08146c781990a0a261a0c4c207031626144b4858d0312261c2838d77131d06261038189122625a46c4818b130a16340d881b71ae2260421b84ef02fe35ec6c784650c82364637586bc9b130b946c44d8f89de05fc6c58d8d85ba23426c5c1c9046e08426b7cd6f08c93626169896e9af711f423f8d71130135e6196846888d71afc36b868e842f16244b442079af2008c00f84ef02fe1e1c6bd898508d61434282850b1226261c4b9898f12d20bdc2e285890bbe1c0438485f30bde1b3c32186811b1225d40538101013a03d45b582170432146425b84bb0a42081c1c04d89881e25e404e83891b0f086425d83809b0307346bec25b058535ee6bd858d12d135ee22f8d7902ca131425f8d7d1af626046c084af06be15d422e4d7b9af626346be8987087213bc0bf847f0ac6119435c85f30de636162688d838b86172a6c0cd7902ca131425f8d7f8aea115a6b8c4c5097e35c26bec45f0f0e14240cb4d7b897e35ca2ebc5c50bad35e63c38d629adf17146b74d7789de0b7416988d11a3625ba6bac15510a535ce2b985d29ae315c422b4d6f8d7a17b438385d69adb1c0c37942178b8a177c6b282169ad71b5c3214d69846e359e16888d09acb190c36b870881f7029c052801d00ca03ea6b1c1910a1a06526b0c0490322143469842a98552014c6afc6611abb1b342fd4d5b862e0cda110c04908d608840c94d59806e06c40b2817a812b00cc0fc80949aaf03742ac4d55885e14da6a9c3d10ab1313601a812100e1312e0b28178989331241a0833f1895312662683471891354619d8d4f86a60d541b74d4d83aa132a6a0c0491a81352e02481b500e1352606d80f09a8f04c416684ca9a8b036c09080f09a87074427684ca9a83065401383389a7f0d541d24d3d80960d640384d3b98be146462a4d39887a165c2ac4d3783fa34ca69ac2c5026134ce01980948c5f1bc43174d31836201240b281949a5f01240d981969a5b16446934397872e01c2695c2c3029a34a633386f70c3d349e28782fd0bcd3496175809d0291348e15982b500e134862e2858905ea177a68dc5c505de346c68a4d1f8e06199268ec5c504b616241618d1b9a12176268cc5c505da14040e685dd1a120afa225c4370ace135c2254d178876115268ac5c505de344e0e582be9a230d742db4d0f89521a8a681c0f5028d33f60ba8cfb88760c9c22e4cf58aca13642e54901949233d452485c519fa27b468185f30de60b4c5238cfb0b9a173c2b284d913060b544804d038e02340c5244cfd99fa291c68588b29a1b17146874d058b8a34142f986f31a1a199c2f587051a1f176c2ee853d0966172a686c2bd0a8233da685c5c5081634142f986f30b9a14f42a085db057a34263828d078dee199a682c5c50cca1c0415e85450bb533f62e28cfd0cce17ac3828d038b8a177427f8a089a03096415d4cff886e112e0b8844a99fb0afc15e81cb04b2240416f898299f7102c4594cf9829e10a267bc2bf096e172a67ac2f5138d33ce1af84ae99e305542124cef84b60b02254c7030e01129e253806f0951) (q (ReplayFast.packedGroup 6 0x3e222bc43b08ad116e21d845a88f310f423c4477887a11da23ac43d08e911ce21e847282ef00dc0bb417d806e05f20bdc03702f514462e18cf488b310ec22c445d88761172234c0371c01113e26d86bc842f012410b40f381fe27344e389ab12421444234844f08fa17e44e5833b134a199419680671936065c0798c86889f11a4227866500ce17ec2578ca2889f24844d589c70bf20cec4d28665013a0cb40338c9b173e12ac05f84e7089e2d0c46f81e518d917ee033866688d3271c4d585c31242273c37a879708d217ec4e5848109ca26fa2fdc9c708c217ea234c7090dae1afc2c584fd087211a45f8c32d13491e5e2e189c7087224844e7858b09fa1bd438486d70d7e2fc2288c7970a2224844d589c706762694332832d00ce326c0cb85e5190e082465b4bf19ace2692380cadb0e021c0c357843909aa158c223879b86360dba3cbc9211356271c19d89a5013a0cb45cf8af91c32029a37ac2f70bbd199649089ab138e0cec4d280a5013a0cb45cf4393817a0e4a2fdc5fb0676326a2fdc47d0b7e271c23089210b86082c10485f9139e177c38586ad0c4a0ff44da85fb029e05222fdc5fb0c93055443245fb8676313a2fcc591090f15b42dc40f3938e121c4d581ad0152118410582090dea2fc42fc811101e62fa22fcc79b0f2e014c2fc85fb0dc61b3432486610cc92fc6060833b173d19962e1824105460c4c67a86f30e0619943808d0115b6266417d89ce8deb0cec656466781fe065c2578667148a272c4ad8a1b01ea2fc2333c0ff0b86065c257855d1c2e271c4d589210afe32341048e15198e0f7c2d186e70dee0b1437a866719ee26621c9c3410725385e0cb84af1c2d386604184ca9c2f323465982931aee308270acc2119d60f0c19d8cda97e3060c5f84e139946327c2d08c929c23153c2a985b69acb140404e8d211aca0862707c56b093a16da706c4d702e207a22efc4fd0b0a177a705c441099205ec1014e098ada100c2dd4d119732082c64244558ad6344422a4e078b2a15b42e0c3f10b7516fe2df854d0b81373e2028dce9c0b047408d85ba9c0715b42ac4e0180b200640bd4dff8ada10042db4dfd8de61c0c33285ec9bf712a43574df98e9a1d24172874e9beb10e46fa4df7806a00e41dd4df589fa16346fa4df385da37ca17fc2ff0de937d60c184649be714042e5c5c30b9537a601a80391bd137c601a80390ada0eea326c4370d5e1934224827308fa0a7c2dc4def8ac637b626a8d829bcf10f46f34deb8b22376a31cc6d70c7137a61fe83b48b9b170c2e64d01839a34026f3c4970b2637626f2cd6d02fe08d41084d6d892e176628285328b97172c6b685d88d031b5c3404de3806600e41ba4de183961e1a35ac2730ca71ad436b86528c6f1acc37586369bbf131c29b4ddd833a2b3a6e5c0531b96023a6edc5070bcd376628284749baf142412485328d7b10ec6eb467f8d7a1bac33f4dd78ad6127422a4dd58dae1ad26e9c4f908c5374637185f900a50e4e1c986858d0a014a317c0530c5e05ca6e0c6b30dd61be26dfcdc11b7e16ea30ac6ef0c29373e20380709b7f04946df46dd8dee1b742a54dcd86f60f0c3db460d8de218326e5c6030bed3726315815a9b8f101c1d180709b7726746dd89d28caf1bac32b46df8dd61b7c2a5464f8dee193a34bc6e30d2d182637786089b8b17cc3354dc385ca274a235c58b079211ac23146038de2180a6e0c1271b7f03340384dbd85d236ee17689249b73033c038462f8c5e17da6dbcd070ca936d61f58d5d80a6357434c4db380a60e54342c6850bf11fd61a6811308420fac1ca86970d0b1b8c34247f38fe61fd40384db1825201c26d7c249062536b6128824f00e136ae1228da98a1208ba6d2c40b02aa109a6c5c3170765190e28786429afb165c28585e69af7171c1748d7e8d1b163c6d245ef8dd61a320c4c5ef12de130c0c446838d5a1a0a6bcc129037e03440384d758ce619ba2f7c5ef09da23426b8c243045533be121822e92d319642f9c6d70d7d17be2e384cd0be61c0c37985ee8be719942f947878b8e0ba46be45f3839625a42f6c5c719dd17663808665057717142ec8545057517ae68f86f28b9318fc265418983120b4c4c642ff8dee1a920c4c189131e10444bc85ed05fe35ec0c4898f082225e44b985f3099a170c27289810ac6172437a85eb0d4a35d421345f38712137c4c345ed8312263c20a897512e61e1c21e843f130a0cf41968af885ff0bfc0c4898f082a25d44b9841112f217cc489809d0996141c2858987130a0e2421c832d0b160e0c33f85ed0d7a35c423445f38a1e132a17fc189131e25cc277850309f6244c4c282ff0b2e179a2eec4391af1081e2f98701040e17723c1c58509f2175a2eec5c51b1506263c184bf0bba244c0ed878705f2137c0978987031208cc1158da78186028a6d2c0f50539359e19684628f07359c169898d0bba244c0ed85c50f0e1e0c097812d081e18fc4b98975099613fc2c385090a1a261c4c284d11b3610e419687010e0e17cc2f686f30d7a172c231855b0ac611f44c0832708a9359e169898d0bba244c0ed85c50f0e1e0c4bc8d7b025e04b431f84cb09de14344c285850d8e359a6b4c32706de10ac1d945f18aa209941d98321005117762e2850105ee177442986f50b8a0b4c4c685f112f2102c6b445f19b46) (ReplayFast.packedGroup 6 0x3cc0368d3d1ba626ac07f8dd9134a271c27d83fb0822273c3c187090e0e17cc34d8d5b0aea0c941d94dd99a7a03cc202856d1c5d374e2078d3d9a7a272c4da8dd913560f842ae89c70afe10e44d284fb1ba638c637185a30dcb1ab43724dd981e60fbc69e89cb0aba271c2bf806d134a13ec20a89cf0f061c2438385f30d3637642a68e2f86460eca716cc59189e0f0c5f44d3d9a7a03cc20b85910ada10046ff835f076534f6079879907ed115624f845487ef16541fb806f00da01a42b68dff1a7a0d7c1dc83dd1c57036407c4e299b2e1b9a713c0df1c3b046c07c496782be348a490c1c3095503ce07989c71242273c27c85850f061c146cb89670f3a27342b48e018ba613ac7004967938e1e0c383869b0b0a13e414f89cb1c3a15746e985a48f3b0ab44b387990f3a348c288856511be024c27683751b060c9c70ac4d5137d24860798415124238540e184ae924310544d589c7134a0cec19689a50b22349c490809d1c322e7a712c5650b99380670088de83b308bc11881d90329192e32585f69c4704840784e2184b20af270fc269003e04c270cc081014d35fe2728d7e8ccb355c078440798be31642d08c3c847f17dc325823e87f330341e18cc081e70fe4079806500d6271c4d28407139612bc20789ab06760cb46568cdb0b42335c093811d189e305409f8e18880f0fe4079840700d616fc255856b17e10fe61fc80f300d619942578e159356272c4e389a506760cb46e98cda97e30c9c1d9466587f203cc032879d082e34b433243f9938e03cc035806507f2272c2578bf1136a273c3c187070d361c246ea8065074a0fcc70f89cd0ae635dc70a8d729c3f15fc2ae8dd319da168c20d8ce49c3b1fd44e64bf18b32349c4d289c71242065c052809d170a2e445d384610b422e7c1e78ba287f3165403583f90b7e2fc42dd40f381e6271c21c840f082226ac4e789a509f21e0c38485f30dc611f436a8dd31395356e4e589c7137e129c2af84811ab5364e2728d929c37020467b4e19973e385e04080a29c2b0ecc26689bf0636157c24084468dab0ff42df43c98b161c2438385f30bde1b541e4847d07be16fa705cd510ba138061698d1b133103ce4e389a509f603cc4e784171c0e1c044e587830e0e1a6c38485f31baa16142ae8dd31bb215341e883b306360c9c4df84d5088d37666e984630b460ca41ef8d6507b9374e23e8481137e36062728d8081e726944da80f3138e372c4d5833b065a374c4e5840907c2335a6e9cd2d01e5372e2cc8d269aef138c6b940f39aee03ca6e3c0c50149192606781608bbf0f3c20440f381e626d449083a5134a033c062809d0c922dea079c0f3082a177a6d5cb7b02822db26d3c14f06250aa60d582a89b1307042554d6581be03e2380cd1d1399177e6b289cb1242273c17b89c70bbe1c146cb8701099a13a44e68d678aba360a380c7011ae62732380cd65139624844e782f7138e359c38089bf1b0315d46bfc3271a2d35de20780f2848317dc32582408e0312043804d67894e12bc0de8cfb8aea33ea6b2ce0701e52fc62b584aa81e703cc4e389210f3a2fc419d89a50cca02740618b9e97e32fc44d54d6387c2168a6b0c1cd0585356e2c584630b460f0c6104d51881621926a4c0c3014934ae18b833881e71e740798d1d89d235ca689c5691a0313a42e947f585a60b744cc8d1b11bd19362b3864c8be3099c2f8418b8a06062a1c9c04307251c0e0158dca8d8f170c36346f78b8e34aa378c43b1c1511ae21c846a8ddf0e846e346eb85e2359222ac43b08a91ba605d87f48dc7162c6b346e18096354236dc2e91a39177e2e285de8daf171c68046d58872374a366c5c71a2503ee02380fa8d8b0b946c046b98b8a35fa359c07d1a690afe2e382be888f10dc22344638872118a0b9c02f02e50c76018831c811b00ac046408980560222045c02b0115023e015808e81ef00fc07b40e9805a03a204fc03d013d0616020818481d700b4075431f80620c7a0c3c041030d039e01680e6865f010c19745db8b8a176a232c43908c91ac637b86b08bfb1c0c2fe46ad8e061ae230ec7030c3918c636686308c0f1b3430346878d9a1b1233ec6cd0d0d19de37186768c1f1b8c30746738dc619f232ec6730cb918ee339863a8c4f19cc31346918d5a1a42312c6ad0c49186e356861a897b1b5c25e46a18dae1b5234dc6eb0dd1194637586508cf71bac35946718ce219ea344c6710d3519d633886888c971a8432546358d4218d2319c6f10ce917fe37786328a971b842a545fd8db6152a029c5ff00a517de2fe80528beb17dc02945e98bea014a005c5e9001519be33786730e1a0dda6a2c5c51b110b0e2e382c2857b171c15e42c18b8e0b022e8c5c30ba1173e2e185ce889310dc2244cf7808a369a67ac43d1bb1312e0e88daa844306cc11047978362358237ac0491ac502560648094886b10ec21a46bf8096356a35ec0471aed18f627f863c8ccf06c462545fb806a35122fcc0351a9106460248190832701240c94195809206520ccc04903310ce60258338867b012c19e433780960cda19ac04b06690cee025833a832f01240cb4179806e05e20b6c44102d90c6621f831881e300d407840a7808a029a23dc43d08f503f602380fc8203011c08040ff808e03fa052c0450149028602280a08147011405140f9808e))) (q (ReplayFast.packedGroup 6 0x3c3e1ef85ba9e1b20dc2b38f0b85b620aa6bbcd77107d3c1e0e582c29aa3156c78387051e1620fc2ae8563107a20dc6a8878310713c2e2ad8d009e13072c4084f079b2e156c7838d01107d3c1e2ae8563094220f441b883b1e0b0c9c2274f0189e615f42458d3d06ed33f62768cfc850337bc140490f85ea340a140cf01094213446c1855b0aba15944878281125e1fd61778d04850310ec1938d8109ca2fc422e83bb05021fd4775894c9deb3bd43844f01894213446c18565059e243a779c32709ca117414483ba9aff18940a3490f921a243c678c5750fe912862688ef919e210642508efd107a20ac6bf848b1de51b4635886d09de715f44168e7b05423a9675287069aff20dc2ba83271de638f41dd83f30bf1128626884f30af23c042be855d0ba2175c38487070d421a6c250847d091635fc41b4f038916112477d85a49e0333c441e4eff8916111a77ec55d0aca244a77dc6b10dcd128628d841b0b45127e272836f06ea345c06584a1093e01c277cc40b0b9d3bde23f84469deb1a8428e4cf18ada33c426885cf1bde102c779cbf1106d3bc62c4882c9ddf15946c14cf187be13442798eef0816174429e85d70e161aac6784eef9dde0bd44164eef9de2102c2798d8f0e121a8477784d11b0637bc2b288370ada10ec6bf847d1dd6146c12f838912153bc626885ce9ddf13442e784d109e6102c7774cf9870e33e2777cd830a7a15041bb87051a0e0af44174eed864e0eea0bac4e702e934f628f851a92032404514449b893634f423d4eeb8b5e16a42ac4ee9823616cc2d68ee781fa038607085589d6b047475a4ee581ae03a2309c6630c253b8e08d81b5056d3b86059802b007e035c2fa860d1db93b7e26183728a5304cc04745238a52148c2654edd8266039a76dc57708b93b6603584089daf01942044ed581960e92769c35906753b462a683b69d9f12fc1b94ecd824e1022765c06f00ce0e92764c3451ba13b1e07a8e8d18353b161b584ca9d87069c017803f0212367a760c3ab0ab13afe07185589d7b035c0734ebb82ce05ea75cc28101e13ade0d881909d6b0f5407e4eb38b6a0ada758c3d706693abe2cc85e69d5b01d404f4eab80f602fc05142bb8952347c15d4ea986ee3a9e68482c29b4300e46d04ea58d361692751c57907713a866e084469d3f15141614e9d815e02b46184e9b817602c45b74e99869a2bfa695c3531a553a5e34d870683eb07d40bc4e9585d607346928d29057d343e6c78d0f084d3a4e0c186ea9d2313642e74e8f86f2173a746c11901fd3a2e06080a49d1315742e64e878c0e1842742c57d0bb53a0e12b82989d03072410a4e7f8af2156273ec1710ace112273dc2f50d7139e617b85da9cef07441174e7582e209ca739c4d509b223e2738c2c70ab139be0c1868c9cdb166c2ac4e6b8aee345a1fbc56b07ed39a62b28e6789b217424abc50112ad39962c9856e9cc716542b74e618aca174272fc4ff1a4139762c8856e9c97096c7254e5b8b1e160c50d456f8ade0ab42dd4e59822e03e20bac17508ad395e17389f69cab11f423a4cfd8aea33f2729c235042939460e585ec842b027428182148bfb17f43794e4f84b61a32726c1831909392e12b896c9c930b9c723c25b0579391608e80fe9c8706d40cb45c980ce01ac0b042cd825e04b416685c89c830c841d941ff83fe132a71fc1751c67139c22e4e0b8776049c1ae84089a170bbc68545f1825e17c2700c25f0ab137b626a85630ba135a603f8d3287ef164c1fb413d8dfa186c09e4d51892a35fa4e7c3790bad269615685b8884b0f8421249998d4a1a8c6cb84a90ba212cc2eb443588fa16da1fbc495086903764d28999139e0374719855b07ee26d420789ab0c7a1c146cb85751aa10fde2ad84ff0ada15d44e589bf0afa13542eb87051b2e382a06ec9a51332273c27f80dd139615f41fb8e0113990fde06e89cb0aba26944cc89cf09fe15f42eb87051b2e0fdc3fa8d519bda26fa3fac4e51ad110d62398479097e143421a8d5103210fde4d28999139e13fc06e89cb136a0fdc4e6857d0fe90fde27f857d0bae1c146cb87070d3615741fb89bf09aa382a1fbc55d01e735fc5f8847d07be168a06ece3f134a26644e780dd081e26ac31e87091baa03cc1fb847d092a26fc26a8563088e0c6c1fe83b287ef0374079859307fa16da06ec0f30b26266421e84170ab2390471f89bf01e6164c21e85590f320fc41fb8e070b6e11f406e479d86f2360a06ec56309aa1e7415682b50df63754223831b077203740784e418b2612542db83cf08e611e425f850d086a34f271bc50d08e535460b28456933326646a88e338ae627326a8c415135610444da80f3133215b44e583e11aa215d46be8ce9075638dc2048e3500ca0cd469f80250d660dc24ccc0f31c66266471fcd011399385618b83349333105420889cb1afa157469c89991c2a38f65f88d7f064e0d942048123077538ce20a80f31afa165c21e8e33137e34044e684d50ac6380c4ccc25505c60b2c4cc8e3b9b0617ac15e4e338b2e12547198e370b6d38e604e8b909c6f142c2cb835706ca11ca71ac50b0b2e11ec23981b7096138ce2858597092a16e42398475036a0cd40138d2d0321376617e8d7c9ba73154627837b16f5356e0db81909a7b05ac0c849c79aae09ec0784325863a19c402940f38e02) (q (ReplayFast.packedGroup 6 0x11ba563cac715b2067c5674ac7835a068c563433986ae0ce2780c51915ad35762678f0094af10ec21e8a571aba3cce242848b11513cc623f898681d3045c074446f887611042374f2f887610f444f848111393ba67748a23091628a2774c481090a2892555c44515553b8e021803f152d3ad600e80f09d63154c21e843f066e0f72751c3650959357621d843d1a8322cc24088aa9a6334c4210841f160534c657e841d15f52a3e21d8441037a05ea126c24d0a6d0ce621e843f079e0ce2546c7250e5201c21edc03507b5295e21d843d0ce322b445d847f11690c7e0298671063d1fb63828d0705791e1621d843d00b60164255477d8efa29a40998a8c8efb04d409b8a568d0f1a1c5598a6902663ca454646878d0e296c09a8f2914ad1a1e09b81391e522a22325c89f08fe2282248c195045511c6325823c88df06ec0bd4443960e04d409b8a8f14d60f6e06d807d0c7d0f56036806b09550cc61b1852f04f703441d2421b89e615f41bb41758aee05d2026c03f009a2db2028cd5d07cd013e25f84c3045d0136542804300822e7c5c2827b08da11c41ed804d0b6e16e41ea8ee8809b2a140208b8500862e7c13d847107b603840268eb5174501362378443009a01045c28ee317222a140218b9f04f611c41ed80e108da2e9c22f8051009e168424886870d320cc410d80fc88df01340208b851dc62e445428043173e09ec23883db01c211b45d38d5916fe11bc5d185a10f0a3cbc38cc26f0d2b03c45ad446f80822e145428043173e09ec23883db01c23ad21edc043173e01045c2827b08da2e9c238804d150a15442b685751dc635645c88b7f08de2e8c76083af17361df45ad427b80822e140218b9f150a09ec0ca802302d61a541ed8d4101f91a560218b9f00822e1413d819500463ad45d18d3116fe01342b685751dc62e442378ba706b212b2237c5750ada1fb42d08b9b0f0a0ec41378b5a84f701045c28d3116fe010c5cf806f00d609ec5d183d50672009407e427b80822e140da8b91036e2e9c035804d07be16842df878504de2d6c074c0d901e101367588041170a010c5cf804d04f6046c08e8d4117222e8c23685a1174d01361358003009a09ec077821b16b61a5430680e884f709ec2bc8041170a010c5cf8a850e31086e0268051023204745bd8ba304360faa198c043173e013402883bd07aa0fa45d1427b84f6010c5cf835706a63a8a13dc06d0af2010c5cf8a8501b20cc45c8827b08dd0cc60218b9f06ae01bc03680690af20cc23f6c5a1088a1fb23bec26f088a1df238cc0fd004a03842388338866301045c28043173e2a141988195004605ac237c3db01f90cc65d18041170a010c5cf8047150a11b4238846f174e03842d080fd0e320cc403843db87b61562758c04307ae2e7a6a0c06d00d6350269fc1b5032911be23684710b6d086e0208b8500862e7c542841908422e841aa8eb107ae0cec012802708da11bc07e806b00ca064469f84df0a66086c2934f2f822e046c5ad826f17213cb60b281769e5711ec6ad84729a2f11740de8d168be3004c12f85510be20c841dd8f29824617e277fc55f1dfd14b626f839f018e0dca293c52d0a4e132a793c539062216fa790cd2300e212942df4e018b120dda41fc5791c01128616784a090570fc473144a190563c9c41f84a10e0a365c28882d110213c5e23e8d808943128478b88409de310f42cd8e7e89433bc44198599094220ec78dc5071e3514ee6d685398a7612fc29c4ef19de21044420883109fe18f438487050be6365c250883b1a3a20fc26f839b1e4214ec29b847d0a0a20e4371c4390dc53bc61de8ef1082d3c9e250883b1e4b13746b94f21894220ec1e4824b10223c7626c8d829e2f39ec4164ef1906a0ef477880ff02360474250883b105a0bec6f582cf107a20ac1f082a1195d3bc6250883b105a03d44188835077a0bec6f58d7d107a20e41f0832d1e2e306c1ab8c148e3f174471485a28943128478e882d0b1e20ca250cef110823c842508f1d1e4a164438f8721025a04bc31f8e030596179a792c835106220cc1e4883d07c238c441c8ef110823c8e17d8d7c89433bc442088311e4220d478e88330792142c41c84a1107a0f8471844a19de22104169883f0bc2131438f87211c0612842f84e3189ea10e42428e309e433bc420888409e3f046c07f4f1d9de210544204f198df61a8428d4dc99ba23722778cd1d107e134427983c91de23c4e3ce85d6939f122c2d144a189a20ff41f8883510663c64789884109e612842c389ce9e330fc420184011e313c6e17d85e69e3320b441980ff01ea3c5e41c883310620cec78ac32d18293c4e1f8883307be16442b6843d0a1635f441680f51e2616447014f13905a163c1e48f1310560ab42dc849b06520f2c3458d971b053c4e77786f9060617bc2dc83cb0652126a786c31b088d3c2e68e883e8c8f180c3234efb9df6168a372c5a30dca118a6bbc5a51aa31a6c36943c9879220dc2b185671e1620fa1e4cd7710623c346a888350aba20f41fe853f0ab616fc70385bb092a20cc2c88839065a21041e4863c9e1b156c6a888350aba20f41fe83b70aca0a144154d519e1a20fc2b188371aa221042ae883d0b221594415853f0ab60ab42b785b91c0e0f7c23e849d092a20cc41d883909e211ac788c32d10613c366b984e31e19) (ReplayFast.packedGroup 6 0x8b281bc06700ca0ada0fbc4df201507b60f681f7099540d61cd853888ef141423b503384920c02740c2371d013a0e1508e82a0633e543ce502f8de612e468f87869cdb10f4736502d9c322e92815c25b058538e61508e38a053138429950058a0a4012368c48b0da13d862798f60a04b12fc8124cef8a1e33ba813c4d10ba14096767837506b60e920dfc1bf1899408e0328252824b04940b0502183961b6a80fc1830cd2195c14b501d88fa375a80dc02302613f5624285831b221a6c7ea828d0b491b26364868e9b8b1b146e28df4a033375c11481b703b13a4e0e48e92a02f3aac7c58372a00b136c8024efb89163bec7565015836e065a809c1831fa940462be8d9a8ca710f42538b0a8c6f133c11b8e7d0c6e383213ac1711cfa194c13a500f89fe1fb2806c2ef1e0d402e12486caa01309642be8ea985da14040e68ea8a00f3e0409847ed85de1fb41bb5005892614ca801c4e1040540063828d970a2137ce0e584d91be5288e2458a228bfb09642fe8eee9fff0bac7cb4ffd8182028a7fdc1b304a53fe632e86929fef09f42ac4ff583c2132a757c50f1d5d2e1e6178bf5027e2e1a7f9c5010f393fc627984d10f3936562848d949f4314247d04fef8a1e36527e8cf811fa13fb62878d429fd731645d1813f18353fa662e8bd702662d2a7f3cb95181204fc6214fe58a1611ca7f1c039006e11727f0c16504053f7e1cd8fdd89be0dca68bc56b1a2d3f6e2c984729fb30124025847a9f9313c47e44fd7881e22527eac4f1090a15fc2324fd388fa16f231ac4f50a39002e31a800a9fa33afc0984fcf89ae111a7e6c32d19a93c0e036806b09611ad6269817109163c0c22485450d693956267848b0a351b4675686d10a3508466b586a1042214740bf8e549f97142c2cb847499eb166c67a4fc9890a14727e3ca4f147e12045234a4b8916292a609c32d18253c0e2678f029f8b12fc1b74fc389ee14727e0c4951f7f164c23a4fbd80a619d41c7445788fa05bc22b433380960ccc0144fbb836a064a7dcc0cb1ecd3ede35686ce9f6b385c1144fb380fa0dca2cec50d081e16727d8c22b19ee08ca0f5c4d303d5345e22e8d1702ed1b262f986c883ab07543674faf84963eb627085369f57060c14b82111f5335ac32c4fa788fa05bc7d242cd89be0b327d2c4d50ac611221cbc39d072d37f66fe8d829d4b341c161421b89163a9410d4ef589e6133c10d848b1de93e8e2c885e69bcb37946f34fa183a213842654f9f86b20cd27cec51106f2368a0a4c501013a05241bb4f9b897e15342f34d779aee14727ccc2f31f0e3a5c10d463b8c761bfa3cec79d06ed3e5e77785eb0dad3c1e12c8f069f0f0a842c185a480070434001449f8ad6127a7b0c4d11f2d3bce0e08f86864b0cfc192449b8aaa126a718c58b1c6119de1a886769dc315f47b04e59820e3b8206cc0d91cb115de2bb8ef29c7b15d471e46f189821bc27c4c50b1f313d4e2798e008d3f043c34f4db7808e36da046c0b501193b760868edc9dff06f47a94279837a3e220ddc1bb04f13ace0e18eb29d5b133c77f46e389f61b8a74ec0ab1d5907d60dc81f49d3702c474e4e73817a3a6a71fc4d11ce52fc62ba8bf08d8b171c362482f894220ba05fc07b017d013601e804c8f2f15dc71f46bf82ca1e5a1a9c3530d7d199e01b86669f33165c7954f7f84c63dfa7cbc79d1c013e5625984b71d513e4e04e850305ee0ddc3848d6b0d02086425d83849b6306fc6d84f918aea116a1aac35506753d4e1af8f5287630ec42ac4f8f807e042c6e84e6b82ee39ac0bc4f8d8ad6115a7c5c0c51c2d3e26229817a8cef06bc08a8dd0800b00c433b8dd1000a0c72064c0c91ecd3e1e2978cfb09611a7e13780ea8c0f181c34f4f859c6a129a7c1c0c501413e0604284ca9eff09840144eb782ca3ada7bec4df099536e609680289b6f04646dc429d84b60a746db82c29ef716646ed4ed7876a0ecc2bc85f8846301a476b42298462131c1144f798e1a363a7bbc7051a0e391a7bac50f05fa076c187822e9edf243c313870d1a413d767ae836e82933dbc0a44d658232359277bc4cf1ded3dce0608e169ee339ec4878f6f8c4a1c2a7b6c2491b513dae010802502613d961c48f649ed3031c7b3c07d1a653d9604e8ba09ec713447774f618aba3c4a7afc1cd0db53d762768d3306e13af60828ebc9eb7136c22b4f5780ea3d5a7acc5a107d133ee2728cfa9eaf02ac0454f55818a028a7a9c45309593ace0948eb29ea30d5419a4f4f838601c27a6c0a505fa105a331c6630c313d2e24e84db0a65352e0948d4a9e930d5c19a4f478c52056a764c0431d913d16007801700e13d0e0b382689e83003400a80708c27184c0754f3f81e215b46ab432580860c54192427984f205ea79ec2850bf501fe03f84ca81cf0f4c7224003805a056c314862b0c1a374400180e69e5b06c47964f31805a3cc2126c4e1049902fe05f8d32843b087411184ca811b07940464f3b88a2356279cc5f71e6f198c1514f3586760cf40348021014138561f8856d077137761d284df06e92b0e1a98e1494f70f0c54f4529816614a2152c1110549192e325889c92ff02b453d497d887610f44be8981090a25fa55ccab91bba2b0a798cd9f0c22039a797cf3113092ae60d481a3157118be0b1862e94cf02cc05d8a6691473cbc4514acf850e)))) (q (q (ReplayFast.packedGroup 6 0x1ade2c38376870308ac4f18a2b070223cc35b894d05d61b3451384151c7926de23e86e28d6f0e0447984d90456278c0e58a2b136e42446fe45dd81ea0a72259c58b0bb90e062768a2b070225347f681d105fa090c21d8cef1ae23aac10182d91ab10e061c0822b13c63ffc73489791aea1bfc50a438194561adc34184b3096a13542688a27145e10ec2838fa1129a3ebc502838707013abe26c906c9d4f16347f24e69839a41f26f0c43d087612b2515ce6909aa289c26c88f319fa25e421d8de1145e28ac7d0894c945708ac4f182591cd213545138de1145e28dc7548585203e28aa734ca370456278c83b8a371cd213fc5024e69946e08ac4f185cb1cd21bcc254909506ed39a611589e3039623cc7778a1512f1172e2e58e690a823a9a734c3770a7a172a6f0ca37136e13cc11589e305d216241bb87051a0e365c7b189791bc228544794cff85d23d4a35bccff11e63abc51a86b7145e1bf47b182d912f133fe3368cff045639a44f14eaf9d5e3cb616d89789cd3072c73482c29d5f19b411589e31c4239a6115908f13c533fe11589e304b626da50acdef19fa289a35bccff0d6e39a447984df2016375c1cc839f08fa285451381bb12f20b6c51a85631f9e0c6c7b38ddc942b33fc26f8dd708fa281475782490e161b0411589e3200a28ac3718a15082a28dc2c290929d5f13fc27d8a371bb228aa734ccff0a123ebc818836303a213841248fa1209a10ec25681bd036e412c1014cff8cda08ac4f1894d0d8a26da601c4d11f2d1f860e88d708fbf06f40bc422b858a08aa09ec13d1cd108ae4db82d3146a08ac51b82d111e61f7c3f0812d025e18fc67f82c9059e25e42b28f61145e137c7be8d950a0a28144a68e93145508ae3ef87e1025a04bc31f822b0a0e2fd61648f7c845710544db82d111e608ac517894d046e33fc50a86bd01ea2fd46a48b63013a2812115c2cf1d5e143c0ed82d1180608bc11580bf1e5a285467f82d111e626dc35e80f516462fd40f28bea98073abc50a850f03b604bc67f82471afa28ac5028fb1136e1af4196819501ea300c013833ca1331ae44db45dd89f6177267fccff059e25e267fd099140a0b8c84d8cff1bb6141c2a98f7c99ff426c17189b705e225342878cff046602047d84cff84d60b44796817f05a628d451789b705e2253427a856511e61364321854d0af616642cb8a15145603d419685dd0d761b04358869107960f7c67d83b3144e0c6c67f509b83b6253417889b6a13328dc17a89b69ae3143c6b8509780fa00a284ac589136d424e1778376a123349c2aa854d0ac6418c513508f85ce26da2f5c5eb1ac130f65c88bff027e30f26cec5071b39423624086e28d9b1b342f58dee8dcb160419684fb0dc9358e2c08d62a1171414795508989fa118a843c4df07360dba842c2cf060138a664c844518c9359e7148d66a10702745b6442582aa1092372c4810dc93e4e2548d4c939b27d46bd89cc99eb141467a847302fe3e4a74bcd7b10d1273e2be90111d2e273a7c9c3291f2542062c38896a0ff0de46c7507d85d60afa83dc92305d224d274fcd8f0bb612e474f5079895a14e2318c6310cc11b2636483cc8a8b1e742a28e3aa0ef0ba44db507589e6363a836c1cb1bf93e5623f86e2948716247ca49f18a123df24f7c2fd1bb514ae29584ca93db137c6ca49e98a1e179a4efc57f09a2121438f49db82123ce24ebc48508fe290a4cbc3fd126315b42dd44558ad6115243ac49d0a711156283859108a91eb60a18ba48d53275c4f489df1a3a27bc3d689ed09a221d420581550712109c35486a50d42365c8278ded08fa41b23d7ced107b91eb64cb89e9082e137c4ef88751a3a27bc20587ad0f5e276c2e48d8d0a5a24c418680711bae381c0938bf10959276e4f489df10ea34744f7840b02aa31724cbc9e913be21d468e89ef081610544ed89970d7a27c2839c0db1b3702040984d3d89e634f46cd4d7986360eca22ac4db093a3d2c70784550a6235e42dc4e879d0e3af2498c9d7126202747458ba493e303d460f49e99a3a27bc207841113b627c44eb863d0e0a365c6f78cf113d141c61bd8c169e9f0d8c7a7506f8b0e366a836cd8113d141ae2be85d6a0d31a041c2462f833a18ba833c1f90191419608f85f8a0c341847b35063887638f46a98bf0a0c30194078505b8df2360a7d2cfa51b8237b2817c4df20b5194e06b8f308be310ec329401b803617c271eccf11c7939f62c3902e8377135c73e416782ce06ea82fc0670961417626f8532a03f124c6c04fe584b6407c3624f09839a3c22694c5971fc934960aa86c51a52349282dc39b0a6d416607a8c0c9fc7141c7d744e389c63f8a82bc48b209d41562498458a0a71a848274d518916273c6a8904ea0a30554623504f89ea0e2428d4e55891622c2322c50b08ea3f940bf832904320e0c341864481f3038407c464789ea0e2472a41d383a6064211ec6470479413621e850d1a85412e755822c9e1b14d41b7847d1e1903ce2ba80f2a08315e41d983b706464102824cd071c413e1e2b08f86a08f3ab44e7831b07be0eca4e7c55f139d41161ae83baa087070c29c504181de01c281fc31b077535ee1748f771af540ee81d8de083ef0e6c0fb503d890a1b8a81dcd750e1a35ea818c4e11bad40be27f83769f2b096c1748f951b0640bc818503983a2) (q (ReplayFast.packedGroup 6 0xe462a9843b087a153c1cd8431065f129c49085ba842f10ec21e8390813f10ec21e8aaf06b60da452d802b00ea02ac04586050c02182404f8205065e085c552820b154e0e462978d88865f183c339803d156a0d141c88ab1075a2a2475e8a93065e2aa408781af1ba10cbe69f8ab5068a0ca4780832f077a3c7a1c8c345007a153c1ef8677076e2aa45678aa303523e3c06c8a9281ab0d0408b8aef01aa0e1c260839106e510fe23f8531110d0e461c3873107b6393a06ac0b1007a10ec21e90911de62a4c44188850e620f6c21f8a8901aa04146e6835d1d7a3cc4308819b090619f455a83910a2612aa848c387211f13041b9507d887a0d4a7a2c4c5098214c26aac03900d6015c032812720823d12066c0c70072154c262843b098210f41af8dcd019a047c0b08d551242265c2534f458a9e0c8c1db811f1e8a03c2779c04701be10fa08bc11715de153c77983b706d241dc5448ab30272296a83bc42b20d7033c7acc12702c13bce08b8ab71c9f153c1db84c1085a049c1b98dbf818e0582066c0cd0aa6153c0e08e4f1b7e015c0b08311132d37362a783b6822f2bbc01c84c1075a036c08b8ef31b9a3ecc31f4dcd955e2ac4023804b203e2a4c6e68aac9de7036c260811f0bf23ecc761c2cf0261045e1d6843d06b60da41a9803d0aa63b0c77481171562296c55683bd07ba00ac03a80ab068603a41448f3d15462aa40d381151ba2014c3028689011a0fa455385a106622ad2761c42f156d045e01e843b08823ba45588a5b155a01d405583431e7a2aa408a8ef300d6045c077817b15262a8c66c83c31d86378434c8f5915693bce7748f3d155204541a1802b0bf203fc1448a9315460f0c0d38ec31ba21a6430283e9011a167c2d08aa71de62ad2829c11f02c1412e4908996a03f154c023804b07b93f960918fcf86c21022774c11f0c913b2621d843d1dd134060228fce887f110421f8033212d28be314860d0d3d18c60d68ec882e7070c2da8a2e812b0a9c318817280f701ec04a4533898a13046808fe5042e14ca7f2cfe50982375c80581b7145d3f962a9854f1a7e3f9251ec5530a9e28f42dc4fef890211fc1194fe59ec216e27ecc51d0a8636120d9c43d088206cc0ca4fcf806a110421f808101b600a27d8c2c51b353ea626884d514813e36260854f0ba53d8621e8441152b06dc0ca4461952a2a7c2308a969ea70f6c02a8f669c230ff47084acb95962bc2780cf0115593a6674c8351069e2bea74cce9916093cb61a2834316092b2e57f846115953c065528461156934fe21e84411a7d1e963d287ff03061dca562cb0b15de11145624edd8386154c21d843d0a9e24846df85369cb73d046994e4f838237820dcc43b088206e26b3c43b087a070c6b34537898a130429b4d6786be12b22d2cd670b4936be0db81929ae3069c0d58aba9a0310f4220824f0492064a66cc5530a9e16ea555caab154531be12c827298533c045834c27958a2b7c0f28a6c95d72b14575826f1521085e0db821694a310ec21e8a4f80d2019c2554a458a322b7a0dcc1b902f1001e0038edc947b154c21d843d0a9e129c0db8a378b760d942554a3586c20e9231bc1c90c6d28be1b18de09437137c1b78375073e3d9a50aca15177a04dc58f4a15826a04e45964a0b98ba33a42108ce293e7327463781e5168d278e01a8033006e2efc59881331851277e20f841d19bd272e1f885b6930f128c252807092f31b8c354495b8aba277a481c4ff20d522ee26a878308fe414c3844803865a1aa23e0c50b0b2e3f62303c1390116181c20647bf8f821efc01448019bea1aa235cc2430405188e7e084e7092a3adc7c6414985ee05221c0c4c31bc508ce45d8a1502aa08cc4f988bb0702188c17d8a0b0d72256c70c809d172a0bc44e546b98c4608cc4f982fb1002200c45d8381025e04b431f850f059e076c7f78fed1f62261c27289030cce28f40b88c271ee63dd2311ca5113c608cc4f988bb07020b4c35c8a4e870308cc4f98a1508160b4c52742338c4608cc52882ef07021c146838d1512f1188e1198a51142a293c68588ba84331a347d482188467105450d89cb04b60b9c505823302fe1a3432c85f30966291451a8d7c8467282c3118097142a28bc4ad850f082a286c4e580f51cb6096c1738a351afa08cc52281c709860cb416186690cda17bc31283cb028e1b8420e8cd8946b28bc17e895a8c47282c517895b082a286c4e580f505ce28d425c84bb0396240c0a686230d020e14196904d148928d620a8a1b13961bde07a825b05ce1bda517ca0b142a272c69288ba8d7329441c083790d71285650a822a945714042e54a15882229444f18a15149e1044528840f1436161c50584ff1cfa1c146838a2b05a627ca515cd1b12f338844bc4a158822294450a87f513e528561688a150aca0b3c4c34a15920613642088a51141613fc2078a1b140b161c78949e385ea272a4bcc90305be261a35cc5cf0d7217324a6c2e71c9d23ce74683128d7315944c38563147a136467e890287031ae44e5422b8456278c8478381146a08ac4f1894d146e42643828d07057e0af40e5825911e60b7c4bc494d870228d47968a2b129a28545178d0111e608dc11589e3039a1b5c3358d6b140934061c082dd146928ae1c08a351a4e15346804a2785fa36ba50ac3811e4a28d2502c2151409) (ReplayFast.packedGroup 6 0x6f4695898305060cbc09a8f6715ce2b045668af503c609bc1a0862e865f027c11e810d02b6000c31483410c1a0cba141c23d15de00ec1d6809f00a62b9455f8a2f05050d6e0688536865f08f404f8af5157a2b8c09a869e8507085c04f823d021a2bbc01d83ad00a6056a10bc0d1013e02ec05c8ad4837300ec7c5833914f106ce7c58a8081a3130483383731f1608f4577803b06ba13048338373042e034404f80390672039c0d98a55150229e453783451cb206bc0d18a771a9629ca0d9c23d15de00ec1ae84c120ce0dcc10b81b9013e02b40d98f570c0a183c75e8aa083673b8c5358a6514b20d1432981a30366297a11ecaef00760eb454841f58682367a0dfc3451b3d06e6577803b075a027c833877c830310ec2208ac703ea2ae208bcabb050611ba06acd3f1305023683e8aee80e70d4c578403b80e6027c0aa80730a9e0edc04f803b005602cc09b8b030226340479e8a7f15ce00f40468b0706a216840d78db4811b027c03981370a9e2bbc06a835b076e340453f80751e7a2b9c05982171ec21b4456b8acd1ae22b0410581e5047a023201dc03b14d901ce2a78aef01aa0d6c1db803b013e045c0398f6103720604534841d07d606fc6f08c4d19b106fe577835b013e29a420e8a5f0082085c530819f1526044c0de897f1b920d0c83e8a648303027c01d80d515de0d6c039821715263d8408b843b0aa610f42a7802b065e11f404f811315de10ec260843d0a9e0e6c2e98353130606fc42f889d1102229444f858d09f613542b184470d5e1ab423286e308c606041cec34300a106fe20e8b0883730e7c5284073822e035401d809f087a11040dc806701a203141ce819500e612220dcc09f022e044c57780d506b6153c1db803b0aa610f422081b9152606fc0ca8d3f033616f433a860108c23ac46958a891dc6340426444618a9e06fc21e8441032a01ac71583b6837f06e408b854f01aa0edc01d809f00e629842448097154501ce563809f00762a4c08b811315de03541ad854f076e00e421e802b01b23ac46958a89130617d4381860303c6022c7ab8073037e036c31f41bf8876110402c804502f229d20dcc117007610ec21e81b3037e011c025901f0e761ce4399846112420f0c24181b914c906fe0d981170a9e2bbc06a835b076e00ec04f80390aa61a240dc8675037e16f20dcc1b3013e045c0898aef01aa0d6c2a783b7007610f401580b301b23ac46958a89130617d4381860303c63d5c0dc8d0114e9180656c860115ad0e7621d843d01a20e7c1ce8ad915ae10743254689887611040cd8ab9208205ea33aca6b14d2180620e8a570736228a264c02b08763744381860503c607947ab866714e1122626484c5046a08b421d843d14d629a452a8a5f083a082c41b8839106a11fc1cd883a87d71e141cd8734822f153c1db809f022e29f409f83ea8387070c6d043eb81b22a6a06ad08f0077027c577854f06d200ec06a897c8077153c01d83b680a72bf409a8a8a80771ba45778369013e340477983db0096407c01d8a81124218043db403b80963bcc53d8e991a620fac388803b0cea1a241ca8afb15e22a641e183e6807700ec21d87150902122438980528e2b00ec21d843d0fce1c5424780528e2310ec21e848b090a1f9a1f5c04b1de629ec74c8d310e2219d434483eb15f629f4579837b071d1c46262804b009200ec7798a7b1d32130421e90670a6a2b1c02987110e2e1c545228aca84eb159c13a46e995de10f41a9809f0f722bbc1af8dcd06d21f345788aa50dd11f363dc8aef06be373404f83691a62053c2a98aa50dd23bcc1ed83dd15320f0c21987cc954b01641ed46e9887610f46f084ab0b3e144c37447b995de373404f83691a62053c1ed8afb008a012c53e8af306f610cc3dc4aa39a022952549c0b901662982544cf2d15e60d4457b4a7b8226041c54d4a7592fe3b8c5408a7d14fe29c452a8a6f14f20d44089841d035202cc52dc3c300a1291628c8a7506f62b4a4c1c04300822b224bfc02f005629724bec0bb12fd24865828a7b15ed19ce42e8d7b10dd033621e897d0ce63fbc2458982813f027c0668ab68da30a245474697948a2c2a33bc0c71eb119ce21e8f2f12f914c6764822a819b2bbc0668a85022f153c06acd01076d033606680cf0ced033626083731d562a1204fcaef022e027c06680d487d3133c36840cd95de13041f48e4f023e0dcc06381610d2e393c1d6843d06a610ec06686730aa610ec21e904b1c2103362608373098a03342984697887a0d4c1af86010d2e3d1452b46978aa637fa339c4a714ae180657f837b15ed10fe4218d7b10890fa62a7839120ee0eda1c8c42f1dd1035621e83530aa62ab41bd8aaf06b60da452d802b01563d5c302860f0d2e03541d68ab10686036454983dd07863e3c085889303360fa4244859f1bc22ad206ac54f15120edc75e80e71525027e08b8aef013e035483e8aac81ab2bbc21d843d01aa0d6c067907d0c020e6c1c88885110638447f78af681ab2bbc21e835308762bbc06a835f0072154c21e8731087e12b476e8e0915de0d7c21d843d09561cc42968da0887f025c26284c9038206dc5698ac9045a082c41840d5a0fa2bdc262843b098210f4442843f1105027e08b8aef01aa027c3398b008cef10c43004673819e10bc3004653820a194a300cd5502c1))) (q (ReplayFast.packedGroup 6 0x1d641c9c2d105be1ed216bc35b0d2e3e4c3d041e785a21ed20f2c35b05ae0794368878903ce05c424487ee85070bcc3d041e783ca0d6c36d874283cb113c16b869706b600d401982db03ce079458f82d3050605c41378393167a0bb41818b3e85071a5c28086530eed079e16b844f05b61a5c0e48033006e2cc40f382d305061c943bb89e305da0c1c635428385a60a0c34b85010db61cdc396868505da096415d87110ad215ec32646db806600dc5988035177e04e463846858d2e1cb4804873e889f1a5c16b81c90a260d6c36d84830dd2113c3f786850e061fea388c2591d511c0e1ad88090afa1e2428087a106720bcc12b8faa8dd30d6c24186db0f121a5c16b803702e2319418282f718d51b6e16d86d18d2e0b5c0e4869f8a020d6c16787a10db61ed216bc35b05ae1d642708de285bf15f434b835b1d52096416c878885af0b7416b84dd0d2e14043a582d30e9e0bb40e682590dae3aa4335857d0b0a35ac3ab8de50ea50b5e34b850105be0b5c3a781cd0db61d3234bc38106b6120c3b7467585da1b421adc05d00c60d6c28985291bee15b41ad832f0d3e1bcc33a84a90d2d1a7e2ad8d848d2f1f4431e87c28ceb1bcc254901106b71a241ad8035006e00e43c08cfb0fd2135434b86750afa161c1198e150f9d1a5e1c0876b05e61e6233ac56507023fcc3b5435b8d2e00dc01c869f09be3b6c1c082cf05b219d41ad87491bf21b460e68a2a8d3f1a5c16c87548d2f0e0401b86970d3e1dac67d87e90ac637cc16787b08d3f078c01c8a1a8d2f13641c086970b121a243b5878105e614042b2879c8d2f1e64344c4df1bc51a1626d80370072415233ac2d9059e1d3a329d0210ee9192e68f84a905de3a7a31fc579134918c601b803909ca1172317c4f30a390fb601b803907d9113e01c87ef089e2012315c03f0ca50e066f883808c1f13cc2688f128c0b1fbc24588048c0315d46fb4381870200d40198039076a174e215837084e70a8412b82728a6b05c47d24381870211f429a85a589be375a2b8c4850fc914de02e80330072018c6ee83708703018403185350a120e046f08b0a8a6b018c02e8529806600e41d2837089c7157413785a48993017c02e803700720184031847d09163e443f94489806e00e42ba84db08b90e061c08f7c890700d401c8573077511be23e8f9088cb00d401c84618af20eea221c54d07750fb62b58e3287d713b410143938f560a0c3da435b89aa13643a843398f421e241508808865f00d401c83ed07690a0e2b884e2847b030c7fd421780ce01ac75a8d3283731bd473b819083670ebc2ac40d190da034443e856d10f2240c2ba85730e0a21cc43d80eb9b2e37ba068c0eb10ee0344438856d10f2156c2ba857310e621ec26a848b0366415c43641b38da61a6c6b18173882a21ba075c579108a15346ed89ef10b20b8c417841510da21bc07580f50b1e027412b82a10532196c312814c81a3034408bc41110f9034606880eb8ada21e2068c57510e615cc43d84d510da13fc770407b80f6027c21780d081ab005c07840d180f602a47ac809f0a9e01ec001831b1dd20ee204fc00306360236260836e80f7001c55b407380060c6c029c4c106e900ee001831b0a9e0eca003c0b3015a001c5338f8b14a9001e003803b00f625f201dc0ad1f162a12003c0b915bd000e577809f01a2000c5498369042d000e04f8aef00760eb4001877d047a0344039800700a606b40d781a9022e2b42039c09f000613041b981b9027e00ec19c80e7152d001e04f8aef00760eb4001877d000e08f4086802d008617d41a2805380a618143078ebd01ce2a82029c09f15de00ec1d6823d09820dcc536877d01a210ec2208f570a52078c0d987df184d000e5848aef06d2000c04f841f1601001e577823d013e183400180071d7a014c1b48ef31532107c54e40538076039c52c4003813e08f4086802d01a22bbc01d83ad00060da4549877d00a6023403986290c56001c530863114c901ce04f8aef00760eb400183690efa0344549823d021a056a029c09f15de00ec1d6800306d21df40688a93047a043402980731e8e027c577803b075a1df40688a93047a0434306800701d6298c135826f151e2972039c09f15de00ec1d6800306d21df40688a93047a043453580071e8d014e01d800302e62c2a003c6030c1a001c045400381a213041b98217050603540018aff15b20e4c0d58ae8800703540688053000606bc0d68ad080a72bbc21e834f068a01ca001c053042e08f4001809e80a70a0c10b84c115de00ec1d68373013e08f4086802d01a2014c09a8ef3069e2b5c6148a9d035a0e5401f868481ab131426080d1050614d410b8aef00760dcc04f823d021a00b421e832f06b611841c9834f0a620fac1f681351a5630a406a8db2872708f404f8b07072604d4021834108851186068843d0882066c0ca8ac6888708f43298ef3153d0fae19784c509820344141853514ad0e4e01d833915ed0d6e197803b098a130406882830a6a2bbc1d6809f00a6295c57f432f960210f4577803b07e234ac26083fd098a034414185350d2e284c51487dd1142027c11e810d005a03445778039026a110c56b8af5035a0cb41c9428380762bbc14185b51acd0a0e10b84c115de00ec1b9809f047a0434016835d087610f41ad84a714a212ac1f88a3d0336) (q (ReplayFast.packedGroup 6 0x29c0808b6c8eb3236c473825b039a142c2cb847b02fe1d5e46d82f1082a23b44778503013a08622e7cdd911ed0bfe21382ff0b9d1d56205881e8ea73ddc67f475188fe06ea3a7c2a10b06169a3a6c191036a06dc2dc474b8b22376c6be8a370b711d2682283b68e8713e4279895683a707440e9473f805602d46cf47378aaa181c6c085a917e11cb62c984950ad616e2392c2371f851c5e608841d181d1c5617d8dea8e271344747906e8e0716442dd46f1964e2d241e18b428db701f409846418dc6190431e468985e61a221cbc2b505661b6c1cb8432801b00344c34455801a115229dc00d0a750cce0068332872f00341cb42cd801a0b32377c00d1b6d1ba60068f7e8dcb0034790449f801a127a36dc00d12cd1b6600686f08da300346e746cf801a1bba35ac00d1b5900a6006802880e3003403846b38216296a344c1830d111a7e83d82f305da266a34bd03f00051a2625986411cf91a160cb8e43036e16fa341c4b7097241fc2e8467fa0fe3612329c50f0a16064a326cdab028a050c5f4445b81b6116a0fac04303e919161788e6e830b049c0c246318abe1b92303c57520c509d626b827483bf02140ef46058aca31ba300c11902c117661728ea68437157c10d423d843e08f22cec2fd0fc1119617e84648ae3048409185be8ad3137c78645378b2e1912294cf811a8d138e287859c8993158435a4499877a3b1a241c55f1df5086e2be821a864b00c4192446583a233ba22dc11f1d8617e222cc5791e7507d605d81f48587365c68382591dde12dc16143ed88161cea1c0cc1f174a04fc62e437fa02237ec756435b87e2017219cc143028a2f82197c04b008e0fc416fc59507b90b5e08981110b4d0aee163813083bf00340ef8db8851715e414542838d061b620f3c4990bb107960068d2283af029405183a5010627c20e0c00d1e9d023e0598137011d06166c68408801701040058184831716845a440a1899e13444e1409b805602ac2f4409186d20ed2031c0df0d65018612f8ef080bf118c33f837e80bb15b41db4039899e16041f08d50806f16542b689ca806b095c15082ba806713b40eb80910405004600680711b6207042dc400f98722dc41bd8c36801b11940f2835b09060e0401a8037001e017c6be806300220174006876f0ece1344019876d0afe2f642718c72802300dc01c845b1f361162006c063002201841c081e500be35f40c9809b0019018e0f2805f1afa1a24008803900c2018c25584af065e3e8c25f8d168137331c1078c8c80bb079402f8d7d001e1a2416b80330ff211fc3f5403380be00cc0f2400d80be003402e838101422e5c00880610702079402f8d7d0326003402e80a106b600d401b8b8316fa2d64104826f17160c2c5c74099813a0bac5cb405f801a01741c080a10d12120c02f803700c2018c6f882b7013602643e388090672027467d860509622e3a04cc09b00c2017c0f28df1056e026417d800d00ba0e04050835b03161e9c71c87b28317003c268809b0132113c1ad409b83ca37c41ad809904ae0bec171800f0702120c3b78efd0ec2134471d409983ca0bec007835b09060e043d0875f09121e3a007c6890132003c3cc40998d12026430087e903ca11f416f8283046600ce01980391f46004e25f8374801f0e04344876b03ca026423e82df0fee060c2c68483100a18043f484d50b860044006800f00261efc1ad82e305f61ec40e6818b0dad02663448483100a18043f484d50022003400780130f7e0e043b581e500c2018c29b841903ce0cdc25587f70132103c3e7409986b61594006805d0702028401a80330dc60cb435d8b41179a2e746cb809b0132181c2e8432f806e00e4030806307da139c257845883cb1a2402e80630a520794344880706b615a437c869b09060794406856503ca00d401c8de9065e0ed440587d707be13242c085a28ad307943448807090620347b1835a8acf1594813448989a23ffa237c4d1089f0b947cb4393828605145ed435b86b600341c0805d01421dec34487810eba018c1d28f650ef10d6e1c0875d03ca1e3402e800d00220184050877903ce064c3bf809d0eea060c5c241719e0e05c468f864c85bf0e04008806103223f2a16bc2830ae10aee2b38e748507122c24087f683cf0e04008801300c6142c2cb8413066a3caa0f2c4830d2e0d6c0f282cf0f6a073424441e586b61e241ad805d03ca0e04030828304a61a5c3d085890e22079a141c2bb050600dc63242bb86b607944028697006a00e411b875905a20aec3da428386b607944028697006a00e414182370eb20b4416c87b50f120aee16f87111012161c70a87d285071a5c280835b05061e2416787a11ebe1ed2141c35b0d2e0e4c3ac8283039a079a141c35b03ca201414183930eb20fb43f784cf006a00e415d82d70d9e18bc2228bcb04de0c2c65542bb86b60794402828307261d641f687ef099e1a5c2808037007238a4168851d0f6a1b3c17682ba87270a0c1ad81710fde15ac318428386b6079440286970a0200d401b8039101215f41418bc5089e0e4c3ac81c909121e242b0826f02e235dc23787ee89131a7c34b439386b60e4c404428386b60794402869709121fbc1418ef4891301740f2838100c2094c1ad88050d2e00dc01c84e70f2e117422c87890ab611f47cc87a0889f0d6c0f2880509a6) (ReplayFast.packedGroup 6 0x3b324cdcbd90a322f4a4c3c13f1749030e6718ca10a3233b2008c0c30021260e40a8df5102125fe69d8c34921b236c486497d97ca05145bb496788fe2082442c4f109ea221247dc7d1081623b21b6c8fb06da04dc09a8b1a856f01bc15b4909858e0b8247ec47b1f1205ac69c469791fa2d5a1b6cb3902662f0a18cc69707760db47e8417382e60c623d8c697121915fe2c085830afe26a2329c03f0f6105960b28652903f207c62842b782520ada037c06f1db106ce0d9827f1211255e5928133175d248658e813717a123ee61988fb17691fce0888d5e8f1b1e3479f47e18aea10ec1d6845d0246355c75c81b286af144c1ab46718fc21fca1abcf330ce107fe1ab833a83df07bc0ff490d9d820dc2484c1230cc923fe276837291fb04cc09a8b1491f704e459444918a1e08b2041c01f0106124247cc90b0712243218cc319005123de2688f191ec523b64eb8a4b14711d9e0da87668fd71fac47648f1828204fc5c947b180861ec23f9c7f3175204245db45df86ca12c47c2806b0bbd23be0cd8197033d1fae05c87ea91db1fac05e80b5165523ae016802f00562c62473cb7911ce2f9a2efc3570bbd239e0a28c4491b7153c34b48cb9196329460282931901232e4658bfb051a2fba465c28f052a31ea451c5510775207e619851918b5201e01f880686732d9c19c8c048fa702e43e9480d8a1e0762304c609177102be05787d28fc304343f0480b834a06ac61240af817a02ba404c1a7035e318a304cbb50a322eea18fc02f088a0d2c18f409b8136182474e4807808200f45af47f9807e1fe2402cc35171a04fc5fb47fb8c9a2e64623813f18191fe601e8b5c8fef02dc0558ba08fcb1f9462a47d18fa208aa3eec0bb0fb91fce087810d020a2f723f7c2e7124d0a9e14982a6868b1fbc672834519a51fbe1a7834119b51fae3f580b301762cda3f5cb29016e30c23f4cb75067230fa3f2cba1027e305a3f0c111020e2eaa3eec0ad17411f5e662841f19791f4e74d8e7317111f462428a228f430c8c03847998f421e645a747cf86ca10223e6c41f19391f1e268855d1fb10dde3af83768f8737bc2b18ea08f7f0a4c79c4075978e2ffc59e80751721184e0848bb08557043c30982aa815f02bc5ba47b9868233523dacc1d0282330a3d9c7b3083e108467347b399c2107466e47b1807a2d923d5c0af016a2c3a06bc0d701ed1e9e56183ba8d6700fc3594089984204fc5d3407580ea02223d0c13f02862eb23cec14116d5155e09f81431815130622084c10aae39ac14541bf808606fa112c2251d6d1e660a08b548f2f08241068b528f1f0474204478d84fe06ca0cfc78d0f1e06b40cf8c7c8f1f1e3463a81a319211e360d081af035631da331cc7f033e324a151c66305451e262cd83dc8f0b28044ea893b0bb22682044ce8701111e065ad837b179d1dfe0d381ab18c91b3e6bd88be84bf22146fa883081d7097c07583159a3a21ea13ec2ad132d03ae12f80eb10e609f467d4173864200a2075c25f10b205cc43e8e7b01d61c120b9c25f02e6097c43683bd0d9e21642e582610aaa09542f28d27105e08643548f8906520c5210cc183065a08623bec0f517d91b3e367882f04be21642e582610efa142c35481991c991df62aa85e68ef31b4c82745cb8b961de4177877b85ce21aa3bcc5cb0cce0b8c367c55513d1199e17582e71059172e12f855510b20bc417a882f1a4e21f2259c4b307420e8c36781e5049e0c4a229c1cb0b950d662bc8ff6862b027407a821902fe3f2c1ac847a84330274281868d0432196425d906884430c5418e41ed82ca088422981ed0ccd1dde06d811f0bf20b3c36d45fd8b8617f23bac0dd054208ca3b7c06b20451db6459882110723a04442401d804600740f0416d836e05b23b5ce211a121ada29fc5871a3509a600f826888d711ac29f476782d606523b0c2e510d516b62fd85ad076d1d7e2c485850b0e26a229fc53f11d51d7606080c3062509a600e82688eb3342483a4757809206dc038417184b205c23aac1cb20550bce179882e8dcb0bbc37247178b2612aa372c9bb05ce279a370c2f505ee242229fc8c905e6234a235c46b0a7d1b0e018802f00562cba360c6c113ce26ec17289508d831b0449682f313251b0617682e91235173e17582f7133d169649c82f5122d0a5e2c4829684eb11f413a453f91ca0b94466446b85da0ba4463414788d6051c16288e68a7715945214147828e23fc6bd88da88d7236c29d88e704b6051c47f858908d514ee29f853b11e114fe16988fd0eaa236c0a388ff05ea331229dc14711fe236c17a840f11de03d435e8c0c880b057c0ae853f001a1014218853a8a7f057c0ae86e5001a0e8479344b387460e840f285bf0a5e0c4a235c14711fe403c4764147828e16642598d271195051e25988cb11de104447888ed028e23e427a85a511f60f84693859711ee0cb471884850a7e11aa2d2c4b31a5a232a0a3c4b31196173c47788db01ea23b420888f10b1e117c19685a508fa1b8c36084df0c4a1a441e583df07c223ec35e86e10e2e37ac17181468b4b12cc2d288ca89671d5c25988f68b1b3a3460644b391b6060c2c684fd082a23bc47680f509660cb436486c30a9219743224757840a236c6be82fb11ce073412d8759082a1d5c47688ef02fe027407a8fcb06b30d6419a8021004a))))) (q (q (q (ReplayFast.packedGroup 6 0x292e26884d3104d2916034905e9447395c06e45cf85ea03721f7c2f10b9d091e1f782469417288c505841b083a30fa25ec07900ee12f23d9c7b318a6316c20d8c568fdf1fbc2d24a4382122f8a517c2f110d528ae0ed82f91ed9182e26c860a9447282c65c841f1881285617782f5133926864d0887a941732fc65d8421188527ee6de82f7126d27e64aa891d1af624ba4ebc9d714150ac62b683b2855f0ac41574071873e0e6403849e39982107462349df81b6401a4ebc9df18b2106c62a49d18ac63c4a4dac9631b8627ea367c8770d9e219234bc69716ed268674b88c492ff166c845495f946627846bd89b48f3b217c6bd887087df0bbc1f747978f2e2f041058b548f1b19dc83c41d7818a075a3aec509203105063ae8141027e2e523aecc0902862da23a6cb6d04162fca33bc36506c214e2315cd751ef118562058e24855f0abc038460b89aa051a28bc01f20350fbe17b893282e3135c0b843d39baa112a123c9f705d6257a008c0450021088e1118d48800f001c182830b07a61d7467b8d49048e0fba1e9c007060a0c3c1e987fa87df0fbc1f98f4086b33444104820d1709055e1ac8f42814f05ac3a640218042029a03ac1a9035e067c6ac8c60800f01d4001831b07e2001c33b8052800f000c2898adf156e17c40d680070a62055c19283cf15f114565a3813917a501d61e8851500ea0d941f885131daa0aec03e879d1d8215d425880671eb9145603a836507e2144c1e883cf036613ac25884a700ce06dc812847a84f70b3c2fc407580ea19dc1e9807507de09ec2898ed486d70364129407587a6145403a85d307a206ca03ac36b060e0c3428a8f59018202a44e583bd07a20f3c0d98345133618ac75e860b0c2a035c3d88239035601d228ac36b07e619221b5c36b134a1fac1e783d1018625fc09b83451396041c0d9899b1cb23af4306862902b6107c67281ad0f990dae1f8851307a20f3c3c681b31a3a094c1c08d81011220143fd851511f60b146948e370a2e0dac41e4987998a307c0a28ba48f3304d43cc467f89e619fa3e1c4d50f851c962698724820b041477242bb81c60aea06bc10501ad20260d588088363047c6df416583620592108c4f7042114de28185368d73074435c45458b3633d227dc2ef0a89017e27d805e812b069c04a4983858a0c4a4b3cc2b17e604fc5c24393970e0e4c5b0814116dd0af617782bc91cf0bdc17785a48fa71f4c65e479d8ab23afc15d475991ce155c3ce42bd8eb20af24b0c41f182d255e81b8f66924313a426545178a2e122c4588ee1115d207e40b8d7b1029202e06783a48f63325c5fb828f19251e360628a348edb2c8409c8ba88d3f2c3c09c8b508c13154c4f78d328bbf2cec09c8bc48ba7030c4cd8139134913ae2ba8eec86db202c61181a718590b9634f836d13f20b944e8436d8d3e25821b5c8791a32230a155c1fd1a6e019c0bc407f86d601fc699413386da0aac28c84eb124204cc09a8b4489d70db41558519103e182409c8b2a898b259c0a34401898a275a13dceab04f50d764bf899b026a030a12fc4eb1ae5094e50a8fe8811b097c42d40138a26004c09180db04a603c41d6808d08220eb403e82311fca3d72046c59107fa100476a808d107e1b6a129c01304a60eb42e987aa84a7004c1d6859100a6048c3c6401384a63aac00943198bc21562009c41104a6144c00983611da9004e00988db0462094c1ae85e30bca28bc7b384ed06de0eac18c435d8026039c4f1835d13421fea129c41104a6004c1188e1684a71044009851304a638f42ef40898112317a129c01304621db40738513146a23fc2898231146a01bc3fd825304f51e0609b80c28edb10b40c244c58efe32ca1b3cbf70282325a155ca1519d9004e208801284f725fc04488050a321f92009c51305560d8476a801282cf02b40598b1680270aac1b085910a2615b40b383671afa179c1d28013064e293a0b3c56d055616441b385910ada16e41568d1d02ce179c26289090ab1059e15583610a26059c13d85b50ada16443b683678bca0bec46d83bb06ce3f423b6d0770625059e2b682ab06c2164428985b90606179c25f84c7098a15641dd827b04060c9c0b342ab8b22288c2d788db1d7e0aac3b68e0305961b6a3b6c4031b7e16d451c444d85b2387a155ca230b5e16d41b2847d0b22167c073851314560b8c2f2844d1a5a347448688ff04aa0dcc3d38e191b26133424d84ab0336242413587b101d60af43358d6b0be61a843b689830fca30f439282ab0f0220c23d8ca1518ba261c4ab444d945617942018a230b5e164428988db1d7e1ec41b88d2d0f4e126c22640b7816e02f40588b10889b0584294844d149d28ae2c88a2a947b09940144a39a0ce0c4a511c5910ada16e415683bb11b63b0475f8a2305f6387a511ca231a5a039c51bce190ff508661788218945f119c7b342bb80fa0aea515cecf0bcd288e2c8856d061a16e2406cd7d101927be27681f10995043e082810f17fd1eae7f283ad06e102e605c87aa93c73f1422185e691f723ec1ab49d79966328c6728cdb19a2308408480bd0649272e6108bf70a32305a3e9c519198d02be3e980ae83a7074c75b82029353033c0638ece875f0a541498ca8851b30345f9828d17fd094e17e825283670ebc0d949a596762d3428c8b469337266c5e249a1885a) (q (ReplayFast.packedGroup 6 0x6e408581151016026c28a8203069a08ac2d08417076e0ef42ba83e7096205f434c807519461cfc5a6409b822a01345eb8b4b19422e94671802d0fee06ac106834d1b3e026c55d869907122b241f341b99b1a419483b8ecd07a224320cfc1431b1a4194007819f1e3616642a68ecd076d067e0a1830f0b923634832800f058e067c282841703723b441da83b706a615d41ee84ad0dde14e20dcd0771aa615d43c6419f97ea003a0ccc6f102722f3c1e18bb08287003c162825301d217ec1898e1b0ff504ae189852713ad04960928213028605143b68140824b1a5c548869e803f32141d78c0c801f003c00f9073061e0c1407487fa82072e5c2ab8c44803f007c187800e803f003c00f80939a3a0b8200fc1f904a5003e007801f024a024a066c31b00060fcc1184093803e1b6c06f800f1d56018e18187fa803f003c186800f0bf6094a007c01f082a3dac0078d8d066a3dcc7468ecd20ca172428b8307101a35f40cc8063101612bc04980c700fa3da436d8dbf03fa18240f182dd0206178406680c31336298447d8ca306b20cdc47c8ce4819b067c32980dd119604ac3d880bd047e090401687968127363476680931b1a202c47f4063860e36347668ed11bb5003e28b801f00c6003c563807d0626179417e80cd05c207847c68920819b07f406689ee801f06e427481b905c2078c3f580630a2e3dac00f84150626179417e85e30d7a38641298f290bf2036c01d89d700da040c803844d03de0cd427383b10d86194c7c48f8511de0d440e98aa50f0a090400787811349074e0e9877512ed074e3e884008373018c53185f904a5018e28b801f0a0e0c4c17e81b905c2018c56388db13dd06e626e82dd1f1a29b2031c01f0626141c17084e104a63ca406d803b0a51007e03181d31ed2031c7ac8601003e36342e4830705ba3aac40585171b2612c40dc8fb5130e089c3e986e5081627ec4da4337958232ca113ca2312be297c66041d383a623fc27482e08407106c28a41d3803e018c0e2cd8d1015042e6748b4902722f5200fc0630216007c36d80e3018e3d647b48d8d0b92181c04881691f59042e0858f2505c105a629c85050959042e031801f021613846c685c91f5a079c29c850504063bfc25684510775042e0319077019e36342e486ef1ed6007c20b8ddd0636042c28283370f5d042e16e83070b920e1c36c8fa11d1613840a7900714ca038c23e81690c0e042c2ef81d282170d644fc87c30b99024e6b782e080c7007c129801f0a66018c76a83610121018e2998313003e018c36d80170576105c46d87a102160b844f781fd1b26024c180850d044e0712299c3131d561ee47dc83010a123e8429990388f73290c26e87b89487290c17040f987b203e2521c4e10f73402c18047a18ae62ae46b740939f8a024c3d043f387a23b02095c34f069a1ee2085c3f3025500ce0858a5b148630ea00fcf290bf2036c5f88d1d00d604c4170801f02f600ca564c3bd082d2b1e06d86da944b001c00947699a9e0cda304c6090bcd04960638124847f1da411f4445888a289255ecabd19bd082e1058b728c27043c3094ac184de31ca14ac29518fd2afe6588bc702722cf2066c5f115d6033255ec51919d5071625381c48227013c0894a97826a307a172c359192e31e41078b8c83cf130c6ef41d385ca325a0b4c4e102d2074c0f3819882d305a47f0446d88da36ba18fc1a9063d2a4609b813516191a8e59a8137185d17365488962884f312c6b48da885cb1b0421386a30b9a0b94254855d152d173635286a31b2e12a42e68a979b762a5c4da8d4d126d2aee106823e8227074408982029573236c6a946bf805a00bc5d943518d7e0d4466e834b19951afe1a68ab8822739dc35f82288217044c0854ab9868e0d3c667435186920d446664ab1869a01423bcc47d0dc6261225acd91096a1de2557c3e11c6110d62b68434955b38f44c04aa985da18ac6b04aa183fe2a82476c47d11d91d3e2b0874e95232a4449b4aa787be16f2552cb33185a04dc6474aa3858a084a392c4850e4927262c5858f13912a866c5833c91db36044764a9d8a1a08ba54dcf2904a525e623e897894d729ac6624a99967e331409c8bc891db23b47e34a979b7a26d2549c55d0b45046e08d8ee6952335ec492437992060de47444a8f8ad616da545c59304f90df6268837d0cea2a263828d9705011c968098fb70e492a167db851a9503360444e4a7f891606ea53ec0ad1ba1017e196805e94f705bc67d4a798a1209247a54a778ada16da53acdef1b0613640a34a73890a1f1a538c5630d6235e42234a6f865a32da2fec5650bf929b67c08ff494d7311c09a813717922cfc79e8a3894d314241228fac893f0c9c24f44a5894a3aea404c51919b51b2e02786ca80eb202403a8c67034a32423e9c7d3192d299e0d081ab18f102ae0b380ab16f52996125902880eb06b403a4a6380da01941d24a61887615d475f4a5f997a106c662435f86be1d5a52ec2491a9116ae2d885ab0ab1279e720802892fb1c1c34d87091baa411a0a0c14112fa3f9a372c6e513ce0bd44c9410b8216297203fc0cb00fd297608a8bdc94b704440838bfc94b335ec4164a5785ea0bbc42c4a558af20eda517c667145d294678f87fa89d313a41b94a2f905e0bdc5174a4f8b0e162442e46cd8d9a22f2511c5cf1445) (ReplayFast.packedGroup 6 0x20cc07a882f0cce15b4005883902c616442c7882f04b61c0c2db8831053e11f414c89690dc5058e0b18d07106620b4417800b107203d42c783df002620ec2838831065a0f2c728868f102217cc4db8a6482c720cc416800b107203d42c7868b02c60f7c78883ca82c720b407a882f04b6163c333865505320a7c06ac56d0e05002e419856d0b2220b407a858f105e096c2e383c90a160fdc06a847b0652002c36e868b0799002e1e4882f105a199c419850b0b1e03d421b88370ada03547df8de71076004c267816b08fa117c12d871d074e0ea40058299053e1c0a005c6590caa37546838449033a058c00581cf0bd905ae23e856d0b22253432c8dd5088e0c6c1dc819f0e050356285859101ea163c0bf894d0cb61a4469c816b01aa06442368329036a2a9c1e544378a1620b441786231f823c240bf829c87ef20b407a858f105e10dc2a3883707ee3f04194817f079a3fe44a6443b882210c64178a5910810d661ac8c968303060444d85811185106e2c98fd2822b04547de44078e0e39ea116c55d0e3d079e0f3822c880311f454943f387e621043b0887c87e707bc42c82ed10590fbe1f787ee87db1a1472643e78b063a0a02fc58b00bd09de13b821c8007000c291412b800604aa1edc0031d89066600181988237000c08d43b1800619921d7c0030b550dbe00189f086c3000c80341b3800606ca0abc00302ad0d4e0018ee686a3000c7e841ed800607b21a2c00313d9075e00181d6866f000c6ca433580063e02199c0031a850c960018fec8633000c7be42f380063e8216ec00308cd0b56001883e8557000c79f42a780063afa14ac0030a4d0a360018e7e81c3000c070428580063baa123c0031d8109060018e02847f000c29442278006132a10ec0030ab108361788e4c840713cc27c8a4683df0ba417941dd8afa162443341d380ca028a0e2c4fb0a7a15043f6409b8a92026a0dcc6bd0ff506c612b8218833f000c09089c70b55065632184a083273524001821c831f0b3c52b418b8baa239a0c0c57d210105e60018e7082871dec43e411989e613fc443410b8a022aa207cc4050965035624d8fda8157021c05540538212014a04fc5871391026e2c586c880f70d0c359407389b2114a029c1a1054d00ee177876a800700ec04f80d500e6000c18d843b087a110407c810b00b20124025809b00a62acc7808ab50fb61f9c555817905ba0fb43fe4053821601cc21d843d00a601ec39c874109021cea03dc07301f2013a029c10b008e01ec039809b00960124001831b153e2bdc083805303020c92085c0030636014c1ed88da81f3027c215803a81ab10c4067905311b5020e02b80d480e701cc04188db1e523d4c16a8ac68107154c2a785bb1b9a0ab42fd407f81be1b6a027c08301f206c40278083001e03e4144807f087610f4253800306360b641878ac5184e051a07cc04f087610f403f84a70106003c2e4800306360b6418684c08137016c02c8de08107013c03f8ab70be20554298407f809e003c16c80030636286a027c07f1ee6020c20a800f00fe020c2bc80f900fe1724007830701060c3c167809b0452013c08585170329042e11485790b362a740c781dd0f1215641318332809f01fc187800f060e020c2e4809b0452013c16785791aa6098413186f5200d026e03f809b001e0c1c041830f059e042c08c8193036209fc144811f0c92062c2e48d8d130e089c77884af0fa61b04235841b13e5046604d800f00fe0c1c04182cf1eb2001c1e881b3018e091c54c40f9823203e204dc07f0136050c0c981b11fb9064e52a800e8287003c2bc80cf20a60eda04dc07f0a5a3d62041c07f061e0c1c20b8d7d013617247458ffd0a1e020a05bc04f0eb9026e03f8417060e0c3c2e4880d030a36346be830d001e0b3c16d85791d1a145c0c9814304fe0e4406d80b709be12bc4c3818b0136102c20d88ed19c9026e0c5822b1c260d6404d894301ea0a320c5cc1b1746051466041439c160eda095c5250a5502fe146828f052901fe05f800f059e41cc13f85790ab201fc2f180d90c9a29aa044c0d90ff501fe0078579017e09fc167855901b22b1c839828505b601fc20b8e6d07a202241b989d709ca129c0a14089958e3b2c1c083b319e6050c20588ed011101fe20b800f059e15e405f827f0ab20f4406d828500fe062c182812b0dca29aa0c5c3130602142426f8528828708ac2038c3d0702022409b818a817f050c129810b017e003c16785790db6037c75f85e30ff5050e007814304ee003c2bc84170ab2354c768414384a6003c167807d0a2e0aec1458607055503363518c9480ff003c1678143158e042c0a18d69098e130c03f800f0af20aec1b780cd076d066626384c313bd050e00782cf098e130c7c0813101b6094a085c2d9001d02de18c900680eb299c331400f801e01d405b82d11ed1030e5d8813f16b502de03a800f016e0b444ab8a38816f0b14007409b924624641f0891a80eb01d404d906511b5026e343803a80eb050c7b9819f02860c3418785c91b1a419400782c505a201d46be8f75095e026c0e280c3076a0d4c20a83b71d1a15d4477865302fa23ac55f8345021614541018613033202dc02840c3818608cc55f810b0b4233b204dcd8d082a3b3203ac19f02860c3418785c91b1a419400782c5058e0b4454c8abf009a))) (q (ReplayFast.packedGroup 6 0x12c0248019042211dc0ec897f08fa1fc43ea86b70e1237540dd82cf0f1508463d1875b0ee21ff474987c8840f005c00a813083ff012c024804703eb2fcc64383c31915079e1df83c083b3012c024849308ed07563b887fd03061e8a0dfc0450002012c0239071182906a665e837b196d068e12a8050831314240f34177808a012c6e98001008e1f9409f837b1829059e025804908fa120423b87bc82b70bbc6a2414f829e34743a2414f8e62053c0b382f9033a01140ad4167829e0b8c0b3874702ee1cf4279872f00e61c6c6c7870505860b64394414f82ce1d1c02b80550312053c0b0840f0e663dc43954189808a011c3fd4177802e005402281310e620d140ad819c82cf059c39e87c10e76015c02a8049008a011c3958177033a060c0c482e305f6068c0b0896683471cbc3e0873b082606d439941898f821cec0b3873d0e5605dc0ce81831bd63dec20887330e82015c024805b0e6a10241f08c8a82ef141c3e0804500b2092417e81d882cf059c3a087c10e7613c4024804502ee1c8417e8229046a29ca0bbc1670e821f0439d848500b2144c02d84af00921cac0c18c8c82cf144c3e0873b00aa012402d81670e6a34b4395819d03061cc41d283891911059e0b3872f07ea164402b805500b2016c696856f0e5606742378a8c82cf1cc42c88045032a056e04e800082af038c51e81308273165c47e410d8af21ba410e410781d60a32082ca8508c503de205819c81af141c18c40b3a0ca0172056c1ff1da616da055c0ab131a06246b940ab815a1044056840f12e602ac4b7898f05de02b44ba8e7d0e1235ac2f980b303ee0e6c48981cd042a08d481785390a0a1de2059c98f015625bc17780b3131e25cc11989751cfa1c242f989851f2a2ab2059c98f12e613fc055896f05de01cc468823312ea161c826837c815b003c42940ab90a6003c208898f040e1bcc20782d3131a38f46f7898081532a6c21940a38cd61c2474f408f8fd223c419c4079835606bc28e407783160fba031c2f510bd014e1f8801280a317ac6c1400988aa38f2000c00900022e440238062801300041868b90800301440008b5b008e2db402980490526035c0848b8503420a8a000c07900a601240238293170a06845b6810900962e7c0268077011e186433c80f7000200242fb831d0eee2e6c5bd83690fb9023e0288049008e0a4c5c281a116da042479b407980a201240238293170a06845b6804b173e013458b802b00ee01e44ed80b501070c3c021407980560144024804705262e140d08b6d021201340558f3880ef0cfc1a18b9b075a2e8a028c01900b209ac0288b7f02ee07f402c826b003201445bf817700a601240238293170a06845b6810900962e7c0268b17005601dc5ad80d70c2e07cc02180b50e7e06fc19f8ba704f22e6a028c26b00a1014e02b801700a609ac34a8057077a01e40238b6d00962e7c1e18ba308563f3c2cf804905261e4c1c3870f00a609ac1e283c702120a7c00c805915062a1c026826f04e209b45bf86df08d205dc353872d03e607f421487950086059c19582a880f301e43088053008e2db402a801501062d6c1378ebd16fe34dc58b81391749020e029807784d6020a029c04716da012c5cf83c317460ef40248293170a0684084805700b60134387807717420d0403c86610c22014c2cf8409085a04145bd8b5b0fba0eb42fa8633042101e60258b9f17420d04024804705261c3c5b683c317462e140d08109009a07d46cf8b7b085a1e4c1c5879080ef01240238b6d00962e7c1e18ba3077a2e1402b842b1f9e167c029865f0c1a18cc0828b5b075a2e6c19f822080a3015c00b87188087010c61a80511ee62e32028c043186a35945fb8145060e325a021c14f008620140288eab167604dc6504051829e010c40280a917ee3e2c64e80510102028c01f8367020e2b8456e8ca10f9a3724056815b01662cec314862d0c0619f4047808b071e0e54269807900ee18d427a81d4816706a40d18c65044a31e2056c043029e3aac40240a980563aac59d4051869a0d041a38c9f193632641e78ac28087039c64f8043083a3282021c0e7193e1af41de83d7193603645e2802d015a0d0c021810701520142056c0b3015a117c59d40a98d7a0f6406f8e27192601d40d7877f1946116410e8da70596055a051c0a90145041e083810d17ee03645e2445f9d562e32108cb9b17420d1c11041c9839208dc108445389ee12145429012889b14bc219431186220e6c22685a908661016228840486b328bc1ac44519fbe031c00a80171a660b44098444d87fa0c442b689970893067c1db44418b220c146ed4311a06a0e6c1fe8310887b1f543b8880f0f921ff434487a2862316fc188843285272e141498b6c87ff165c23d43e781ea0f9a1fdc3ff07f61ad21fac3f5002510ee702835283d3136478e863b03d10efe1e283bf18350f0666b83c1182903860708100886f0bc43be4431802639721fbc59504390f262ae857d1fe10ee617783a98c960b0c37987051a190e9e2ca8240839f0bac17b887c836b07342c581830bb90676005843082d72fc43f084ea801710544178667105a10ec41a84a11066002c41e83e102d6004c722883b20b2178c41885171ed638f47a48837211618c441c416b887620d4419800b107a0f84416816381ea1af460d400b905a) (q (ReplayFast.packedGroup 6 0x21c41738211033a07340db888f0b1e03d40058073053908460d8887100c6229c0da8d2d1b96002a0dbc063082a229a0d8c2cf00c6229c78d8599111e165c44f885f109606dc0ce81b1110106de03188a710be1c54115884b0542095c1688f1b0b32223c07a81b5103a13642cb857b0a9a0bec0ed8a2b0492366419b8f8b02fe136c29c829b113a11f40db8ea314e21952031c063042221c4112884b04da3514440426d836a1c146cb8511048b0b4440e422584220b3c438421185721e720f4c2d91039075e167884a80e705fc0c18de7113d018627984f51421016e2bc826b0b3639b4030805b0b9601cc40f409b843203d4196809a836b3474452416f964e2c5c09f8b2c8017141c09c816f14ca08447d7800b0b0207a442f813901ea0b9c7b581d71f3e11940ce81cd036a0a7444f817f07fd07a62ae85810a0e299423e83e10b461b9c6838d971b0637bc25b85ed00122182005c13902de07a443386f31a3e1b14179800a82df05bc412886703d21bcc68f8e5083d337bc00488ac82df15740b7800914e905be3798d1f02de217c728881c82df1bf435586f31a3e1be434d855d0b02141c1f08d630b4e11f414f8225033a1b1440a905d08fa157411a830503d2376c6be816f0a9a218c7ad848110c108961248a2719f214e209cc86f0ce6226c68e88990272225442e8225112e15741228eaf1035091644b885d0a0e299423e82d910923e1c15086e71b2e193c6f7860514f62242112c673113604e444a85910a0e137c2b68350827304e444786730822226a09ccd1d11320894339889b0272002c43f850f112e15741998e3d1036224478e85430c8d04e609c887e844b347444c84d10ce6226c009886f044a067472e8849089e2172112cd2d113504e609c8d1d113104e64378503044a226c00984d1013a0bac208888f0712122442485791cba225c43781cd0a06081442e84531126142c29b813908fa0ca428d82830705089617580730912206c16c884884430bbc03942158baa106420b418b848a0744801416987360c440b4902e81c30384083ce4501b23b42082c2670439033e80682ef0c55015e2b68056815b0e242c28d3c80b7041c4224045833a03dc02282db126d011605680cf125a102c022805b084a24aa056c0cf125a102c022855d01ee016c49586a70d4a1a6c6cb8d631bda399c23e80ad125d03de067819d008a167c00740cf819e011420889391252240c3828d9700b6167c71e8def125d033e68e893680b7103c02d8937008a167c16d800f0339016e02d840f125902b60ba88c880b7016c20a893880b701142be855d015a1c1c382869b1b2e03cc02d40ad808a240c4944045926a02b44948d1d126e011449c83fd0602033c49989171512397a067c40501f210ca056c9351a3a24dc0228939015a24cc0678a8920e902b60568934819f01142d240ad808a24e40c580450602347449b8045127224b44948d450e0a365c20b859507e2383c2b7892f1bda278c832835a80b724bc07b8dec808b01144998929082a24ac2c8891701ea15b4120843b014e379c35480ad1e29011602d84150b22004c02283091261011620a8013082224b449585910ade245c07a81630ada090421d826917d201147c1841d0701016e208892d1252105402d8deb1266004c49581051afa282c354835514dd016e4948411125a37ac4998389082a004c08285910ada32f449885b714c6033c02d4105882a0b8c6f58933002624ac208892d0b2224a41c484f51afa179c35484bf065a162c6b9856d126e16dc268847d0209084653283631f5d081e70c8ba083ff027427e832d0dc60e0c1c2847d070e12ec729853883d3072c0f441f7858619520f2c6570c41077e205871283ab16540e4c157006d006e097801b0001067e2bc897c80af141c26f8ddb00ae0d4202cc0591b26298c0e041578ada381c0cf835a800300040ab410d80020432004c0010011070e00083fa8383000424f41bf8002279a0d4c001055d01c6000807082e700040b940f9800203e20bbc0010385059e0008396829f00040ef405b80020702006c00100190166000845480af0004166405580021ba2025c0011b41012600086d080530004014404780020792022cc1b17d2108460b401989a6072200bc7d7188d005620582fe8003015c02a800102c20052000c001002b005c00a8045008e34d43fd4001885e012c02280190822103c3ec87b71a3a1f5400081bf013a05143b281a91a0a0be43d44019877a10b400c804b0092005c00a804500b2016c2088d1d026233c40a78ed1076e01742ad84b103fe11e418382d1061e08a404f843d0f4a38fc3a18f12829f005c00a813100ae0b3c0784019829e114400b8015029e04c40fb801903aa0d14843831b02ee1f143b1855d0afa39e467887090f76375426a8167088d05de0a7839b02ed0756188814f83aa053c027832f082d07de0ea87cb029e00640fb87e30816005c00a8045026205541a28773013a2dda0fbc1d500ae01540258049002e0054022805900b6137c1cd87cb0262103c3ec8373068a396c3b982dd013a14143ff832d0f4a2e020ecc1f7210907560a78411009e37ac2c88017002a04c416582408033081c169820705a201141038a2b0ee2012402380190f823c6c17d81d50f46166421b87d48033203c022820714561dc417b85010eb6) (ReplayFast.packedGroup 6 0x144c2cf8e351f0a15fc44283570156224444188a907c23f32055c48307d20f841c4887e80f33e1c4354005800a21541698130800b211c0028079109204c41a2819d081e018c07c8857020e02ac48187051b2e1c1c34d87090d0235ac2ae857d0036181c0d4884d0292213c6f6841d08021512098c0f9087e215a083c5950ada0e9c1f881791c8209a400040ad9e0a38f203cc0f91592211c07c88570b0e0014391872708320c448438cf1035e02ac18d884d1206135438487070e0a1c2c6ea869b1b2e189422385d11086123c246840d05ea03d4487869d029a0b5c53e4005908e21440568107015603e442b840f109218f43828d970aba409c38486a10832134427f8cf1081a213434e8131139e0dfc6ae821b07ca0f8c1c680790009041e07c885710a2211c056840f109218f438485f31baa13442b68cf1035e0ff41d9884d00ba0c6c7ca844701b6388c20d884e815b214442380f910ae018c0568107109a22ec42781b1015606de2c981788363240c28f8646820f2fc479484ea815b211c4288063108a03e442b84d109fe19d40ce80ad109e41344099021108502b607c885709a222ec0568f17109903e668e88550b86211c20a81b110a2004c42485d5036e15342bd85910b2e02ac07c8843109e40f42ae8845087217cc12d854b020e2a840f341b78362214420a80131a4e06d4423819d013a214420c8389040e298c6e3864916f62e8c20e902c836306c40dac41100c506c620a8849108603d402b80ab08320f840d881631c8a08c415b8a27033a211c70b90828363363476684988353067427f884303de1a240c18849081e052437581a900c6107c34141af8ac6157442680ab032b07042018bf081f302ac42b80f9090a065207cc85701f20656791884e81f3210c42b80ab05a6215407c872505a2204a07cc55d09a20bec27887230e4e06542cc80f905a22124009881319821f1c6c2823b07c60f841f282390de6372430e8d0281f3210c7ea905a813f1644547408d88f63e7c23a406d80d601b438b857080e3081415682cf006e01c429c85bf006e015c180831301f241aa038c2d9059e0ab401b80571a3a081423e849d092e0c041898405011a027c03881b11aea1bfc0d78dc5147629340da8a2c835f274c4dd81b51389027e1678205006e0ab402b8301062610140388501059e0b6424e882b1a3a0bb40e9809f135a14fc471408d80ae347404681b7035e074e3058674836f21f44358dc51171027e24b875f0a0206dc04f866f0d8906de2808d910e0e0dda0dac40b1bd906c67348071840a015c01b8077060206c4038899f09be35b41f686a880e306c404681b5036e264c0388e5f13a901c601b87090be6027c29c85bf05660ad403841b78a02081402b8077006e05542058da31a1e1c2438283870be6365c43a85391bda027c4ca41b58a0206c402b8205060201dc04680371a3a27944ce81551a421c2438385f30cae027c29c85bf053e0ab415a89710c92095c61782971b8e082a0d8c05707e2105a0abc387092e14e2046c311011a1724102803709be35b40cb8e8b00ae0c1c1028358811b015c1028037011a21f442c83010a023484189870905660ad42f98071013e14e2046c057006e0b3c046886b10ae137c0db8d6d08fa127445c8df511621aec35881bb05a220a2046c1b50362015c1028a2f15b61c242f98585036e11f46fa9089011a0cb442e859502ad06de01b853907320e7c023898283630b3c0da8d1d116e213c7ce81b0836b00dc24b850520b906c61688820835f21a46e288b6835302746c3409f88fa125c40040578b22015a01bc441006d0126148809f0ebe26ba01bc24f061600dc18782510092105a053c551014d03160628f4c82fb158413941538a0e29920a8c56d0b590126024844d0b7d00de1288e07008e128c01b40f79caa230a05fc2ef05ee03da00fc0bf003d04c617a884281e30ccc7b440cd8b2a1702040c3650ead00f609481a9081100c60d88c4701b206c40668031027e00f406d812f01020b3c0e980f08103036c58982cf05a2418201ec0db158e04c40408b128063018c0a8815316463aac563906705763cf41c98bf9035600f4018802f18022fac16782d106d2085c6c9817c807b2d8c01e859f035e301c79483ad050a09ac600855706961fca0d7cb63007a36d41a68349011e0da460041a7843e3522066c0d9036206d401f8063188e021c015815302a204dc0a08f8b20e632ec16380cd1e520eb41428289196a1ed418f8c68819b3cf46538cbf069a32fc0a881530b3e0ac46da81ab034206bc0d380cd19061ed40f68c68836b018c5ef8137181106c60d885910b2a105a0d8d0650af2047c120855504fe0ec2082c10505ea0bc44a8410592360bdc4dd406383ae105403188a103ae004c0db810510e206d42688e5d05b208ac40e855d036107a6174875283af217c03188a1114e13cc0db810510e240840f441b7909606d403188a1020a3d8c3798d1f10e2392442f41b1839637f442f410585a2207403981b10b2a15b41d383f106b604141d982d504aa03947118327109616f413a889c8363223c039801b036209042c888a683630b4440e8063114206d483787051b2e14440eb41798ada05e2039c24510be08ac0da806311420b3c42582a10a22132437c869b1f0e11f45404063836a018c453885f0362)))) (q (q (ReplayFast.packedGroup 6 0x26644de81571b49028668e89c3028600544df8057138216041f080a11fc6054c1c3847d15261bb43558180814334744e18015137e015c4e0855d014211f40b48387031e1a946cb8a74814334744e1860b02860f842c080a10459063e0a18015137e015c4e083e1030334744e180a1084505a600a8d9d137d050e4d88131802a26fc09881688143102c4304015828626c468e89c30142268c1c4886102aa00520a1c14302d310444e2414382d225940a1899502d7096415e416989e60b6c4e180a1038a0b3c4ca414390c2050c4d8816905a6270a0b4c15509a2102c17f83891345050e4b281430e0a365c1698f631385050e837840f134d04c60988311138104c6098814304be270a0a1c1311386268c27f857d028e346c169899482630c444e0855d081e269c4d189030e121c146b586810be6341c6cb8a7505e6247417b8e69132a0b7428281ff1379046652b8142820f08a4172819c81db0f542c98e08817b410c0b440b586ae350411940ab806e02ac0e1804e81570c3c01b804f073610ca036c04f0039019e01b831280c3018422188a304820eec2bc800e80c310b41da4047880a10cc1d183a1008d016e05e80b5168d01666c0832709ca364c1ba83631da900f67b3832300b100760a4801d028e00f4208840f1052206440d805b10460c441cd8fdf1e4a209406488270abe240c30587091baa17cc2b4908d0a0a208202dc01d007a1044414881909fe103c40d8149028e016c40b812f00c220940bc8593104213143204061899e40441bf848b139e1c2418d83df0d423b5c28d8065070e3d7202dc01d007a10444148149028e0bbc68e88270ac619fa01ec01d007a208c0318149028e016c414806103aa20640d8882480c3007401e882300c6016c41484f31a3a209c0a481470ac6182c502881a80b7007468e8149028e1054055881910360b8401c801b104a1644120403d829200740a38d1d104e158c30584df14360c6c190803d0a0e035c19a81c7029e145c40b81e1102a17b43358dd5203a111a01ec01d1032286c190831b0292051c68e88270ac6182c414841709fe075441289030e12375422384811042141402d80ed0631007601e80611436018c033801d06d23da44eb401d9fba007426f901700da036c06c83910ff608fc28482c5060101b67ee839f003a105c03384df1a3a286c19083b71da215e4170812d029e0a5418c85050ed20f743008e1d1305019e26f901714360c8400e80e7082e019c00d80e300020d847d9850920ee0c043fd406787a2091a030c03d14360c8c0a48fdf01923d9c02cc06702d100f668e805900c200740b5840f0292135c170806d04fa04c42bd8119007a22f443d81e910d101b60c08107117e063c45e4061803a05ac207819f00da060403081af0352230a0d7c4f3007a23040d4c2cf14fe0012030c6af0cf612a437c8def118a01842eb406d859204bc096801b029215b41fe817900ba38bc0df85931e7a01b436a85f909560a240b6419f82d63f5c45f88bd0b0e063e08c803c82d7103c0a488b1115622bc44884f309a6161c1108f1310e615940d441498e6e13940b540f98afa067c808405980b2007407c81491a3a007407c82e10aee041e26989a1026213cc0ee803d020d0526269801d032a3474170813109e6063c83a87051056341c5278d1510f600f44394131918a22c4435887d0ac641b207cc2d3003603e40318131116223146f786fb1baa1a840a488c30c8e22320a4c1790b26052445c41318036018c09883a7042906a616781ae82930b3c3a88004826313cc00d80f9025e134c0318107042a001c0a4831b06fe23046f782cf0df60f4c0024107915e3b8445640f9832a181a02cc01d117e0464443805901f222f426c822110ee006c1d38ee1046503e645f82d310ee056c6848d1480b3007420b403d89ae274200ec4150822018c00e8005007a01642b980f9020e004c44a8013035222f2083c4150822018c00e8005007a38f402c855b0ae603e40838131025e05220d4c5110df21a6c11983e10e9e0372083c31b06462b0c71a81070df606a422586af0d5a144444c88b71116230481e88bc83532244456888311562abc4544107863637542f9844b020e22420a4ced700ca298c7ae413180b215cc00e82e0820f0c6c1918ac3089638d444188ab06ae1b8c45440f980b215cc2ad8415007a38f400e80051436035c18d8321038e053c0688259058219ac6ba8dd50dfe112c78e88ae80b3007402c8a1b1e4a035c19080ed829e0b8202cc01d007a016420a8e3d082203b41db87490f4e1e3c08340ed80b2105471e8f2901d20ecc7178ac3020d016620a8e3d0822018c2898013076e0ecc71785f920ca2b0c71a8f0314c60d5c3d9403d803a344c2c889090481007620885790156007468980590b22090415380eb0b9603e436688aa803b15e42088415003a0ecc1dd82311ece1eaa00ec4151c7a02ac35e841106462b0c07682311d9a00f40838507059e03e418c8a270039041e4328887112a22ac71a8f8501ea22cc7f78c1281db105456183231c7a1af42bc841100c60edc07680f910ca225411988ab1c6a3e1407a83e111663fbc60c40f989be141c16783608157105435e85790822018c289801317e20ecc717831b158602ac07c88971c6a3e144448867116a0d5c07a8c1281f3105421840ab8026) (q (ReplayFast.packedGroup 6 0x714461855d1d5d002e1de8009001600dc00c8d2d0862067400282eb180607a200cc1b5006e07a4037800b006e00240ce8489000a0bac2688867013215742c083e112b608b4813886302ae1bec2858597003200f201bc00b0012096c173803709a201bc0ce80570aba014202bc00b006e0024037819d05ce02840ce81cd00ae2222050c4d1077a10c47cb800480df0c9400e403781ea002417383bd0016004c01b8d2d05fa07fc208806307c21af46034037801206740e6806e8017002400581dd006e00240ce81cd03d201be0f08057813a1bda01bc1e905fa09241798d7d03da02dc0e580970ded002e01b819d082234b41de80090016037401b819d1a5a0ef400480570466157475783251045015e2088d2d0016002201bc1b500ae002420c83bd110e00dc0054057801202741758205077a01bc2c880571c322e642f280dd01ea09140118b6c80df002420c83bd00de0f84005823280df0ef4102800905d6106404e80a10bca178c182806f077a106405085e51746058c7a680c510ca093400e406f877a08c40378e45014a2db407a85171ed621940a4819120ba023475140a199822e6411880a4806f164401b407184b23e5c26a810b116100de01b807105e600dc0388009014204e441580928143015c0e281e905d20284002863f08fa125c0f38adb0e1217cc37181e0814329e40908057038a07a4174826b048215b40b881ed206212940c1407180ae07140f48589033a01c4029c0050e22002201bc037039204e201bc057014200dc45884d510d60024071819d00a618fc6f78057092e22e423e86fb0be61b8c446405389aa00140498eef1b82014a071c071089e001201bc05710d600dc004856b14f21274802819d0b7222e414f85d88143015c00480e301d61c146838d971bde028453c849d033a0fcc31f86d7000903ae2c382ef0bb5038e29d800501a30b6400e405383063e9c818404787fa011a01cc3bd01ea1632004c009022e018a004c0f310fa002443c803900ae21da01cc0f310fa002443c859108320344289801d0482014c27680eb01c60edc36d837314c60aaa004c86d01e621f412a8139001200e443b400984aa04e41f080f310fa034428384df001221cc1a8863101fd0956079841510f903ce07988790baa10640eac1d5082d03ce2be83150aba095438387050d36365c6f780f310e50956481886c822f045c436840f02720c5431e87051b2e37bc12a4039802600e212accf110e500e601c8bf110e500fe0d0803e84a304dc8338b3e82e70c14021405584c6098402a831702e5093e04d80dc848b221c45988950136067211fcc5d0f5a331211dc1a901ba063c0cf809b02b508962088224828b32a45c8814517fd08e6007801c844b0b442c8806c8367013c0ff4073809e01ca0c5c591009d060e28481d114d20f6c0c5407980f2230a012c5750049026e0c184fd013506be1128069023e06bc0af8408835f08e40d94109821206ba11cc3fd0b22105a10cca031452252c10c8a12844b10b47ac422181b2050210fc17d04b61c020bacd1d02e9086e68e89a0842f34744e642039a3a080a10acd1d1429084668e8a4a841734743cf42079a3a25620ffcd1d118107be68e8a3083db347441341e99a3a21a20f3cd1d116d078668e888a83bb347445e41db9a3a26220ebcd1d1371074e68e897a838b347446241c39a3a24920e0cd1d13a506fe68e894e837734744a041b19a3a258a0d7cd1d144106a668e8a1c8347347451f419f9a3a28320c7cd1d12b9060668e8a5282fb34744fa415b9a3a291a0a3cd1d11e904c668e890482433474457410d84ce00a2058cb99016232f205ac3d1036500f605a88d9021a237c40a80ab1fbe421c678803c821b043468e812111ae2394471906f0e0a365c27984d10262234c68e88e5038a238a098cd1d11c63d8c16788ce824302d420788d8821b02d420888d8816b043420a80b4821b347447188e5021a234c6858814821b3474471810d0e0a1c2c6cb86ab102a102c6d28ded070e364c0a3410d91ca368c46381db11aa04c41b788de816b02d409088de816b02d446a815b09be167c28384190b2e0cd440a8a1b001e0c84086415b91ae02d41f088dd0c6200240a341319a3a238c472813102b6234c167817c82633474471838902621c2a0bec8cf03023474471838902fa159a0c0c40b1029048668e88d50712238c090817d8dfa04c63558da51029048668e88e309a23be440a41099a3a03d44e9403f807e04243df411d83760052080c11d06a503e633680f502aa35fa05ac05711c102662058489000a1344205841905d600740a481310ac6068c2768cfd0af2144c04c886b01f2219c1fb8416813308742c88d390bc6216c80b80b5094e026207fc5970d5103b609080ed0ae1009634d86511f0e115c0be402381fe04040358025004606440464175939a294a0b4c01f01b9055e23e848b02ea00520a9c1290b6a1f3a0a1c57904ed005600a89bf02623c944e141318286265409889b102a62714685886082a7028420a89a6828704c44d880a1134e006c20a8861074e268c4e2840b06f22702050cd1d1386050c05089c510c2102c2c38153138215744cc842482a734744e181430142271443081531a1626520a9c015137e050c68e89c30142271443080ab0816161c16882cf028e2594363856509f2) (ReplayFast.packedGroup 6 0x15b412b82f501ea163c286809908f60ca40458299053e101c2f78f0f079502660ed825705ea05fc346808b8cae101a039c25705ea03d42c783fd033e397c38487070be6195c14c829f132e164c2df89b702b501be17a81a9046601bc0ed83e70cae1c1c045406f859e085a02bc0dd057206a41f0817504b603d42c7806f079601cc0c781cd00ae1bda039c32905ce143c03981310eaa19a432b894d033e05fc19683ff02b501ce17380f508ca167404b817f029a07944a6406f85ce03d434586931a0e189c32e8d610bda1d540a6894d031e071c098809702fe090c2484067844a190a02fc01105fa03740be818f03ba067c2088d2503dd016612580728027030c5de40119afa37ac2c889e9082a004402c8013128a28644d5805f041901662c889e900b215bc20a8041016628da02cc591061e10542f382230371004602c801080bf4054721848680b310542c8841100a2009c2d9810100a227a451b402780320c4a008c5910ada16dc49880270022016420a89e91afa104402f811b012a08240218331061e275a02fc5b102361a140fa402780b210542c889e91afa104479a833d1da6009c2df8fbb00320b92008c4150b2235f402f84111afa004402c806f00ce32da037c415082235f46f580111452004c2c88a0100b227a404e806719822e641e180fb1819019e17889b2802310542c88d7d0022017e76980668023004406a85910ada11242db401180be016420a859113d237ac6be84110026280c1968cb719b616bc0a983651c12004480a8c8680bf016420a85910bce37ac6be841108fa017c1968067196e01bc24380130b2211f403384bf0b6604a46ff8011190e1d9c0b2824708ba31b42228cc880230824107804300222e7a037c47d0b2229da033cdff0675017e23e8a03002611fc04f89fe80b3105403380130b22104402f89e90bce12fc0df8d7d129224ec03786e30d761ac427784d11b221b4c28d83870132251c6f580588133158c3cd8ef680df11f423f809f128d017e20a8067002616442f384ef13d235f40378099014610d402f40a38712081c488843511ed026620a843100cd017e1c4805f096a1b8a037c59113d201b4022841500ce179c2778d7d127e01bc218890a812b0fe465b406f802601bc2c58439037613442c88f630bfa1bec2f984630ada10ec1df406f88fa11fc04f893c80db16440bc4067882a16444f48deb0822252c0c78e19033a102c11f8e8d130d010678f88f280630bd417888cc803300c4036830b060a0c3c00c82cf05a201043fd906706d60072020ceab034e3e2c020836b1536007c4eb89ba8083018c435801f01ce275a00cc06f009e00c4036887d0082006412182d9117e071408c819d18060012020c87d04960062018c305061e010400b80090062024c12181fb03f202fc62382130326094411040318082005c187830506160254033800900da20ac04c803105ea085437281df132100c66238155006102664f085cf20a1025600b8041009e0022045d0751d0a08ca00bc2d1002e01ce055801c802f0b441678305061e08d4037804f00e6001400b82f501ba13cc10881e91dc2219a00bc0170466077441190011d09005e83a84f304221c243508521070e005a037c06d0616014e70384168063311c018906703190106037859f009e35ec2be82ef05720c2c182830f046a32a462380a31d0a1a843828d071a32022c27983c900a601040508cc10b420afc25b862e8083144c6548111046a08f40c98c85099a01040d085210a3a3f2405d834f030e17fc10585e881170bbc68c8d0503ba0924785406f8fea06cc177830b060a32a41878c4702221fd4033806f011605540ee82bd04b2097412d809518d607cc0f6408b80de0c3c182830b00ce1fd417781ef028e41d416c87052092074a037c30f060a0c2c03382ef01462bb46238ca90fea01b411a81cb207601bc0eb815502b2022a037c1cb05de028c31c900d019e38346ba84f30e1a01ba045c6390b8a0a9432f860303ba13cc26981eb097a022a037c06f0e5a068a029c24305b2014c0ce406d860a02b4182806d1a9202642cf804f061e028405a806281330264036c2431a5a01b204cc305013202b67bd830f14ba06e204cc099015a08cc51280b5860a0c3c6a487fb082a037c07e8a6313ad02b61828d7d0616035451280e71a5e05a2050c0e70ff502661828d7d061608ac06a83f1144a284c4a58a29049e280a03cc051085a0c3c093830707e219240b085c9018201e4365804f020e065c2828faf003901e6216830f00a20c1c2e4812702c203041f880c70c920f441e7804f020e02d44d484eb1dbe29141178473032d01be4808adb030101462168185082e0c342e4805080af02740cf40518ada0c1c0ca874a80733d9c2e940379b2602f2012c2d502f2003a005c139003a0b64012801d05e606740688005006e002c00482eb038a0ef40568070804b00dc00588bf0072230c0e2801d000a3d8c37c805101ee139c012886a80a3002c01b81c5000a3d8c37c869b00f200e6005803710d600dc00e800b007222fc16c803700160714268800905ce096c00285651c7500e600482e701ea014401c801d0016019c179830080a3163c004825b001600dc0e2829f055a0a640fb8004807300241738307007100de005821b14ae007400483a905b2001200cc82910d6))) (q (q (ReplayFast.packedGroup 6 0x10bc0038fb900a702241294051800e3d9a024c2c5014100ee02c8312801b06f40b6400b85ee0bd40e1400380061664112800b0822062a001c03b009215e400183bb023e10540d78ed68007050c2bc821d04c60b5402880ef082210540058d9b0db606640278487001a01bc00180d280a31184024c579043a015404280968077006c002402d8bf641944c140218dc225ac178891480271464010400785b20b44002c005060e001a002c00700f2419400280510a2e001c186906501263dcc01d840f1d1a10bc208815f00f20c3c7b5802d0226019c07881d104522a7436d84e3067a2a541538043028a1f4c01389cb0ab62af402483c300260a3c30789ae805b1044187807700a6356c01640538fa600c2016c807082201dc20c8079061e0c347cf8bc91982025403a8cbd016200b40878ab080a30174027403b80ba0d6c0284013842a0422003c013000e094c00240138bf201ac0cc8f2901d2001c049851709da2fc40bd83eb0d720c1451b4007a0ce010c7b5809303e2080401d8303044e179400280070026103c7a88f490865004e029804e800f01c4049807f03e2080401d82270bca0014009804f082e001c16f401380e2024c03f8eab03e2419c10086db158e00ec1818671002607f41b686bf044e17943fc82bb03c60c041028091015e10cc69d8471050a312427183ab054d0246563842b012101c604981f1040200ec0fe82270bca0264180401380e204fc002807f152e2b1c03f8eab002501c60028ac700fe3aac0388135002501c67558ba480773aac03f87fa80130e9c20b4005801610540048005013a00ec0ce81cf029201c201dc09b000a002404e83b90aca00244358eaf007620a204ec00b082a086a04dc00b0136027420a81c4813b00140b580088137002400282590aca026c2688009023238ea04dc005001212240ce8dcb001500de08e803c802300dc008409983060042023c0470021025e06b8010811b3f7c0084017802e0042045c1d9002101ce0c4801080b30164008400380060042037c12b002101b6819801080cf109c00840639456004202bc67700210116289876e801b0034008403b85e6004201ac49d002100c629c8010804f20246694025806200f2011c265021900863ac8102803701b41688023082208e200bc0592069004601a80210036004400b8023001e018a00bc01b004e008400b80110466157406e804513c1006e0138017002208cc2ae801b01ba009401d89dd008b096c1738e3a8077037407a801104660f8400d86bd0042307c60d823100a228d44b08be8806b006c0108416804b022c0108035044a009201ac011002e009c119855d0816174437e86ab0de612a400d80dd1cf6109450f4027802e052430584d501ba009c7d48d7b05a227aa013c01b002e13540a48a1701ba03d435e860b064a3864503908312a5008e11282d48043037401084110046005c00882330aba052452082d1120e3c7437c8651006a0b3c4c5402381ba008473d801104661c146cb80170aba0b4403740218822288c01080dd1af639ec3828d97002e05246f789ea8043037400b8011046615744fb825b1c7605247d4401180220ff402e80210bf2052407640118022008400d8023058a054401380510165008e0bc801080430b3c008c03b01ba34b42c8801b002227744ec80450482026c05386a90a163dac046401180760374696801105c6006c01089450822025c4a5402181ba096c01180dd003600ec2c8805701ea004418280431a5a10441208219014e008202bc4111425008e00d802313fa01cc00540238036037401d801105c6025a010c50b00460234010874c8077019c1fe80dd013e03d42c780671446006c2b682b101c22b0c01d89f7141e096c02b82990132195202bc0f5053e265c2c98f15149100ee06e809f01ea163c0338a230076276472f87090e0e17cc32b85ef00ae0a6414f89970daa164c4bc40578b1e152472583cd1cca200a01dc0dd013e03d42c78a2304b6015c14f803b0531015e03380dd132e164c02b809d1a41027e00d80dd13ba287c4fe8e5f013b1c1404ccd071c91019e00d80dd002e019c4fb89e11cf61c146cb800b08161854748896d05b223a2033c0dd1446006c0338a1f1466025e00580f91c91019e5118d05002d00ee32a86571a0e1c1c3c384b91c01006e01d801b00ce022e168801c80cf103c1d3804e8077037401d83f10b2a15b42db847d082a005c0a482b106361f0c0338a40807710545118017046615740a4803b13ee3ea4045403b881e10540a4895f002e00ec6bd870513d6365c6f6840b0d9d022e12d8e3a80e7055474a406f802e052453a403b84663a14177803a80cf005c3fa89ea80af13fc27c8a088077240c4ec4017833e00ec0c084ff01ba348400b82f50e0a341c02b401783ba005c20782cf001e017e2ca817880af391c0be403b882a005e3808017030200ec03382fb1afa08ea01dc41103de05f402f80570465005e00b806f0352163c167817d043e077401d815503de2a2c1018d1b05b204c201dc2f5121e3dbc30f84b91d49005e03782f50352076c12b808b02b6080c56d87070e16195c312868d0c8a05fc0c78073002e00ec0be401783de0bd407a82f903ba05540a58097002e08a2045c1a900de076c17a858f0116063c73c87051a0e38840db817c811701bc2c981a903b6) (ReplayFast.packedGroup 5 0x3c5638eab0091003e0078013002e00342198f2901b60b3c6cd8053060a034a007c013002e003421983ad00a20dc2006c013081e1af400b8419085a3dcc026800f023e4194187826b0af2010c006815f158e0ecc02d8ac30036007c60b8c1b182a272c5938b6d069a05dc015837b022a2ffa00fc04300b6007c66f8abd1692335c1af817700560d04645803f195d007e021805b003e012c1af8177037a0084017802b1661008603d8cd3195a321c1a6803e803f010c02d89a5004e00ac03d401b833606b40d281ab009631cc1438cb2801f004c2168a55001d00661ae80178066004e0278013002b0b140044013802600540028e5d082d0056415800480270fc45128416801f001c049800d860e0026163800d001e006c004400f80ba0036006801d081e1af40078059061e35240038045019209ec092400f800e007420786bd0066002c167800f00ca057c2fc8aa31d56023c1c980150026005a00ac15f00d228e481b8eb302cd003e167801d081e1af400680a51ece003c0168124801f3d9c00e800b20ca2a62006c055059e007420786bd0016003403285f915463aac0a08799188d003600e82cf001a001c0058f67005a084a006c00700bd002e00d8019001600340828007004a13641678021003a102c73086fd0c360554007813d0276021c0728252801f0c3400a830f001a0064171801b000e0b3c03c801d001e16fc0418021020a002c012847d046e3d8c20586f30a6a12a400f82f50f06008c24a891e803f16fc4aa89270ad6125406686850082007a00ac00d0032006c1868007059e01e400e800f0b7e00d401081050016009423e840b0a6a005417a82f112a90036006801905c6103c70c81b8804700f401b80150cf618dc37c8281124d003621780071ed202340038f6902be10b40ae800d06420dc2006c12d025e0074187814f004600a41679065007200340258ed68033015c12182cf0032017e00e830f019200cc05440198032015a02ec2cf001e007202bc01b00ae0074167800f00be105a02bc40f00ba001c16782e30626010402b9037003a0b3c70b802d1ece049202bc2e30626103c1678047056a0b1c2fc812f075e015c528405d85c601560038f7300aa018a02bc01d1d563d54099400b8016015a02ac055025e00740ae830f02be3da422d85d304520d7c030405783620bc40e040118866015c008405580660076003801c806710bc02a803304a601f40658d3700030b147b5800500020c0c1454033881e01541628f6b1ea200147c5842b085e036479e8ac7051205cc02e816f017208d40198653083200ac09b836d1fd638b41ce8c4e80bb10bc1c040559f16)) (q (ReplayFast.packedGroup 2 0x26004800f8016036c7d8800b00020b14563830100da00cc039803101a610cc09180808017003c00080590016260c1678aa3008e40dc028400f8066001400080590022022c01d400d811a00060098017001a10cc007825320ce01f475580190142012400080050a2e001c2bb87de801f004c00b800d0866) (ReplayFast.packedGroup 1 0x7400a80010012001c7b480790002000c002808d0016398c20b400b809e001c7b4800c8013000c00481d5009d002600580db001e00245638d9b00a5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23602 : (runProg 6 (evenMask 217) (s23602,get4 s23602 0) p23602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h91 h94 h96 h102 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u109 (R u106 (R u102 Z2379 102) 106) 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u111 := (R (R (R u109 (R (R Z2342 u101 101) u105 105) 109) u110 110) u125 125)
  have u77 := (R (R (R u109 (R (R Z2346 u101 101) u105 105) 109) u110 110) u125 125)
  have u47 := (R u111 Z2401 111)
  have u13 := (R u77 Z599 77)
  have good : Claims4 f s23602 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u94 Z1122 94),(R Z5733 u103 103),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u106 Z2282 106),Z7257,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3372⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4852 u78 78) u103 103),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1322,Z6094,Z1322,Z1322⟩,⟨Z2668,Z7599,Z2668,Z2668⟩,Z3684⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5183,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z6670 u64 64) u128 128),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R u53 Z2821 53),Z3880⟩,⟨⟨Z926,Z5405,Z926,Z926⟩,⟨(R Z2001 u47 47),Z6964,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z3002 57),Z4298⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4763 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1162,Z5816,Z1162,Z1162⟩,⟨Z2472,(R (R Z7292 u64 64) u128 128),Z2472,Z2472⟩,Z3463⟩,⟨⟨(R Z328 u79 79),(R Z4885 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1398,(R (R Z6230 u64 64) u128 128),Z1398,Z1398⟩,⟨Z2707,(R (R (R Z7684 u64 64) u110 110) u128 128),Z2707,Z2707⟩,Z3756⟩,⟨⟨(R u68 Z586 68),(R Z5218 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6749,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R Z2883 u64 64),(R Z3984 u78 78)⟩,⟨⟨(R u4 Z978 4),(R (R Z5457 u91 91) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2073,(R (R Z7026 u64 64) u128 128),Z2073,Z2073⟩,Z3072,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4783 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1208 u32 32),Z5859,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7456,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3539⟩,⟨⟨(R u68 Z365 68),(R Z4901 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1472 u13 13) u30 30),(R Z6386 u110 110),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u117 Z2738 117),(R (R Z7790 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3791⟩,⟨⟨(R u15 Z711 15),(R Z5266 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1825 4),Z6867,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2918 57),(R Z4040 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R Z5496 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2193,Z7098,Z2193,Z2193⟩,(R Z3104 u128 128),(R Z4540 u103 103)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4807 u78 78) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1270 121),Z5982,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2623,Z7501,Z2623,Z2623⟩,Z3585⟩,⟨⟨(R u65 Z427 65),(R Z5099 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R (R Z6491 u64 64) u128 128),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨(R u117 Z2783 117),(R Z7838 u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3839⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5311,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1862 68),Z6905,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2950 57),Z4198⟩,⟨⟨Z1070,Z5568,Z1070,Z1070⟩,⟨Z2248,Z7196,Z2248,Z2248⟩,(R u111 Z3254 111),Z4664⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4722,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1134,(R Z5743 u103 103),Z1134,Z1134⟩,⟨Z2293,(R Z7261 u110 110),Z2293,Z2293⟩,Z3382⟩,⟨⟨Z249,(R (R Z4856 u78 78) u103 103),Z249,Z249⟩,⟨(R u94 Z1331 94),Z6110,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2675,(R (R Z7622 u64 64) u128 128),Z2675,Z2675⟩,Z3696⟩,⟨⟨(R u4 Z554 4),(R Z5193 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1638 96),(R (R (R Z6698 u64 64) u110 110) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u117 Z2836 117),Z3884⟩,⟨⟨Z944,Z5413,Z944,Z944⟩,⟨Z2038,Z6976,Z2038,Z2038⟩,(R u57 Z3012 57),Z4306⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4767 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1176,Z5843,Z1176,Z1176⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7410 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3470⟩,⟨⟨Z334,(R Z4889 u78 78),Z334,Z334⟩,⟨(R Z1419 u32 32),Z6306,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2714,(R (R Z7704 u64 64) u128 128),Z2714,Z2714⟩,Z3761⟩,⟨⟨(R u68 Z592 68),(R Z5224 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1765,Z6781,Z1765,Z1765⟩,Z2897,(R Z3988 u78 78)⟩,⟨⟨(R u4 Z986 4),(R Z5476 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2099 57),Z7038,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3086,Z4388⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4790 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1217 96),Z5865,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2582,Z7461,Z2582,Z2582⟩,Z3547⟩,⟨⟨(R u68 Z372 68),Z5059,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u94 (R u77 Z1481 77) 94),Z6422,(R u94 (R u77 Z1481 77) 94),(R u94 (R u77 Z1481 77) 94)⟩,⟨(R u117 Z2748 117),(R (R Z7802 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3803⟩,⟨⟨(R (R u15 (R Z729 u13 13) 15) u47 47),Z5293,(R (R u15 (R Z729 u13 13) 15) u47 47),(R (R u15 (R Z729 u13 13) 15) u47 47)⟩,⟨(R u4 Z1833 4),(R (R Z6877 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2928 57),Z4122⟩,⟨⟨(R u53 Z1027 53),(R Z5502 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2210 u47 47),(R (R Z7144 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R Z3179 u64 64),(R Z4548 u103 103)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4811 u78 78) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1282 u91 91),(R Z6014 u110 110),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2639,(R Z7535 u110 110),Z2639,Z2639⟩,Z3593⟩,⟨⟨(R Z464 u42 42),Z5111,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1566,Z6526,Z1566,Z1566⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R (R Z7845 u64 64) u110 110) u128 128),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3860⟩,⟨⟨(R u65 Z849 65),(R Z5324 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1963 102),(R Z6913 u110 110),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z2973 121),Z4237⟩,⟨⟨(R Z1098 u30 30),Z5572,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2266 u42 42),(R (R Z7201 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3325,Z4678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4751 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1151,(R Z5752 u103 103),Z1151,Z1151⟩,⟨(R u111 (R u109 Z2430 109) 111),(R Z7274 u110 110),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,Z3417⟩,⟨⟨(R u102 Z264 102),(R Z4870 u78 78),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1348,(R (R Z6166 u64 64) u128 128),Z1348,Z1348⟩,⟨Z2690,Z7641,Z2690,Z2690⟩,Z3722⟩,⟨⟨(R u4 Z563 4),Z5203,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1649 96),Z6719,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2857 u103 103),(R Z3930 u103 103)⟩,⟨⟨(R Z964 u91 91),(R Z5422 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z2053 u38 38),(R (R Z6991 u64 64) u128 128),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u121 Z3026 121),(R (R Z4328 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4773 u78 78) u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1180,Z5848,Z1180,Z1180⟩,⟨Z2498,Z7428,Z2498,Z2498⟩,Z3493⟩,⟨⟨(R u4 Z341 4),(R Z4893 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1436,Z6330,Z1436,Z1436⟩,⟨Z2718,(R (R (R Z7729 u64 64) u110 110) u128 128),Z2718,Z2718⟩,Z3776⟩,⟨⟨(R (R (R u77 Z646 77) u78 78) u79 79),Z5230,(R (R (R u77 Z646 77) u78 78) u79 79),(R (R (R u77 Z646 77) u78 78) u79 79)⟩,⟨Z1799,(R (R Z6805 u64 64) u128 128),Z1799,Z1799⟩,(R Z2906 u128 128),(R (R Z4008 u78 78) u103 103)⟩,⟨⟨(R u68 Z999 68),(R Z5488 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2182 106),(R (R Z7052 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3093,Z4406⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4795 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u96 Z1228 96),Z5870,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2601,(R Z7475 u110 110),Z2601,Z2601⟩,Z3566⟩,⟨⟨(R u68 Z379 68),Z5085,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z6450,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u53 Z2755 53),(R (R Z7817 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3827⟩,⟨⟨(R u15 Z759 15),Z5297,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u4 Z1838 4),Z6886,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2934 121),Z4166⟩,⟨⟨(R u117 Z1053 117),(R Z5507 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u111 Z2221 111),(R Z7159 u110 110),(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R Z3183 u30 30),Z4610⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4819 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1304,Z6046,Z1304,Z1304⟩,⟨Z2659,(R (R (R Z7563 u64 64) u110 110) u128 128),Z2659,Z2659⟩,Z3613⟩,⟨⟨(R Z487 u78 78),Z5172,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u15 Z1570 15),Z6630,(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u53 Z2807 53),Z3868⟩,⟨⟨Z882,Z5338,Z882,Z882⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z6935,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,(R u121 Z2977 121),Z4248⟩,⟨⟨(R u94 Z1110 94),Z5580,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u106 Z2271 106),Z7225,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3337,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4757 u78 78) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1155,Z5807,Z1155,Z1155⟩,⟨Z2454,Z7285,Z2454,Z2454⟩,Z3428⟩,⟨⟨Z291,(R Z4874 u78 78),Z291,Z291⟩,⟨Z1364,Z6210,Z1364,Z1364⟩,⟨Z2699,(R (R Z7666 u64 64) u128 128),Z2699,Z2699⟩,Z3729⟩,⟨⟨(R u68 Z577 68),(R Z5213 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1706 u101 101) u105 105),Z6734,(R (R Z1706 u101 101) u105 105),(R (R Z1706 u101 101) u105 105)⟩,Z2878,Z3963⟩,⟨⟨(R Z969 u91 91),(R Z5427 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u102 Z2068 102),(R (R Z7008 u64 64) u128 128),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u121 Z3037 121),(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4779 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1195,Z5855,Z1195,Z1195⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7438,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3531⟩,⟨⟨(R u4 Z351 4),(R Z4897 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1447,Z6350,Z1447,Z1447⟩,⟨(R u53 Z2729 53),Z7782,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3784⟩,⟨⟨Z670,Z5234,Z670,Z670⟩,⟨Z1815,(R Z6825 u110 110),Z1815,Z1815⟩,(R Z2910 u128 128),(R Z4028 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R Z5492 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z7076,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,(R Z3100 u128 128),(R Z4528 u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4799 u78 78) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1242 57),Z5962,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2609,(R (R Z7482 u64 64) u128 128),Z2609,Z2609⟩,Z3577⟩,⟨⟨(R u65 Z415 65),(R Z5095 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u94 Z1537 94) 96),Z6486,(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R u53 Z2762 53),(R (R (R Z7829 u64 64) u110 110) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3831⟩,⟨⟨(R u15 Z767 15),Z5305,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1854 68),Z6899,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R u121 (R Z2945 u105 105) 121) u125 125),Z4182⟩,⟨⟨(R u117 Z1062 117),(R Z5538 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u111 Z2234 111),(R (R Z7172 u64 64) u128 128),(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R Z3233 u64 64),Z4620⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4823 u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1316,Z6074,Z1316,Z1316⟩,⟨Z2663,(R (R Z7577 u64 64) u128 128),Z2663,Z2663⟩,Z3639⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5179,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1581 96),(R (R Z6650 u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u53 Z2817 53),Z3876⟩,⟨⟨Z913,Z5400,Z913,Z913⟩,⟨Z1981,Z6944,Z1981,Z1981⟩,(R u121 (R u106 Z2982 106) 121),(R Z4270 u103 103)⟩,⟨⟨(R u94 Z1116 94),Z5585,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2278,Z7239,Z2278,Z2278⟩,Z3353,Z4698⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4712,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1125,(R Z5734 u103 103),Z1125,Z1125⟩,⟨(R u106 Z2284 106),Z7258,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3373⟩,⟨⟨(R u65 Z213 65),(R (R Z4853 u78 78) u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u94 Z1325 94),(R (R Z6097 u64 64) u128 128),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2670,(R Z7601 u110 110),Z2670,Z2670⟩,Z3686⟩,⟨⟨Z546,Z5187,Z546,Z546⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z6674 u110 110),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,(R u53 Z2822 53),Z3881⟩,⟨⟨Z935,Z5408,Z935,Z935⟩,⟨(R Z2002 u47 47),Z6969,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u57 Z3003 57),Z4302⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4764 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1165,Z5838,Z1165,Z1165⟩,⟨(R (R Z2475 u47 47) u64 64),Z7399,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3464⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4886 u78 78),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1415 u32 32),Z6294,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2709,(R (R Z7687 u64 64) u128 128),Z2709,Z2709⟩,Z3758⟩,⟨⟨(R u68 Z587 68),(R Z5219 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6755,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,Z2891,(R Z3985 u78 78)⟩,⟨⟨(R u4 Z980 4),(R (R Z5458 u91 91) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2076,(R (R Z7030 u64 64) u128 128),Z2076,Z2076⟩,(R Z3073 u64 64),(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4784 u78 78) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 Z1210 96),Z5860,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2560,(R Z7457 u110 110),Z2560,Z2560⟩,Z3540⟩,⟨⟨(R u68 Z366 68),(R Z4902 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1473 u13 13),Z6394,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u117 Z2741 117),(R Z7792 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3792⟩,⟨⟨(R u15 Z713 15),Z5278,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1827 4),(R (R Z6868 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2919 57),(R Z4042 u78 78)⟩,⟨⟨(R u68 Z1016 68),(R Z5497 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2198,(R Z7114 u110 110),Z2198,Z2198⟩,(R u57 (R u53 Z3110 53) 57),(R Z4542 u103 103)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4808 u78 78) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1271 121),Z5986,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2634,Z7510,Z2634,Z2634⟩,Z3586⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5100 u91 91),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1553,Z6506,Z1553,Z1553⟩,⟨(R u117 Z2784 117),(R (R (R Z7839 u64 64) u110 110) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3854⟩,⟨⟨(R u1 Z814 1),Z5312,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1863 68),Z6908,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2951 57),(R Z4212 u103 103)⟩,⟨⟨Z1076,Z5569,Z1076,Z1076⟩,⟨Z2250,Z7197,Z2250,Z2250⟩,(R u111 Z3256 111),Z4672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1135,(R Z5747 u103 103),Z1135,Z1135⟩,⟨Z2364,Z7263,Z2364,Z2364⟩,Z3412⟩,⟨⟨(R Z250 u38 38),(R (R Z4857 u78 78) u103 103),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1338,Z6146,Z1338,Z1338⟩,⟨Z2677,(R (R Z7626 u64 64) u128 128),Z2677,Z2677⟩,Z3718⟩,⟨⟨(R u4 Z555 4),(R Z5197 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z6710 u64 64) u128 128),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,(R u117 Z2843 117),Z3885⟩,⟨⟨Z947,Z5414,Z947,Z947⟩,⟨Z2039,Z6980,Z2039,Z2039⟩,(R u57 Z3013 57),Z4308⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4768 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1177,Z5844,Z1177,Z1177⟩,⟨(R u111 Z2485 111),(R (R Z7422 u64 64) u128 128),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3471⟩,⟨⟨(R u4 Z335 4),(R Z4890 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1420 u32 32),Z6318,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2715,(R (R Z7711 u64 64) u128 128),Z2715,Z2715⟩,Z3762⟩,⟨⟨Z595,Z5226,Z595,Z595⟩,⟨Z1773,Z6787,Z1773,Z1773⟩,Z2898,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u4 Z987 4),(R Z5477 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2176 106),Z7042,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3087,Z4398⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4792 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1223 96),Z5866,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2585,Z7462,Z2585,Z2585⟩,Z3550⟩,⟨⟨(R u68 Z373 68),Z5067,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u77 Z1485 77),Z6426,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),Z7803,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩,Z3806⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z5294,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u4 Z1834 4),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2929 57),Z4126⟩,⟨⟨(R u53 Z1032 53),(R Z5503 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2214 u47 47),(R (R Z7151 u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R (R Z3180 u30 30) u64 64),(R Z4552 u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4812 u78 78) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1288,Z6022,Z1288,Z1288⟩,⟨Z2646,(R (R Z7538 u64 64) u128 128),Z2646,Z2646⟩,Z3594⟩,⟨⟨(R Z466 u42 42),Z5114,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u15 Z1567 15),(R (R Z6530 u64 64) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u117 Z2788 117),(R (R Z7848 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3861⟩,⟨⟨(R u65 Z851 65),(R Z5326 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1966 102),Z6915,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u121 Z2974 121),Z4238⟩,⟨⟨(R Z1100 u30 30),Z5573,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2268 u42 42),Z7206,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3331,Z4682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4752 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1152,Z5798,Z1152,Z1152⟩,⟨(R u111 Z2433 111),Z7276,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3418⟩,⟨⟨(R u102 Z270 102),(R Z4871 u78 78),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1349,Z6174,Z1349,Z1349⟩,⟨Z2693,(R (R Z7642 u64 64) u128 128),Z2693,Z2693⟩,Z3724⟩,⟨⟨(R u4 Z564 4),Z5205,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6722,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2859,Z3950⟩,⟨⟨Z966,(R Z5424 u91 91),Z966,Z966⟩,⟨Z2055,Z7003,Z2055,Z2055⟩,(R u121 Z3027 121),(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4775 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1181,Z5849,Z1181,Z1181⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7430 u110 110),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3498⟩,⟨⟨(R u4 Z345 4),(R Z4894 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1438 96),(R Z6334 u110 110),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u53 Z2721 53),(R (R Z7732 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3778⟩,⟨⟨Z663,Z5231,Z663,Z663⟩,⟨Z1805,Z6818,Z1805,Z1805⟩,(R Z2907 u128 128),(R Z4016 u78 78)⟩,⟨⟨(R u68 Z1002 68),(R Z5489 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),Z7068,(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,Z3094,Z4410⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4796 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1231,Z5871,Z1231,Z1231⟩,⟨Z2602,Z7477,Z2602,Z2602⟩,Z3568⟩,⟨⟨Z384,(R Z5088 u91 91),Z384,Z384⟩,⟨(R u96 (R u94 Z1530 94) 96),Z6466,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u53 Z2757 53),(R (R Z7822 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3828⟩,⟨⟨(R u15 Z760 15),Z5299,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u68 Z1848 68),Z6888,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2936 121),Z4170⟩,⟨⟨(R u117 Z1056 117),(R Z5508 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u111 Z2222 111),(R (R Z7162 u64 64) u128 128),(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R (R (R Z3205 u110 110) u125 125) u128 128),Z4614⟩⟩,⟨⟨⟨Z175,(R Z4820 u78 78),Z175,Z175⟩,⟨(R Z1310 u30 30),Z6050,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2660,(R (R Z7566 u64 64) u128 128),Z2660,Z2660⟩,Z3620⟩,⟨⟨(R u15 Z500 15),Z5175,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1571,Z6634,Z1571,Z1571⟩,(R u53 Z2808 53),Z3873⟩,⟨⟨Z885,(R Z5370 u103 103),Z885,Z885⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z6937,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,(R u121 (R u106 Z2978 106) 121),Z4252⟩,⟨⟨(R u94 Z1113 94),Z5581,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u106 Z2272 106),(R (R Z7226 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3341,Z4690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4759 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1156,Z5811,Z1156,Z1156⟩,⟨Z2465,(R (R Z7286 u64 64) u128 128),Z2465,Z2465⟩,Z3456⟩,⟨⟨Z297,(R Z4875 u78 78),Z297,Z297⟩,⟨Z1365,Z6214,Z1365,Z1365⟩,⟨Z2701,(R (R Z7672 u64 64) u128 128),Z2701,Z2701⟩,Z3732⟩,⟨⟨(R u68 Z580 68),(R Z5215 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1712,Z6736,Z1712,Z1712⟩,(R Z2880 u64 64),(R Z3980 u78 78)⟩,⟨⟨Z970,(R Z5428 u91 91),Z970,Z970⟩,⟨(R u102 Z2070 102),(R (R Z7015 u64 64) u128 128),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u121 Z3039 121),(R Z4355 u91 91)⟩⟩,⟨⟨⟨Z88,(R Z4780 u78 78),Z88,Z88⟩,⟨Z1198,Z5856,Z1198,Z1198⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7439,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3534⟩,⟨⟨(R u4 Z352 4),(R Z4898 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1469 u30 30),Z6354,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u53 Z2735 53),(R Z7783 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3786⟩,⟨⟨(R (R Z675 u13 13) u30 30),(R Z5261 u103 103),(R (R Z675 u13 13) u30 30),(R (R Z675 u13 13) u30 30)⟩,⟨(R Z1816 u103 103),(R (R Z6828 u64 64) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R Z2911 u128 128),(R Z4032 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R Z5493 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),Z7080,(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,(R Z3101 u128 128),(R Z4532 u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1248 57),Z5970,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2610,(R Z7484 u110 110),Z2610,Z2610⟩,Z3578⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z5096 u91 91),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z6487,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u117 Z2780 117),(R (R Z7832 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3833⟩,⟨⟨(R Z784 u32 32),Z5307,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1857 68),(R (R Z6900 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2946,Z4184⟩,⟨⟨(R u117 Z1064 117),Z5554,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2235,Z7190,Z2235,Z2235⟩,(R (R Z3234 u47 47) u64 64),Z4656⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4824 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1317,Z6078,Z1317,Z1317⟩,⟨Z2665,Z7582,Z2665,Z2665⟩,Z3641⟩,⟨⟨(R Z541 u79 79),Z5180,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1583 96),Z6654,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u53 Z2818 53),Z3877⟩,⟨⟨Z914,Z5401,Z914,Z914⟩,⟨Z1984,(R (R Z6945 u64 64) u128 128),Z1984,Z1984⟩,Z2999,Z4286⟩,⟨⟨(R u94 Z1117 94),Z5586,(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨(R u106 Z2279 106),Z7242,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3355,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4714,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1129,(R Z5735 u103 103),Z1129,Z1129⟩,⟨Z2285,Z7259,Z2285,Z2285⟩,Z3375⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4854 u78 78) u103 103),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u94 Z1326 94),(R (R Z6098 u64 64) u128 128),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2671,(R (R Z7604 u64 64) u128 128),Z2671,Z2671⟩,Z3691⟩,⟨⟨(R u4 Z548 4),Z5188,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6682,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,(R u117 Z2833 117),Z3882⟩,⟨⟨Z940,Z5409,Z940,Z940⟩,⟨(R Z2003 u47 47),(R (R Z6970 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z3010 57),Z4303⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4765 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1172,Z5839,Z1172,Z1172⟩,⟨(R (R Z2477 u47 47) u64 64),Z7400,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3465⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4887 u78 78),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1417 u32 32),Z6298,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2710,Z7699,Z2710,Z2710⟩,Z3759⟩,⟨⟨(R u68 Z589 68),(R Z5220 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u106 Z1752 106),(R Z6760 u110 110),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2892,(R Z3986 u78 78)⟩,⟨⟨(R u4 Z982 4),(R (R Z5460 u91 91) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2081 u103 103),(R (R (R Z7033 u64 64) u110 110) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R Z3074 u64 64),(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4785 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1212,Z5863,Z1212,Z1212⟩,⟨Z2576,Z7459,Z2576,Z2576⟩,Z3542⟩,⟨⟨(R u68 Z367 68),(R Z4903 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u94 (R u77 Z1476 77) 94),(R (R Z6398 u64 64) u128 128),(R u94 (R u77 Z1476 77) 94),(R u94 (R u77 Z1476 77) 94)⟩,⟨(R u117 Z2742 117),(R (R (R Z7793 u64 64) u110 110) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3797⟩,⟨⟨(R u15 Z722 15),Z5281,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1828 4),(R Z6870 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2922 57),(R Z4044 u78 78)⟩,⟨⟨Z1018,(R Z5498 u91 91),Z1018,Z1018⟩,⟨Z2204,(R (R Z7117 u64 64) u128 128),Z2204,Z2204⟩,(R u57 (R u53 Z3116 53) 57),(R Z4544 u103 103)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4809 u78 78) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1279 121),Z6002,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2635,(R (R Z7511 u64 64) u128 128),Z2635,Z2635⟩,Z3589⟩,⟨⟨Z440,(R Z5101 u91 91),Z440,Z440⟩,⟨Z1564,Z6510,Z1564,Z1564⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7842 u64 64) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3858⟩,⟨⟨(R u65 Z840 65),(R Z5321 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1864 68),Z6910,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2953 57),Z4220⟩,⟨⟨Z1088,Z5570,Z1088,Z1088⟩,⟨Z2252,(R Z7198 u110 110),Z2252,Z2252⟩,(R u111 Z3257 111),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4730,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1137,(R Z5748 u103 103),Z1137,Z1137⟩,⟨(R (R (R Z2370 u38 38) u42 42) u45 45),(R (R Z7264 u64 64) u128 128),(R (R (R Z2370 u38 38) u42 42) u45 45),(R (R (R Z2370 u38 38) u42 42) u45 45)⟩,Z3413⟩,⟨⟨(R Z251 u38 38),(R (R Z4858 u78 78) u103 103),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1346,(R Z6154 u110 110),Z1346,Z1346⟩,⟨Z2680,(R (R Z7632 u64 64) u128 128),Z2680,Z2680⟩,Z3719⟩,⟨⟨(R u4 Z557 4),Z5201,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z6713,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,(R u117 Z2845 117),Z3886⟩,⟨⟨Z950,Z5415,Z950,Z950⟩,⟨Z2040,(R (R Z6981 u64 64) u128 128),Z2040,Z2040⟩,(R u57 Z3014 57),Z4310⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4769 u78 78) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1178,Z5846,Z1178,Z1178⟩,⟨(R u111 Z2487 111),Z7423,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3472⟩,⟨⟨(R u4 Z339 4),(R Z4891 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1433 96),Z6322,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2716,(R (R Z7717 u64 64) u128 128),Z2716,Z2716⟩,Z3763⟩,⟨⟨(R u109 (R u77 Z644 77) 109),Z5228,(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨Z1782,(R (R Z6792 u64 64) u128 128),Z1782,Z1782⟩,Z2901,(R Z3994 u78 78)⟩,⟨⟨(R u4 Z989 4),(R Z5479 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2177 106),Z7044,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3088,Z4402⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4793 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1224,Z5868,Z1224,Z1224⟩,⟨Z2598,Z7468,Z2598,Z2598⟩,Z3563⟩,⟨⟨(R u68 Z377 68),Z5072,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u77 Z1487 77),(R Z6434 u110 110),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2753,Z7806,Z2753,Z2753⟩,Z3823⟩,⟨⟨(R (R u15 (R Z731 u13 13) 15) u47 47),Z5295,(R (R u15 (R Z731 u13 13) 15) u47 47),(R (R u15 (R Z731 u13 13) 15) u47 47)⟩,⟨(R u4 Z1836 4),(R (R Z6883 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2930 121),(R Z4130 u91 91)⟩,⟨⟨(R u53 Z1038 53),(R Z5504 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2215 u47 47),Z7156,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3181 u30 30) u64 64),Z4596⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4815 u78 78) u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1291,(R (R Z6026 u64 64) u128 128),Z1291,Z1291⟩,⟨Z2649,(R (R Z7551 u64 64) u128 128),Z2649,Z2649⟩,Z3595⟩,⟨⟨(R u106 Z476 106),(R Z5142 u103 103),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1568,(R (R Z6597 u64 64) u128 128),Z1568,Z1568⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R (R Z7851 u64 64) u110 110) u128 128),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,Z3863⟩,⟨⟨Z859,Z5336,Z859,Z859⟩,⟨(R u102 Z1969 102),(R (R Z6916 u64 64) u128 128),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u121 (R u106 Z2975 106) 121),Z4242⟩,⟨⟨Z1103,Z5577,Z1103,Z1103⟩,⟨(R u106 Z2269 106),Z7218,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3333,Z4683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4753 u78 78) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1153,Z5799,Z1153,Z1153⟩,⟨(R u111 (R u109 Z2439 109) 111),(R (R Z7277 u64 64) u128 128),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3422⟩,⟨⟨(R Z275 u78 78),(R Z4872 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1358,Z6182,Z1358,Z1358⟩,⟨Z2694,(R Z7656 u110 110),Z2694,Z2694⟩,Z3726⟩,⟨⟨(R u4 Z566 4),Z5207,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u1 Z1663 1),(R Z6727 u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2866,Z3954⟩,⟨⟨(R Z967 u91 91),(R Z5425 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2056 u38 38),(R Z7005 u110 110),(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u121 Z3028 121),(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4777 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1182,Z5850,Z1182,Z1182⟩,⟨Z2507,(R (R Z7433 u64 64) u128 128),Z2507,Z2507⟩,Z3505⟩,⟨⟨(R u4 Z346 4),(R Z4895 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1439 96),Z6342,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u53 Z2724 53),(R Z7772 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3780⟩,⟨⟨Z665,Z5232,Z665,Z665⟩,⟨(R Z1813 u103 103),Z6820,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2908,(R Z4024 u78 78)⟩,⟨⟨(R u68 Z1004 68),(R Z5490 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),Z7070,(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,Z3098,Z4414⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4797 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1235,Z5954,Z1235,Z1235⟩,⟨Z2607,(R (R Z7478 u64 64) u128 128),Z2607,Z2607⟩,Z3574⟩,⟨⟨Z387,(R (R Z5091 u91 91) u103 103),Z387,Z387⟩,⟨(R u94 Z1531 94),Z6470,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u53 Z2758 53),Z7825,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3829⟩,⟨⟨(R u15 Z762 15),Z5302,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u68 Z1851 68),Z6892,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2938 121),Z4174⟩,⟨⟨(R u117 Z1058 117),(R Z5535 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2224,(R (R Z7166 u64 64) u128 128),Z2224,Z2224⟩,Z3211,Z4616⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4821 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1313 u30 30),Z6054,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2661,Z7567,Z2661,Z2661⟩,Z3633⟩,⟨⟨(R u15 Z512 15),Z5176,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u15 Z1572 15),(R Z6638 u110 110),(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u53 Z2809 53),Z3874⟩,⟨⟨Z908,Z5387,Z908,Z908⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z6940,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,(R u121 (R u106 Z2980 106) 121),(R Z4254 u91 91)⟩,⟨⟨Z1114,Z5582,Z1114,Z1114⟩,⟨Z2274,Z7229,Z2274,Z2274⟩,Z3351,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4761 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1158,Z5812,Z1158,Z1158⟩,⟨Z2467,(R Z7288 u110 110),Z2467,Z2467⟩,Z3460⟩,⟨⟨(R u15 Z301 15),(R Z4883 u78 78),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1367,(R Z6218 u110 110),Z1367,Z1367⟩,⟨Z2703,(R (R Z7677 u64 64) u128 128),Z2703,Z2703⟩,Z3745⟩,⟨⟨(R u68 Z581 68),(R Z5216 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6742,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R Z2881 u64 64),(R Z3981 u78 78)⟩,⟨⟨(R u4 Z973 4),(R Z5429 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z2071 102),Z7020,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R Z3050 u91 91),(R Z4356 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4781 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1203 u32 32),Z5857,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7443 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3536⟩,⟨⟨(R u4 Z353 4),(R Z4899 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1470 u13 13) u30 30),Z6374,(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨(R u53 Z2736 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3787⟩,⟨⟨(R (R Z676 u13 13) u30 30),(R Z5262 u103 103),(R (R Z676 u13 13) u30 30),(R (R Z676 u13 13) u30 30)⟩,⟨(R Z1817 u103 103),(R (R Z6838 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u57 Z2914 57),(R Z4036 u78 78)⟩,⟨⟨(R u68 Z1012 68),(R Z5494 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2189,(R (R Z7081 u64 64) u128 128),Z2189,Z2189⟩,Z3102,(R Z4536 u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4804 u78 78) u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1253 57),Z5974,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2611,(R (R (R Z7485 u64 64) u110 110) u128 128),Z2611,Z2611⟩,Z3579⟩,⟨⟨(R u65 Z421 65),(R Z5097 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R (R Z6489 u64 64) u128 128),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u117 Z2781 117),Z7835,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3835⟩,⟨⟨(R u96 Z803 96),Z5308,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1859 68),Z6902,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2947 57),Z4190⟩,⟨⟨(R u117 Z1065 117),Z5555,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2239 u105 105),Z7191,(R Z2239 u105 105),(R Z2239 u105 105)⟩,(R (R Z3235 u47 47) u64 64),Z4660⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R Z4825 u78 78),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R u94 Z1319 94),Z6082,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2666,Z7586,Z2666,Z2666⟩,Z3645⟩,⟨⟨(R Z543 u91 91),Z5181,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1588 96),(R Z6658 u110 110),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u53 Z2819 53),Z3878⟩,⟨⟨Z916,Z5403,Z916,Z916⟩,⟨Z1990,Z6957,Z1990,Z1990⟩,(R u57 Z3000 57),Z4291⟩,⟨⟨(R u94 Z1119 94),(R Z5721 u103 103),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u106 Z2280 106),Z7243,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3357,Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4718,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1132,(R Z5739 u103 103),Z1132,Z1132⟩,⟨Z2287,Z7260,Z2287,Z2287⟩,Z3376⟩,⟨⟨Z228,(R (R Z4855 u78 78) u103 103),Z228,Z228⟩,⟨Z1328,(R (R Z6099 u64 64) u128 128),Z1328,Z1328⟩,⟨Z2674,(R (R Z7617 u64 64) u128 128),Z2674,Z2674⟩,Z3692⟩,⟨⟨(R u4 Z551 4),Z5189,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z6694 u110 110),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,(R u117 Z2834 117),Z3883⟩,⟨⟨Z942,Z5412,Z942,Z942⟩,⟨Z2030,Z6973,Z2030,Z2030⟩,(R u57 Z3011 57),Z4304⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4766 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1173,Z5840,Z1173,Z1173⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7407 u110 110),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3467⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4888 u78 78),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1418,Z6302,Z1418,Z1418⟩,⟨Z2713,(R Z7701 u110 110),Z2713,Z2713⟩,Z3760⟩,⟨⟨(R u68 Z590 68),(R Z5221 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z6763 u64 64) u128 128),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2895,(R Z3987 u78 78)⟩,⟨⟨(R u4 Z984 4),(R Z5475 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u57 Z2097 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3075 u64 64),(R Z4378 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4788 u78 78) u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1213 96),Z5864,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2581,(R (R Z7460 u64 64) u128 128),Z2581,Z2581⟩,Z3546⟩,⟨⟨(R u68 Z371 68),(R Z5058 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u94 (R u77 Z1479 77) 94),Z6402,(R u94 (R u77 Z1479 77) 94),(R u94 (R u77 Z1479 77) 94)⟩,⟨(R u117 Z2745 117),(R (R Z7796 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3801⟩,⟨⟨(R (R u15 (R Z728 u13 13) 15) u47 47),Z5292,(R (R u15 (R Z728 u13 13) 15) u47 47),(R (R u15 (R Z728 u13 13) 15) u47 47)⟩,⟨(R u4 Z1831 4),(R (R Z6873 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2926 57),(R Z4048 u78 78)⟩,⟨⟨Z1023,(R Z5499 u91 91),Z1023,Z1023⟩,⟨Z2209,(R (R Z7127 u64 64) u128 128),Z2209,Z2209⟩,(R u57 (R u53 Z3123 53) 57),(R Z4546 u103 103)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4810 u78 78) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1280 121),Z6006,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2636,Z7520,Z2636,Z2636⟩,Z3591⟩,⟨⟨(R Z462 u42 42),Z5109,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u15 Z1565 15),(R Z6518 u110 110),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u117 Z2786 117),(R Z7844 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3859⟩,⟨⟨(R u65 Z845 65),(R Z5323 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1962 102),Z6911,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u57 Z2955 57),Z4234⟩,⟨⟨Z1092,Z5571,Z1092,Z1092⟩,⟨(R Z2264 u42 42),Z7200,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R (R Z3259 u125 125) u128 128),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1146,(R Z5749 u103 103),Z1146,Z1146⟩,⟨(R u111 (R u109 Z2428 109) 111),Z7273,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,Z3415⟩,⟨⟨(R Z254 u38 38),(R Z4869 u78 78),(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1347,Z6162,Z1347,Z1347⟩,⟨Z2681,(R Z7639 u110 110),Z2681,Z2681⟩,Z3721⟩,⟨⟨(R u4 Z560 4),Z5202,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6716,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,(R u117 Z2847 117),(R Z3914 u91 91)⟩,⟨⟨Z956,Z5416,Z956,Z956⟩,⟨(R Z2052 u38 38),Z6990,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u57 Z3015 57),(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4770 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1179,Z5847,Z1179,Z1179⟩,⟨(R u111 Z2489 111),Z7425,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3489⟩,⟨⟨(R u4 Z340 4),(R Z4892 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1435,Z6326,Z1435,Z1435⟩,⟨Z2717,(R (R Z7726 u64 64) u128 128),Z2717,Z2717⟩,Z3775⟩,⟨⟨(R u109 (R u77 Z645 77) 109),Z5229,(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨Z1790,Z6798,Z1790,Z1790⟩,Z2904,(R Z3996 u78 78)⟩,⟨⟨(R u4 Z990 4),(R Z5480 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2178 106),(R Z7049 u110 110),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3092,Z4404⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4794 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u96 Z1226 96),Z5869,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2599,(R (R Z7473 u64 64) u128 128),Z2599,Z2599⟩,Z3564⟩,⟨⟨(R u68 Z378 68),(R Z5073 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z6442,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u53 Z2754 53),Z7810,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3826⟩,⟨⟨Z758,Z5296,Z758,Z758⟩,⟨(R u4 Z1837 4),Z6884,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2932 121),Z4134⟩,⟨⟨(R u53 Z1043 53),(R Z5505 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u111 Z2220 111),(R (R Z7157 u64 64) u128 128),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R (R Z3182 u30 30) u64 64),Z4606⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4817 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1302,Z6034,Z1302,Z1302⟩,⟨Z2658,(R (R Z7556 u64 64) u128 128),Z2658,Z2658⟩,Z3596⟩,⟨⟨(R u106 Z482 106),Z5159,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u15 Z1569 15),(R (R Z6626 u64 64) u128 128),(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2806,Z3866⟩,⟨⟨Z864,Z5337,Z864,Z864⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z6934,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,(R u121 Z2976 121),Z4246⟩,⟨⟨(R u94 Z1107 94),Z5579,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u106 Z2270 106),Z7221,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3335,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4754 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1154,Z5803,Z1154,Z1154⟩,⟨(R u111 (R (R Z2452 u79 79) u103 103) 111),(R (R Z7282 u64 64) u128 128),(R u111 (R (R Z2452 u79 79) u103 103) 111),(R u111 (R (R Z2452 u79 79) u103 103) 111)⟩,Z3427⟩,⟨⟨Z281,(R Z4873 u78 78),Z281,Z281⟩,⟨Z1363,Z6206,Z1363,Z1363⟩,⟨Z2697,(R (R Z7659 u64 64) u128 128),Z2697,Z2697⟩,Z3727⟩,⟨⟨(R u68 Z574 68),(R Z5208 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1689 65),(R (R Z6730 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2872,Z3958⟩,⟨⟨(R Z968 u91 91),(R Z5426 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u102 Z2067 102),Z7007,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u121 Z3036 121),(R Z4353 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4778 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1186,Z5851,Z1186,Z1186⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7437,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3530⟩,⟨⟨(R u4 Z347 4),(R Z4896 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1444 u91 91),(R (R Z6346 u64 64) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u53 Z2725 53),(R (R Z7781 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3782⟩,⟨⟨Z667,Z5233,Z667,Z667⟩,⟨(R Z1814 u103 103),Z6823,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2909 u128 128),(R Z4026 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R Z5491 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),Z7071,(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,(R Z3099 u128 128),(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4798 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1239 57),Z5958,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2608,Z7481,Z2608,Z2608⟩,Z3575⟩,⟨⟨(R u1 Z389 1),(R Z5093 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1533 94),(R Z6478 u110 110),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u53 Z2760 53),(R (R Z7826 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3830⟩,⟨⟨(R u15 Z765 15),Z5303,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1853 68),(R Z6897 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2943 121),Z4178⟩,⟨⟨(R u117 Z1059 117),(R Z5537 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u111 Z2233 111),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R (R Z3232 u47 47) u64 64),Z4618⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4822 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u94 Z1315 94),Z6058,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2662,Z7576,Z2662,Z2662⟩,Z3635⟩,⟨⟨Z517,Z5178,Z517,Z517⟩,⟨(R u15 Z1573 15),Z6646,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2810 53),Z3875⟩,⟨⟨Z911,Z5399,Z911,Z911⟩,⟨Z1978,(R Z6942 u110 110),Z1978,Z1978⟩,(R u121 Z2981 121),Z4258⟩,⟨⟨Z1115,Z5583,Z1115,Z1115⟩,⟨Z2276,(R (R Z7237 u64 64) u128 128),Z2276,Z2276⟩,Z3352,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4762 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,Z5813,Z1161,Z1161⟩,⟨Z2469,(R (R (R Z7289 u64 64) u110 110) u128 128),Z2469,Z2469⟩,Z3462⟩,⟨⟨Z304,(R Z4884 u78 78),Z304,Z304⟩,⟨Z1394,Z6226,Z1394,Z1394⟩,⟨Z2706,(R (R Z7681 u64 64) u128 128),Z2706,Z2706⟩,Z3746⟩,⟨⟨(R u68 Z583 68),(R Z5217 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z6747 u64 64) u128 128),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,Z2882,(R Z3982 u78 78)⟩,⟨⟨(R u4 Z976 4),(R Z5430 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z2072 102),(R (R Z7021 u64 64) u128 128),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3052,(R Z4361 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4782 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1207 u32 32),Z5858,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7455,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3538⟩,⟨⟨(R u68 Z361 68),(R Z4900 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1471 u13 13) u30 30),Z6378,(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨(R u117 Z2737 117),(R Z7787 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3789⟩,⟨⟨(R u15 Z710 15),(R Z5263 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1822 4),(R (R Z6855 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2917 57),(R Z4038 u78 78)⟩,⟨⟨(R u68 Z1013 68),(R Z5495 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2191,(R (R Z7094 u64 64) u128 128),Z2191,Z2191⟩,(R Z3103 u128 128),(R Z4538 u103 103)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4806 u78 78) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1268 121),Z5978,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2613,(R (R Z7488 u64 64) u128 128),Z2613,Z2613⟩,Z3582⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z5098 u91 91),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u94 Z1544 94),(R (R Z6490 u64 64) u128 128),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z7836 u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3837⟩,⟨⟨(R u96 Z804 96),Z5309,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1860 68),Z6904,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2948 57),(R Z4194 u91 91)⟩,⟨⟨(R u117 Z1067 117),Z5567,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2242,Z7193,Z2242,Z2242⟩,(R Z3237 u47 47),Z4662⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4850 u78 78) u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u94 Z1320 94),(R Z6086 u110 110),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2667,(R (R Z7587 u64 64) u128 128),Z2667,Z2667⟩,Z3683⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5182,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1594,Z6666,Z1594,Z1594⟩,(R u53 Z2820 53),Z3879⟩,⟨⟨Z917,Z5404,Z917,Z917⟩,⟨(R Z1998 u47 47),(R (R Z6958 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z3001 57),Z4294⟩,⟨⟨(R u94 Z1120 94),(R Z5732 u103 103),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u106 Z2281 106),(R (R Z7247 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3359,Z4708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23602 ok23602)
