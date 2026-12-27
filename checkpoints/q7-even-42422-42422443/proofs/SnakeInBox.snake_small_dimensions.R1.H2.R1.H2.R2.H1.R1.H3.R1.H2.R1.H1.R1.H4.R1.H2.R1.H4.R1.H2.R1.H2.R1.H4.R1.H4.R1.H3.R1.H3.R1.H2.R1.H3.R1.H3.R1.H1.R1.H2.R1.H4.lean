import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s29823 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 90117) (lf 90117)) (node (lf 7046897705) (lf 9371783753541599313964) (lf 7046897705) (lf 7046897705)) (node (lf 6241787973) (lf 675618016075104270) (lf 6241787973) (lf 6241787973)) (node (lf 1957999) (lf 15570108448) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 810742494416699399) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 9371927869829187059758) (lf 97318524510351) (lf 97318524510351)) (node (lf 103367511432038389123694614) (lf 999876089398689804) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131109) (lf 14496268376) (lf 8121131109) (lf 8121131109))) (node (node (lf 12147957909) (lf 102258474139655) (lf 12147957909) (lf 12147957909)) (node (lf 1098979476296319124) (lf 1116994970222805046) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825364418639) (lf 972855591012335630) (lf 69825364418639) (lf 69825364418639)) (lf 14020088513050138345532)) (node (node (lf 6375563287) (lf 1080990363466727526) (lf 6375563287) (lf 6375563287)) (node (lf 12819308721) (lf 1135024762163740750) (lf 12819308721) (lf 12819308721)) (node (lf 66528037642313) (lf 936831192039817238) (lf 66528037642313) (lf 66528037642313)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3539303) (lf 1335443) (lf 1335443)) (node (lf 3154468875) (lf 8855464070661142249516) (lf 3154468875) (lf 3154468875)) (node (lf 1712209) (lf 16845586458) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 118758396592166) (lf 17114718383) (lf 17114718383))) (node (node (lf 3154255887) (lf 1080958476085460997) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 1135006070465806388) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 6493929531958414721038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523817079)) (node (node (lf 1253401) (lf 139647037456438) (lf 1253401) (lf 1253401)) (node (lf 66524279136281) (lf 1117012562409111606) (lf 66524279136281) (lf 66524279136281)) (node (lf 827491) (lf 122055723565076) (lf 827491) (lf 827491)) (lf 1148555360443547838)) (node (node (lf 11476967587) (lf 1144046255808168048) (lf 11476967587) (lf 11476967587)) (node (lf 11953940559313576148996) (lf 9298140915524447191126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9150666052579048063176) (lf 90170288537626) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473717))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 33538124898341) (lf 8412526041208705155118) (lf 33538124898341) (lf 33538124898341)) (node (lf 1794259) (lf 12348842040) (lf 1794259) (lf 1794259)) (node (lf 8892402629997261095088) (lf 122058139484216) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435957261) (lf 1035923578652311557) (lf 5435957261) (lf 5435957261)) (node (lf 11879686313) (lf 1135006070466002996) (lf 11879686313) (lf 11879686313)) (node (lf 136903762043033) (lf 747675606019473422) (lf 136903762043033) (lf 136903762043033)) (lf 1144050661371723990)) (node (node (lf 14564139161) (lf 1144016568994218042) (lf 14564139161) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 981886979388588090) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 134705812644005) (lf 936831191234117654) (lf 134705812644005) (lf 134705812644005)) (lf 3178761)) (node (node (lf 125905692598437) (lf 9150368781461153497132) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575462789254) (lf 9371981937213971415130) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 109412288176133264657432618) (lf 91265639432224) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3506491))) (node (node (node (lf 1253511) (lf 3473789) (lf 1253511) (lf 1253511)) (node (lf 792728653582860428) (lf 8043618181331607306286) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098997070428668052) (lf 15571116136) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023669) (lf 7969930296323065118788) (lf 2023669) (lf 2023669))) (node (node (lf 5570224147) (lf 981883680853491719) (lf 5570224147) (lf 5570224147)) (node (lf 12550824083) (lf 9371972909123995729972) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825607806998102042) (lf 855761998687207438) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1121531563521933528)) (node (node (lf 1261716) (lf 1035947767908483077) (lf 1261716) (lf 1261716)) (node (lf 1564735) (lf 9371927876426256826426) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 82469546590230) (lf 131407143297191) (lf 131407143297191)) (lf 3211543)) (node (node (lf 127005338427555) (lf 963864884029079596) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 9372081023002843512934) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 12751192096) (lf 7584194661) (lf 7584194661)) (lf 3408207)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 1116987273641574444) (lf 15637749927) (lf 15637749927)) (node (lf 12249124504285802479684) (lf 15234875406) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7584210991) (lf 11006345252) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403045515) (lf 94567060127788) (lf 10403045515) (lf 10403045515)) (node (lf 131404458762415) (lf 9298239972726016966702) (lf 131404458762415) (lf 131404458762415)) (node (lf 122610110881943) (lf 91268860657676) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 127558247841886) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 119855827861558) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 119852807864374) (lf 31339772796967) (lf 31339772796967)) (node (lf 14967070935) (lf 8560289127390813863950) (lf 14967070935) (lf 14967070935)) (lf 16980590828)) (node (node (lf 6375530511) (lf 1135033558995271782) (lf 6375530511) (lf 6375530511)) (node (lf 12752191664) (lf 1144034160575987790) (lf 12752191664) (lf 12752191664)) (node (lf 132506789404901) (lf 10067083286) (lf 132506789404901) (lf 132506789404901)) (lf 3408175))) (node (node (node (lf 106501) (lf 3391851) (lf 106501) (lf 106501)) (node (lf 11611234467) (lf 9298194935630231552044) (lf 11611234467) (lf 11611234467)) (node (lf 7583965201) (lf 1007648) (lf 7583965201) (lf 7583965201)) (node (lf 13577312605488510992464) (lf 891809489417191472) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81605370723237347941498886) (lf 1135001672419213317) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695672337) (lf 8043618184630142189620) (lf 62125695672337) (lf 62125695672337)) (node (lf 1549287205854838808) (lf 7674521152677973508110) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 8523800679)) (node (node (lf 5972893719) (lf 1026922978682372154) (lf 5972893719) (lf 5972893719)) (node (lf 12416622761) (lf 1080989262411497526) (lf 12416622761) (lf 12416622761)) (node (lf 1892579) (lf 7231817313704694988822) (lf 1892579) (lf 1892579)) (lf 3195139)) (node (node (lf 8338730055520019054755) (lf 1144050653250650119) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 9150666042126304673878) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 855768595756974106) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424567))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 9371756733043346669614) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134467) (lf 936853182742134846) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 13288128572) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 1135002771930857477) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833297) (lf 9150548929844295155764) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885001) (lf 936826793187606542) (lf 16711885001) (lf 16711885001)) (lf 66528305946681)) (node (node (lf 6107127819) (lf 126450682937349) (lf 6107127819) (lf 6107127819)) (node (lf 1126004372998078634) (lf 1135009369000886330) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9003056068993060733092) (lf 1044917583901622294) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293449)) (node (node (lf 8412526037914533249156) (lf 6862999537914772619308) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 9298276025712291807322) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 855780690384781344) (lf 1941707) (lf 1941707)) (lf 3309885))) (node (node (node (lf 1646725) (lf 3383707) (lf 1646725) (lf 1646725)) (node (lf 1062944631225090188) (lf 9150422825756193669166) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106587207) (lf 7010402336126691033100) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023651) (lf 13154091076) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 1035926877187244037) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 9150666023434607001652) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126021967331868826) (lf 7674701296663068655630) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1121530463204868280)) (node (node (lf 2214813719) (lf 1117012563415990362) (lf 2214813719) (lf 2214813719)) (node (lf 4228341807) (lf 9371972912422530613306) (lf 4228341807) (lf 4228341807)) (node (lf 8781695141208057757862) (lf 7674701301061115166742) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490079)) (node (node (lf 1035923583082487942) (lf 1080958476085542956) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564335817) (lf 9372081032898448162936) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 1044942872669356064) (lf 8389501029) (lf 8389501029)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 9150548925446248644652) (lf 12416589993) (lf 12416589993)) (node (lf 44535523106831) (lf 124804502355988) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 127554355527716) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624369291) (lf 981879285692973100) (lf 13624369291) (lf 13624369291)) (node (lf 105015105872015) (lf 9372080992216517935150) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609976533143) (lf 9395732492) (lf 122609976533143) (lf 122609976533143)) (lf 16712114357)) (node (node (lf 5838659603) (lf 131948911968261) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123407855638) (lf 138546787237942) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139652943790294) (lf 9932374036) (lf 139652943790294) (lf 139652943790294)) (lf 14093884496544902529086)) (node (node (lf 10551960982613844475918) (lf 1117024657037197319) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 5570601027) (lf 1135033558256894030) (lf 5570601027) (lf 5570601027)) (node (lf 132506789404841) (lf 855768595756744730) (lf 132506789404841) (lf 132506789404841)) (lf 3522863))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 9298276000423524368428) (lf 12550791339) (lf 12550791339)) (node (lf 131955422724240) (lf 15235055652) (lf 131955422724240) (lf 131955422724240)) (node (lf 132507192074417) (lf 118759067680816) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 95667109314694) (lf 1144008871808172039) (lf 95667109314694) (lf 95667109314694)) (node (lf 11216124826914660876304) (lf 9150422829054728552500) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1549304248486395928) (lf 82472901722126) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 7986798647)) (node (node (lf 3825475609) (lf 1035930177937129530) (lf 3825475609) (lf 3825475609)) (node (lf 16711622809) (lf 1080990361923141686) (lf 16711622809) (lf 16711622809)) (node (lf 57731139018789) (lf 8559982887014198624278) (lf 57731139018789) (lf 57731139018789)) (lf 3318163)) (node (node (lf 88253503491431971867082756) (lf 1144052852877934716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 9372062999808240975958) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 114359544709146) (lf 893003) (lf 893003)) (lf 3211577))) (node (node (node (lf 204817) (lf 3473785) (lf 204817) (lf 204817)) (node (lf 90673421184014633310388236) (lf 981880382318624814) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564352197) (lf 13288366150) (lf 14564352197) (lf 14564352197)) (node (lf 1007735) (lf 14898937916) (lf 1007735) (lf 1007735))) (node (node (lf 14026940557) (lf 98965106638900) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 8855419039062914973748) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 9529720846) (lf 1794139) (lf 1794139)) (lf 13872496543863466033208)) (node (node (lf 12550627467) (lf 136347495546887) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 8855401027962940342330) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798918) (lf 6494001593950499291158) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162383)) (node (node (lf 30239724216359) (lf 8412526040109193527340) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286981) (lf 9150666049822886068324) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 12348489760) (lf 1958091) (lf 1958091)) (lf 3195205))) (node (node (node (lf 1384601) (lf 3506559) (lf 1384601) (lf 1384601)) (node (lf 26941189316623) (lf 1080959575597367342) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426915254343) (lf 7010438364923710062604) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056403) (lf 118760544075846) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 1116991672560844852) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 9372062981116543303732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369947) (lf 7305793436785970806798) (lf 8389369947) (lf 8389369947)) (lf 1007675)) (node (node (lf 2214780943) (lf 1035953267547095140) (lf 2214780943) (lf 2214780943)) (node (lf 69823216672815) (lf 9150666026733141884986) (lf 69823216672815) (lf 69823216672815)) (node (lf 62129454243941) (lf 104463671476246) (lf 62129454243941) (lf 62129454243941)) (lf 3244321)) (node (node (lf 3288670247) (lf 837764093925867564) (lf 3288670247) (lf 3288670247)) (node (lf 647243) (lf 1022407284762116108) (lf 647243) (lf 647243)) (node (lf 8389500973) (lf 114355383959584) (lf 8389500973) (lf 8389500973)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3408231) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 9150566939844758159404) (lf 3154485291) (lf 3154485291)) (node (lf 100949364581849158054887438) (lf 124804636835862) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114734831) (lf 7674701309857208188966) (lf 17114734831) (lf 17114734831))) (node (node (lf 11610988683) (lf 1026915279751708679) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715651750) (lf 1026919677798301748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8191327264458147414166) (lf 9395994636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2007269)) (node (node (lf 963853893275631750) (lf 136348502523958) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 1135024762163740726) (lf 1515577) (lf 1515577)) (node (lf 1818840) (lf 9932603412) (lf 1818840) (lf 1818840)) (lf 140204310257855)) (node (node (lf 2617548835) (lf 1135039055815114759) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1135043453861691470) (lf 13624729795) (lf 13624729795)) (node (lf 132506789388457) (lf 84668569616410) (lf 132506789388457) (lf 132506789388457)) (lf 3309873))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 6862999539014284247086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839151123) (lf 16845684774) (lf 5839151123) (lf 5839151123)) (node (lf 132507057660081) (lf 12348522552) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473615) (lf 95666571952174) (lf 3288473615) (lf 3288473615)) (node (lf 132503030849705) (lf 981883680853704756) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564384969) (lf 7305604285601620901902) (lf 14564384969) (lf 14564384969)) (lf 16712130775)) (node (node (lf 12416393367) (lf 1135009369000722439) (lf 12416393367) (lf 12416393367)) (node (lf 33539064422427) (lf 1144046255204073526) (lf 33539064422427) (lf 33539064422427)) (node (lf 134706081112293) (lf 82467398877206) (lf 134706081112293) (lf 134706081112293)) (lf 3482023)) (node (node (lf 99517413499043) (lf 783720898397323308) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 9298185953719744233562) (lf 127008023044291) (lf 127008023044291)) (node (lf 909355) (lf 127553684439066) (lf 909355) (lf 909355)) (lf 3359035))) (node (node (node (lf 598041) (lf 3375485) (lf 598041) (lf 598041)) (node (lf 95119232770189) (lf 1135002771930923054) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443285653) (lf 124809468690524) (lf 16443285653) (lf 16443285653)) (node (lf 811091) (lf 114361960628286) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 98961281417223) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 8486529193584326639668) (lf 12550840499) (lf 12550840499)) (node (lf 104576584825608357357961290) (lf 7305658328797149446158) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 136905775456473)) (node (node (lf 981886983751221386) (lf 1035945568885194757) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570810925) (lf 8486484160886587736122) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407277777063) (lf 792716003963699222) (lf 131407277777063) (lf 131407277777063)) (lf 3227925)) (node (node (lf 88859811084653856798556166) (lf 9297969755648862617644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 9150666050922397696102) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 936853181466918944) (lf 2056363) (lf 2056363)) (lf 3375437))) (node (node (node (lf 1138699) (lf 119855827861509) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 9298122879135705120814) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426780905495) (lf 84671790792716) (lf 65426780905495) (lf 65426780905495)) (node (lf 1728691) (lf 8560262142076933308496) (lf 1728691) (lf 1728691))) (node (node (lf 10182836929063844724740) (lf 1135006070465789959) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 981886979388424246) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087639) (lf 8191246159524894654478) (lf 6376087639) (lf 6376087639)) (lf 2056379)) (node (node (lf 6375612431) (lf 1117018060974129252) (lf 6375612431) (lf 6375612431)) (node (lf 17114325179) (lf 9372062984415078187066) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642341) (lf 891795195766030358) (lf 66528037642341) (lf 66528037642341)) (lf 3227941)) (node (node (lf 3825541157) (lf 8486340038001930223660) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 1022425976460066828) (lf 14698504387) (lf 14698504387)) (node (lf 16175177901) (lf 127550328897568) (lf 16175177901) (lf 16175177901)) (lf 3293529))))) (node (node (node (node (node (lf 155655) (lf 3473755) (lf 155655) (lf 155655)) (node (lf 11342766245) (lf 963864884029276204) (lf 11342766245) (lf 11342766245)) (node (lf 5436383245) (lf 1022413881966198798) (lf 5436383245) (lf 5436383245)) (node (lf 7584211047) (lf 91270471270436) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 810742499986800684) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 9298185929530488422446) (lf 105015240155303) (lf 105015240155303)) (node (lf 122610110882003) (lf 9395503116) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131061) (lf 122060286967896) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253525) (lf 102263641554998) (lf 1253525) (lf 1253525)) (node (lf 9002839869819446395028) (lf 1135009369000722486) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376054863) (lf 118756785979406) (lf 6376054863) (lf 6376054863)) (lf 114852565098911132447113276)) (node (node (lf 4228079631) (lf 1117019159478976517) (lf 4228079631) (lf 4228079631)) (node (lf 12752191664) (lf 1080983764853276750) (lf 12752191664) (lf 12752191664)) (node (lf 66528037642281) (lf 114359276273686) (lf 66528037642281) (lf 66528037642281)) (lf 3326247))) (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 3959775267) (lf 9150611975841031946284) (lf 3959775267) (lf 3959775267)) (node (lf 7583965263) (lf 96763667415072) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788341934) (lf 122056931524646) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5301739535) (lf 1080958476085460999) (lf 5301739535) (lf 5301739535)) (node (lf 1450033) (lf 1144013269854765108) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 7010438366023221690382) (lf 1777753) (lf 1777753)) (lf 8121147495)) (node (node (lf 1677910037) (lf 102263641718842) (lf 1677910037) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 1135026961187029046) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 843875) (lf 127553281785876) (lf 843875) (lf 843875)) (lf 1148555359906676926)) (node (node (lf 12013838499) (lf 1135043453861691397) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 9371927891819419615318) (lf 15369543875) (lf 15369543875)) (node (lf 9150666052579048063144) (lf 91269800181786) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522869))) (node (node (node (lf 1171591) (lf 3424627) (lf 1171591) (lf 1171591)) (node (lf 33538124898317) (lf 8855247898978539700270) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728707) (lf 16845832248) (lf 1728707) (lf 1728707)) (node (lf 1085498367919390896) (lf 127555697705016) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288604689) (lf 1035923580867362862) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833321) (lf 1144013269854961716) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777865) (lf 792711602964267022) (lf 1777865) (lf 1777865)) (lf 2039929)) (node (node (lf 972878684850667668) (lf 117656804573262) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 94905178124557991190806554) (lf 1035930175722340410) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 128108474179749) (lf 972859988789952534) (lf 128108474179749) (lf 128108474179749)) (lf 3211529)) (node (node (lf 125906229502117) (lf 9297942734051098345516) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 9150666044325327929434) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958125) (lf 1044926379994693664) (lf 1958125) (lf 1958125)) (lf 3522875))) (node (node (node (lf 1384583) (lf 3506557) (lf 1384583) (lf 1384583)) (node (lf 1062946280693907620) (lf 8412553062806469427246) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 134154513055892) (lf 5534662810227242549260) (lf 134154513055892) (lf 134154513055892)) (node (lf 2007267) (lf 8560226106682844512324) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 981883683873701940) (lf 10134659219) (lf 10134659219)) (node (lf 837768498751226002) (lf 8855473082258443518004) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610245066907) (lf 9529950222) (lf 122610245066907) (lf 122610245066907)) (lf 1121531563521933496)) (node (node (lf 1261708) (lf 1035947770123173978) (lf 1261708) (lf 1261708)) (node (lf 34638576148527) (lf 8855464078357723643962) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805189808295) (lf 10066821142) (lf 135805189808295) (lf 135805189808295)) (lf 3227927)) (node (node (lf 783718705347707014) (lf 981879282806997036) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399365) (lf 9298276037806919712880) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 891820483057057824) (lf 8389533805) (lf 8389533805)) (lf 3440975)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 1135001672419491884) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688330010636) (lf 16845488142) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 8523735143) (lf 108862657576996) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476787339) (lf 837764097751072812) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 9372026949020989390894) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441649815) (lf 7674638245168773726220) (lf 119311441649815) (lf 119311441649815)) (lf 16980582645)) (node (node (lf 3691192343) (lf 125353386082358) (lf 3691192343) (lf 3691192343)) (node (lf 31339772698647) (lf 125351037091894) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114587355) (lf 122055320911886) (lf 17114587355) (lf 17114587355)) (lf 139105000128748)) (node (node (lf 6375858191) (lf 1144040757645852677) (lf 6375858191) (lf 6375858191)) (node (lf 1507504) (lf 1135032458745249870) (lf 1507504) (lf 1507504)) (node (lf 136904835916005) (lf 8560289131788860375062) (lf 136904835916005) (lf 136904835916005)) (lf 3440943))) (node (node (node (lf 172037) (lf 3441003) (lf 172037) (lf 172037)) (node (lf 12550774955) (lf 9150666019036560490540) (lf 12550774955) (lf 12550774955)) (node (lf 12396716465226540187664) (lf 2056224) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13577312605488510992432) (lf 108863462883376) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 783705509597364358) (lf 1135001672419213319) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11215841098488869093392) (lf 8412553066105004310580) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1549304248486510616) (lf 675618015605342222) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 8523800663)) (node (node (lf 2214797333) (lf 1035930175722176517) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 1117018059967332406) (lf 12416622745) (lf 12416622745)) (node (lf 1859779) (lf 7305604289999667413014) (lf 1859779) (lf 1859779)) (lf 3227907)) (node (node (lf 1351717) (lf 1144050653854679160) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 9298239994716249522262) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052578913616040) (lf 10335256602) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473719))) (node (node (node (lf 204807) (lf 3408249) (lf 204807) (lf 204807)) (node (lf 33538124849165) (lf 837765192095285294) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134419) (lf 16845881406) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 13959299132) (lf 958563) (lf 958563))) (node (node (lf 11879456911) (lf 1135002771930857479) (lf 11879456911) (lf 11879456911)) (node (lf 16174686377) (lf 9298122882434240004148) (lf 16174686377) (lf 16174686377)) (node (lf 16711884953) (lf 78071499849742) (lf 16711884953) (lf 16711884953)) (lf 66527500640313)) (node (node (lf 6107389979) (lf 126452897726542) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998078618) (lf 1144016568389845050) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9003074083391570215076) (lf 10066591766) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195149)) (node (node (lf 8412526040113556504708) (lf 810742496161595436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 9372063002007264231514) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 936845484885409824) (lf 1941675) (lf 1941675)) (lf 3350935))) (node (node (node (lf 1253521) (lf 3408255) (lf 1253521) (lf 1253521)) (node (lf 1062946280693858444) (lf 9297996778346138517550) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106587159) (lf 8190993956846249820172) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023635) (lf 122058944790596) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 1035926879402246196) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 9298239976024551850036) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126021967331803290) (lf 855762000700489742) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1024123)) (node (node (lf 2214813711) (lf 1135026961925505114) (lf 2214813711) (lf 2214813711)) (node (lf 69823216705583) (lf 9150620990736868098106) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076843046387410583718) (lf 7969849206241004863510) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522847)) (node (node (lf 1035923583015338118) (lf 1116987273641377836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 1022395190134030348) (lf 15638077641) (lf 15638077641)) (node (lf 893029) (lf 108857825738784) (lf 893029) (lf 893029)) (lf 3408215)))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 9298122878036193493036) (lf 15637815465) (lf 15637815465)) (node (lf 43435743043599) (lf 82470016122902) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735087) (lf 101166210285606) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 981879282806915079) (lf 1155085) (lf 1155085)) (node (lf 131404458746023) (lf 837768490630168628) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804653068439) (lf 107761535320076) (lf 135804653068439) (lf 135804653068439)) (lf 16980549861)) (node (node (lf 5838921751) (lf 131950321729590) (lf 5838921751) (lf 5838921751)) (node (lf 93696104703966975552176150) (lf 1026938369496236086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14967054545) (lf 90169885884436) (lf 14967054545) (lf 14967054545)) (lf 14093884496544902398014)) (node (node (lf 10551960982613441822734) (lf 1117024658043895920) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 5570617411) (lf 1117024657037197390) (lf 5570617411) (lf 5570617411)) (node (lf 136904835915977) (lf 882790193923620890) (lf 136904835915977) (lf 136904835915977)) (lf 3211569))) (node (node (node (lf 1220741) (lf 3375473) (lf 1220741) (lf 1220741)) (node (lf 11745452171) (lf 9372062976718496792620) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 891803993939427366) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 999895880608481328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187857) (lf 810743599498428462) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 9297996781644673400884) (lf 11879702701) (lf 11879702701)) (node (lf 1777879) (lf 693632410088325134) (lf 1777879) (lf 1777879)) (lf 7986667575)) (node (node (lf 5972959257) (lf 1080966174210916410) (lf 5972959257) (lf 5972959257)) (node (lf 1116994424494424216) (lf 1135033558256894006) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 107598678076773038304280644) (lf 84672461881366) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326211)) (node (node (lf 88255274378863047984037892) (lf 6641611587432091074604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 9372081014206750490710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 10335518746) (lf 892971) (lf 892971)) (lf 3227961))) (node (node (node (lf 335889) (lf 3539321) (lf 335889) (lf 335889)) (node (lf 90673421238057828838834188) (lf 1026916379263418414) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16443449541) (lf 15235334214) (lf 16443449541) (lf 16443449541)) (node (lf 974947) (lf 15570108476) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 837768490630152197) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 9150566944242804670516) (lf 3691421747) (lf 3691421747)) (node (lf 51133398278219) (lf 6789140487533087719438) (lf 51133398278219) (lf 51133398278219)) (lf 113643491687329514818043960)) (node (node (lf 14698111115) (lf 136348502523982) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 9150548933142830039098) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563847118798886) (lf 7010510428015306260502) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244303)) (node (node (lf 56628003282983) (lf 8486313016404165951532) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028805) (lf 9298240002412830916708) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 104457765879840) (lf 1958059) (lf 1958059)) (lf 3260741))) (node (node (node (lf 1646745) (lf 3539327) (lf 1646745) (lf 1646745)) (node (lf 25841409253391) (lf 1116988373153202222) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106488855) (lf 675616916093714444) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 13288308806) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 1116991671687872519) (lf 14161240211) (lf 14161240211)) (node (lf 93091568007182266614972436) (lf 9372080995515052818484) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1826911) (lf 8191237152325639897102) (lf 1826911) (lf 1826911)) (lf 2072827)) (node (node (lf 4228128791) (lf 1035953267681312868) (lf 4228128791) (lf 4228128791)) (node (lf 8523341879) (lf 9298239979323086733370) (lf 8523341879) (lf 8523341879)) (node (lf 66527500755045) (lf 8191237156723686408214) (lf 66527500755045) (lf 66527500755045)) (lf 3277089)) (node (node (lf 3825541159) (lf 7896044227642150830124) (lf 3825541159) (lf 3825541159)) (node (lf 745547) (lf 1022408384273760268) (lf 745547) (lf 745547)) (node (lf 892973) (lf 13959299104) (lf 892973) (lf 892973)) (lf 3211609)))) (node (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (node (lf 3959791659) (lf 9298140892434703007788) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929465358) (lf 10067140630) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 104464745218086) (lf 16175194287) (lf 16175194287))) (node (node (lf 11611021453) (lf 1026915282100977708) (lf 11611021453) (lf 11611021453)) (node (lf 8781442908838841073806) (lf 1035926877187260468) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061571222) (lf 5534689832924518449166) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16443547829)) (node (node (lf 963853893275631750) (lf 138546787041285) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772813337) (lf 1144031961552699446) (lf 31339772813337) (lf 31339772813337)) (node (lf 1818832) (lf 104463537258516) (lf 1818832) (lf 1818832)) (lf 140203773386943)) (node (node (lf 2886000675) (lf 1135039056553410672) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 1144052852273938510) (lf 14161600707) (lf 14161600707)) (node (lf 136904835899593) (lf 999883785980084250) (lf 136904835899593) (lf 136904835899593)) (lf 3375413))) (node (node (node (lf 122887) (lf 3482023) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 810743595673223214) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 15235153968) (lf 6107586627) (lf 6107586627)) (node (lf 132506789224625) (lf 108863999754296) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957263) (lf 963865986829303854) (lf 5435957263) (lf 5435957263)) (node (lf 11879702673) (lf 1026919677798498356) (lf 11879702673) (lf 11879702673)) (node (lf 16711885015) (lf 7674539167076483022862) (lf 16711885015) (lf 16711885015)) (lf 17114783975)) (node (node (lf 14563877015) (lf 1135009369739460666) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 1135043453861691446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 130307766132933) (lf 855766396733489174) (lf 130307766132933) (lf 130307766132933)) (lf 3514795)) (node (node (lf 125905692565667) (lf 7895990184446622285868) (lf 125905692565667) (lf 125905692565667)) (node (lf 963880284776317062) (lf 9371972930014716657754) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 811083) (lf 828752495148040224) (lf 811083) (lf 811083)) (lf 3391803))) (node (node (node (lf 598057) (lf 3391869) (lf 598057) (lf 598057)) (node (lf 97318390243469) (lf 1144009971319881774) (lf 97318390243469) (lf 97318390243469)) (node (lf 134154915823812) (lf 127558583386204) (lf 134154915823812) (lf 134154915823812)) (node (lf 811059) (lf 118760007204926) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 98965106835508) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 8855464075059188760628) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825608357357961242) (lf 91268994875406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136905775325369)) (node (node (lf 10403094669) (lf 1035945571099918422) (lf 10403094669) (lf 10403094669)) (node (lf 1423171021246464044) (lf 8855419042361449857082) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 135805324288167) (lf 96767089967126) (lf 135805324288167) (lf 135805324288167)) (lf 3277077)) (node (node (lf 88859811120682653817520134) (lf 9371756731943835041836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 9298240003512342544486) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 972881979022753824) (lf 1663147) (lf 1663147)) (lf 3457357))) (node (node (node (lf 1006739467) (lf 126452897726469) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 8855419035764380090414) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 103367511432038939215151174) (lf 792710503452639244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056518695862450) (lf 13959397456) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1243022086067363844) (lf 1144013269854748677) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 134702591025317) (lf 1026922976333217846) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825364451407) (lf 8560181040999756775438) (lf 69825364451407) (lf 69825364451407)) (lf 2072701)) (node (node (lf 6375858209) (lf 1135032458745249797) (lf 6375858209) (lf 6375858209)) (node (lf 17114325167) (lf 9372080998813587701818) (lf 17114325167) (lf 17114325167)) (node (lf 62129454227497) (lf 8191246163922941165590) (lf 62129454227497) (lf 62129454227497)) (lf 3260709)) (node (node (lf 7046766629) (lf 8855274919476792344620) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 1022431474018287628) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 753696) (lf 16980484325) (lf 16980484325)) (lf 3342681))))) (node (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 1026915279751987244) (lf 11879653543) (lf 11879653543)) (node (lf 6241787917) (lf 855762001170251790) (lf 6241787917) (lf 6241787917)) (node (lf 8523751535) (lf 7969786163542802956324) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476770955) (lf 94561624227845) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 9298194936729743179822) (lf 97318524477583) (lf 97318524477583)) (node (lf 122610110881991) (lf 7231862344203410636812) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566565) (lf 127557845188696) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147957909) (lf 9060335670) (lf 12147957909) (lf 12147957909)) (node (lf 1098977826827436180) (lf 1144016568389681206) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8523604055) (lf 999877188910809102) (lf 8523604055) (lf 8523604055)) (lf 139105000128748)) (node (node (lf 6375563279) (lf 1117019160485757030) (lf 6375563279) (lf 6375563279)) (node (lf 1556664) (lf 1117012562409111630) (lf 1556664) (lf 1556664)) (node (lf 108807456308923179341512744) (lf 118757322850326) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457325))) (node (node (node (lf 1597603) (lf 3260777) (lf 1597603) (lf 1597603)) (node (lf 3959775243) (lf 9298185928430976794668) (lf 3959775243) (lf 3959775243)) (node (lf 5436465169) (lf 811040) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 127554489745446) (lf 1974385) (lf 1974385))) (node (node (lf 5301723147) (lf 1080958477629521964) (lf 5301723147) (lf 5301723147)) (node (lf 62125695688749) (lf 837768491972378676) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526426882121) (lf 7231799294908138962958) (lf 66526426882121) (lf 66526426882121)) (lf 8121147479)) (node (node (lf 2214797335) (lf 963872583899070522) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289750265880) (lf 1144034160575987766) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 811043) (lf 693636808134836246) (lf 811043) (lf 811043)) (lf 9408965512754617893054)) (node (node (lf 11476983971) (lf 1135043453861691399) (lf 11476983971) (lf 11476983971)) (node (lf 15369576645) (lf 9298185951520720978006) (lf 15369576645) (lf 15369576645)) (node (lf 8855486620552901755048) (lf 96767358402586) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359031))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 9150395804158429397038) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728659) (lf 811068) (lf 1728659) (lf 1728659)) (node (lf 1085498367650955440) (lf 12751192124) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5436088337) (lf 1080959577141149742) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 8412679166894570913844) (lf 11879686289) (lf 11879686289)) (node (lf 2040025) (lf 855761998686978062) (lf 2040025) (lf 2040025)) (lf 66528440295481)) (node (node (lf 1269787) (lf 119855827861582) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 1080966172667134010) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074085041039229124) (lf 82469546360854) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227913)) (node (node (lf 6641602578041397330052) (lf 9371729710346070769708) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 9298239996915272777818) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 11140382752) (lf 1941731) (lf 1941731)) (lf 3244349))) (node (node (node (lf 1646727) (lf 3539325) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 8486340039101441851438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134154915709076) (lf 639588115048153100) (lf 134154915709076) (lf 134154915709076)) (node (lf 2007251) (lf 114362363281476) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 1026919677798285317) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 9150620987438333214772) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 7231979438893234110478) (lf 122610245001371) (lf 122610245001371)) (lf 1121531563521802424)) (node (node (lf 10335977612) (lf 1080983764853276677) (lf 10335977612) (lf 10335977612)) (node (lf 4228341815) (lf 9150611983537613340730) (lf 4228341815) (lf 4228341815)) (node (lf 9076870068535266394310) (lf 7231979443291280621590) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277079)) (node (node (lf 8486285992611741450374) (lf 1026915279751790636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 9372063014101892137072) (lf 14564270277) (lf 14564270277)) (node (lf 925805) (lf 107758314094624) (lf 925805) (lf 925805)) (lf 3457359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 8412679162496524402732) (lf 12416524453) (lf 12416524453)) (node (lf 12249124504285802479628) (lf 1022407285298987028) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7449927759) (lf 118758262374436) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 94567060324396) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904807) (lf 9298276001523035996206) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609976631447) (lf 96766418878476) (lf 122609976631447) (lf 122609976631447)) (lf 16712114405)) (node (node (lf 5838675991) (lf 126450682740741) (lf 5838675991) (lf 5838675991)) (node (lf 34638307581975) (lf 131948912164918) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114587351) (lf 127552879132686) (lf 17114587351) (lf 17114587351)) (lf 2089087)) (node (node (lf 10551960982613844508694) (lf 1117024657037197317) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1597507) (lf 1080990361923141710) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 122055857782806) (lf 136905372803303) (lf 136905372803303)) (lf 3457327))) (node (node (node (lf 303109) (lf 3457387) (lf 303109) (lf 303109)) (node (lf 11611234443) (lf 9298239971626505338924) (lf 11611234443) (lf 11611234443)) (node (lf 16174948553) (lf 1022418281489170468) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510795824) (lf 114361021104176) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 79174434898054) (lf 1135001673158066220) (lf 79174434898054) (lf 79174434898054)) (node (lf 11216124826914795126800) (lf 8486340042399976734772) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12691900403601495359512) (lf 8191029986742780477454) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 8523800631)) (node (node (lf 3825410069) (lf 1035930177802911802) (lf 3825410069) (lf 3825410069)) (node (lf 16711622837) (lf 1135032458745249846) (lf 16711622837) (lf 16711622837)) (node (lf 1859747) (lf 7674539171474529533974) (lf 1859747) (lf 1859747)) (lf 3260675)) (node (node (lf 29140078370853) (lf 1144052852273938437) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630151028807) (lf 9372026971011221946454) (lf 56630151028807) (lf 56630151028807)) (node (lf 909421) (lf 104463939911706) (lf 909421) (lf 909421)) (lf 3522871))) (node (node (node (lf 335879) (lf 3424633) (lf 335879) (lf 335879)) (node (lf 59927477723173) (lf 95662746550318) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698569923) (lf 15235317828) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 14496235580) (lf 958547) (lf 958547))) (node (node (lf 14026940559) (lf 1135002772669693998) (lf 14026940559) (lf 14026940559)) (node (lf 16174686353) (lf 9371909858729212428340) (lf 16174686353) (lf 16174686353)) (node (lf 16711885001) (lf 999877188910317582) (lf 16711885001) (lf 16711885001)) (lf 13872496543863466164312)) (node (node (lf 12550627475) (lf 131950321729614) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998013082) (lf 8043744288718243676218) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892455) (lf 6789140491931134230550) (lf 1892455) (lf 1892455)) (lf 3244301)) (node (node (lf 8412526040113757855876) (lf 7896017206044386557996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028807) (lf 9372081016405773746266) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 11811553312) (lf 1958115) (lf 1958115)) (lf 3547567))) (node (node (node (lf 1384593) (lf 3441023) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 9371783754641110941742) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 78074720927756) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 114362497499206) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 1080962875541815348) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 9372026952319524274228) (lf 33538661720085) (lf 33538661720085)) (node (lf 1126020317460381850) (lf 8191210130727875624974) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1040507)) (node (node (lf 4228128795) (lf 1144034161180262490) (lf 4228128795) (lf 4228128795)) (node (lf 8523341883) (lf 9298194943326812946490) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 855766398747000854) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178785)) (node (node (lf 1384489) (lf 1135001672419295276) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 1022399588180606988) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 1044943972181000224) (lf 7315693613) (lf 7315693613)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 8412697176895033917484) (lf 15637881001) (lf 15637881001)) (node (lf 52232104501263) (lf 855766399216762902) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449731119) (lf 11140562982) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652990688889487364) (lf 981879285827190828) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 98961281433652) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116066455) (lf 114358605185036) (lf 135804116066455) (lf 135804116066455)) (lf 2072821)) (node (node (lf 84023517546404981246148614) (lf 131948911968263) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 1080981565829988406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14899937488) (lf 96766955749396) (lf 14899937488) (lf 14899937488)) (lf 14093884496544365527102)) (node (node (lf 158331889188880) (lf 1135039055815114757) (lf 158331889188880) (lf 158331889188880)) (node (lf 97322144410151951708749891) (lf 1135039055815114830) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 136905372803301) (lf 891797393312579610) (lf 136905372803301) (lf 136905372803301)) (lf 3244337))) (node (node (node (lf 1351813) (lf 3408241) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 9372080991117006307372) (lf 12550758563) (lf 12550758563)) (node (lf 6107619411) (lf 124805710577702) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856721) (lf 11811913776) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1140973581) (lf 95666571755566) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849709) (lf 9371783757939645825076) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885015) (lf 7010456380421731205134) (lf 16711885015) (lf 16711885015)) (lf 17114800375)) (node (node (lf 5973155865) (lf 1116994971229945914) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 1117024657037197366) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280612) (lf 738672804677025814) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3416479)) (node (node (lf 88255274414891845003001860) (lf 783720896786710572) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 8855464095949909688410) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 8560289133987883630618) (lf 909411) (lf 909411)) (lf 3277113))) (node (node (node (lf 598033) (lf 3187075) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 1080959575597170734) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564237461) (lf 15235416144) (lf 14564237461) (lf 14564237461)) (node (lf 974931) (lf 107764890763326) (lf 974931) (lf 974931))) (node (node (lf 936845489248256140) (lf 837768490630152199) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3959857203) (lf 9298140896832749518900) (lf 3959857203) (lf 3959857203)) (node (lf 51133398278171) (lf 90169483231246) (lf 51133398278171) (lf 51133398278171)) (lf 13872496543862660726840)) (node (node (lf 14698373275) (lf 138547525812302) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 9298122885732774887482) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563297027211302) (lf 747680007689912342) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178773)) (node (node (lf 56628540203047) (lf 8855247897879028072492) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 9298276031209849946212) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 491552) (lf 1859787) (lf 1859787)) (lf 3227975))) (node (node (node (lf 1646761) (lf 95666571689989) (lf 1646761) (lf 1646761)) (node (lf 91276186993368266130636814) (lf 1135002771931119662) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 47834326425623) (lf 8191029985643268849676) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859795) (lf 122059079008326) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1116991672695062580) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 102259816349750) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232909938767) (lf 8560172033800502018062) (lf 52232909938767) (lf 52232909938767)) (lf 2089211)) (node (node (lf 6375612439) (lf 1080989263955099748) (lf 6375612439) (lf 6375612439)) (node (lf 8523341871) (lf 9372026955618059157562) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642343) (lf 8560172038198548529174) (lf 66528037642343) (lf 66528037642343)) (lf 3457315)) (node (node (lf 7046766631) (lf 8043618180232095678508) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 1022413881831981068) (lf 6107553867) (lf 6107553867)) (node (lf 16175177957) (lf 14496235552) (lf 16175177957) (lf 16175177957)) (lf 3227993)))) (node (node (node (node (lf 1335435) (lf 3457383) (lf 1335435) (lf 1335435)) (node (lf 3154468899) (lf 9371927868729675431980) (lf 3154468899) (lf 3154468899)) (node (lf 100949364644900102929432590) (lf 15234940950) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718439) (lf 108862791794726) (lf 17114718439) (lf 17114718439))) (node (node (lf 774698310208405636) (lf 1035922479140667397) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651726) (lf 1080962874132054068) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076770979996205891734) (lf 81373390077966) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2007221)) (node (node (lf 117657945956486) (lf 138546787041287) (lf 117657945956486) (lf 117657945956486)) (node (lf 66524279136309) (lf 1026940568519524406) (lf 66524279136309) (lf 66524279136309)) (node (lf 14899937488) (lf 108861583835156) (lf 14899937488) (lf 14899937488)) (lf 1148555360443678942)) (node (node (lf 87650737709102135901454371) (lf 1144046255204073477) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8338874188302428700867) (lf 8855419057754612645974) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803273) (lf 1044919782924877850) (lf 136905372803273) (lf 136905372803273)) (lf 3391797))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 7896017207143898185774) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586579) (lf 124806918275128) (lf 6107586579) (lf 6107586579)) (node (lf 1085498367919587536) (lf 114361557975096) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214731789) (lf 981880385338818606) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 1080962874132250676) (lf 16174686383) (lf 16174686383)) (node (lf 14564384921) (lf 693632414114856974) (lf 14564384921) (lf 14564384921)) (lf 17114783959)) (node (node (lf 12416393365) (lf 1144016568389681157) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665754) (lf 1144050653250650166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 130307766132901) (lf 882787994900365334) (lf 130307766132901) (lf 130307766132901)) (lf 3547567)) (node (node (lf 125906229436579) (lf 8043564137036567134252) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035937878814244998) (lf 8855473103149164445786) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811051) (lf 90166127788064) (lf 811051) (lf 811051)) (lf 3440955))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 837765193437495342) (lf 130304007577765) (lf 130304007577765)) (node (lf 118761350267028) (lf 1859676) (lf 118761350267028) (lf 118761350267028)) (node (lf 679987) (lf 12751437886) (lf 679987) (lf 679987))) (node (node (lf 5570207763) (lf 963869285364187188) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 9150611980239078457396) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608357357895706) (lf 96766553096206) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 136905641107641)) (node (node (lf 10335977612) (lf 1135024762902249558) (lf 10335977612) (lf 10335977612)) (node (lf 1423205656064114740) (lf 9150566947541339553850) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 128108608413863) (lf 101165136543766) (lf 128108608413863) (lf 128108608413863)) (lf 3293461)) (node (node (lf 88859811120685952419553286) (lf 837764092583657516) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399367) (lf 9372026979807314968678) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 104459779162144) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490125))) (node (node (node (lf 1812045835) (lf 783720902222528556) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943849737030778894) (lf 9150566940944269787182) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215151126) (lf 855760899175350284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 122059750096976) (lf 2007157) (lf 2007157))) (node (node (lf 12147925139) (lf 1144013270459334708) (lf 12147925139) (lf 12147925139)) (node (lf 828761849185206420) (lf 1035930175722176566) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6376087631) (lf 108861181181966) (lf 6376087631) (lf 6376087631)) (lf 14020088513050675347548)) (node (node (lf 1812127759) (lf 1135032459483644004) (lf 1812127759) (lf 1812127759)) (node (lf 140200551866543) (lf 1080981565829988430) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500738633) (lf 8560181045397803286550) (lf 66527500738633) (lf 66527500738633)) (lf 3309861)) (node (node (lf 3825606697) (lf 9150422824656682041388) (lf 3825606697) (lf 3825606697)) (node (lf 119860392116362) (lf 1044959917515800588) (lf 119860392116362) (lf 119860392116362)) (node (lf 15906676909) (lf 1044957166320730144) (lf 15906676909) (lf 15906676909)) (lf 3359067))))) (node (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 12416524455) (lf 1080958476085739564) (lf 12416524455) (lf 12416524455)) (node (lf 6241689613) (lf 9530269710) (lf 6241689613) (lf 6241689613)) (node (lf 7584211023) (lf 101166076067876) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 94561624227847) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 9150666020136072118318) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804653084887) (lf 90169349013516) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566517) (lf 14898937948) (lf 8389566517) (lf 8389566517))) (node (node (lf 1482901) (lf 117656804573238) (lf 1482901) (lf 1482901)) (node (lf 1098979476296204436) (lf 117653516173366) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8523604047) (lf 9530212366) (lf 8523604047) (lf 8523604047)) (lf 16980590836)) (node (node (lf 4228046863) (lf 1135033558256893957) (lf 4228046863) (lf 4228046863)) (node (lf 1556656) (lf 1135026961187029070) (lf 1556656) (lf 1556656)) (node (lf 108807751456828358694338600) (lf 999881586957320214) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522861))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 9371972904725949218860) (lf 11745468587) (lf 11745468587)) (node (lf 7583965257) (lf 1859616) (lf 7583965257) (lf 7583965257)) (node (lf 62129454063665) (lf 828759092486406192) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301985295) (lf 1116987274648551468) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688721) (lf 7896044232040197341236) (lf 62125695688721) (lf 62125695688721)) (node (lf 66526426882073) (lf 7305586271203111387150) (lf 66526426882073) (lf 66526426882073)) (lf 8121147447)) (node (node (lf 3825410071) (lf 981886982408585274) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289616048152) (lf 1035953265466703926) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1876195) (lf 7010456384819777716246) (lf 1876195) (lf 1876195)) (lf 3162371)) (node (node (lf 12013854883) (lf 1135043454599921784) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 9371972927815693402198) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150634525732254580904) (lf 101165404979226) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408183))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 9297969756748374245422) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 2056252) (lf 14698602707) (lf 14698602707)) (node (lf 1085497268139327664) (lf 13153894460) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5436219409) (lf 1116988374160179246) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 8855401024664405458996) (lf 16174686381) (lf 16174686381)) (node (lf 1777817) (lf 882783596853854222) (lf 1777817) (lf 1777817)) (lf 66528306077785)) (node (node (lf 6107127827) (lf 125353386082382) (lf 6107127827) (lf 6107127827)) (node (lf 105015911211163) (lf 1116994970222968890) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074085041039229092) (lf 999881586956828694) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260681)) (node (node (lf 8412490009117514285188) (lf 810742494550982700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 9372026973210245202010) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 96761050169376) (lf 2056429) (lf 2056429)) (lf 3277117))) (node (node (node (lf 1253509) (lf 3359103) (lf 1253509) (lf 1253509)) (node (lf 1062946280693907596) (lf 8855274920576303972398) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 6493893502061884063756) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 8560262135479863541828) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 1026919677798285319) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 9371981916323250487348) (lf 33538930286629) (lf 33538930286629)) (node (lf 1126021967331868874) (lf 7305766415188206534670) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1121531562716496056)) (node (node (lf 1212556) (lf 1080983764853276679) (lf 1212556) (lf 1212556)) (node (lf 69823216705591) (lf 9298185936127558189114) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394278) (lf 7305766419586253045782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408159)) (node (node (lf 1035920284480454790) (lf 1035922479140749356) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 9372081028500401651824) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 999906875724562464) (lf 7584194605) (lf 7584194605)) (lf 3490127)))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 8855401020266358947884) (lf 15637749925) (lf 15637749925)) (node (lf 44535523139599) (lf 1022418280415428628) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449927727) (lf 122056797306916) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 981879282806915077) (lf 11476885643) (lf 11476885643)) (node (lf 105015105904783) (lf 9372062977818008420398) (lf 105015105904783) (lf 105015105904783)) (node (lf 118211661586583) (lf 101164465455116) (lf 118211661586583) (lf 118211661586583)) (lf 2040053)) (node (node (lf 3691175955) (lf 126452897726518) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407855654) (lf 136347495546934) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 140202699612375) (lf 82473304375316) (lf 140202699612375) (lf 140202699612375)) (lf 14093884496544902529118)) (node (node (lf 10551960982613844508686) (lf 1117024657909678192) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 4765294659) (lf 1117019159478976590) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404873) (lf 127553416003606) (lf 132506789404873) (lf 132506789404873)) (lf 3506479))) (node (node (node (lf 565253) (lf 3539307) (lf 565253) (lf 565253)) (node (lf 11745452195) (lf 9372026947921477763116) (lf 11745452195) (lf 11745452195)) (node (lf 16174948497) (lf 124805576097828) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 972874282710007856) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 95667176464518) (lf 1144008871808172037) (lf 95667176464518) (lf 95667176464518)) (node (lf 11216124826914795094032) (lf 8855274923874838855732) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691900403601495359512) (lf 8559964868217642598414) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 7986798679)) (node (node (lf 5972893717) (lf 1035930175722176519) (lf 5972893717) (lf 5972893717)) (node (lf 16711622825) (lf 1144039658134208566) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 693636812161368086) (lf 1876069) (lf 1876069)) (lf 3293443)) (node (node (lf 55528894341157) (lf 1144052852273938439) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834057990211) (lf 9298276023513268551766) (lf 47834057990211) (lf 47834057990211)) (node (lf 893027) (lf 108861986488346) (lf 893027) (lf 893027)) (lf 3178809))) (node (node (node (lf 598023) (lf 3449251) (lf 598023) (lf 598023)) (node (lf 90673421238059478307651620) (lf 963865983540707374) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698569875) (lf 124807858061382) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 753724) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 1144009971924451374) (lf 11879456909) (lf 11879456909)) (node (lf 8855234388183685070992) (lf 8412697181293080428596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711884953) (lf 1044913185855111182) (lf 16711884953) (lf 16711884953)) (lf 13872496543863466164280)) (node (node (lf 14698111123) (lf 131950455947342) (lf 14698111123) (lf 14698111123)) (node (lf 1126002723126591642) (lf 8486466146488078221370) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731273252903) (lf 90170020102166) (lf 57731273252903) (lf 57731273252903)) (lf 3260685)) (node (node (lf 1368103) (lf 8043591158634331406380) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 9298194966416557129828) (lf 5436416069) (lf 5436416069)) (node (lf 2056431) (lf 101161244229664) (lf 2056431) (lf 2056431)) (lf 3490115))) (node (node (node (lf 1646737) (lf 3473791) (lf 1646737) (lf 1646737)) (node (lf 26941189349391) (lf 981880382318821422) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232775720983) (lf 675616912067182604) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056419) (lf 8560262136579375169606) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 1080962875676033076) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 9298276004821570879540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956382669815962) (lf 104463134605326) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1007707)) (node (node (lf 6375612443) (lf 1035953265466703877) (lf 6375612443) (lf 6375612443)) (node (lf 4228309039) (lf 9371981919621785370682) (lf 4228309039) (lf 4228309039)) (node (lf 1908841) (lf 8191210135125922136086) (lf 1908841) (lf 1908841)) (lf 3211553)) (node (node (lf 2751782949) (lf 1144008871808253996) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 1022401787203895308) (lf 1663051) (lf 1663051)) (node (lf 1024109) (lf 13288128544) (lf 1024109) (lf 1024109)) (lf 3473751)))) (node (node (node (node (lf 1335431) (lf 3359079) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 8855419034664868462636) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 936831192509579286) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194343) (lf 7305766428382346068006) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940491) (lf 1026915279751708677) (lf 9731940491) (lf 9731940491)) (node (lf 7010555477762724118670) (lf 981883680853508148) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571270) (lf 118756651761676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16980549813)) (node (node (lf 83573018345606) (lf 131950455947318) (lf 83573018345606) (lf 83573018345606)) (node (lf 93696104730988573316399126) (lf 1117010363385823286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14899937488) (lf 101165002326036) (lf 14899937488) (lf 14899937488)) (lf 115457101795695841518534718)) (node (node (lf 1335331) (lf 1135039056419192944) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1144046255204073550) (lf 13356277955) (lf 13356277955)) (node (lf 132506789388489) (lf 936833390257373210) (lf 132506789388489) (lf 132506789388489)) (lf 3260721))) (node (node (node (lf 1613957) (lf 3441009) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 810743594062610478) (lf 12550758539) (lf 12550758539)) (node (lf 5839151171) (lf 15235072038) (lf 5839151171) (lf 5839151171)) (node (lf 132507057856689) (lf 122057602613296) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214731791) (lf 837765197262700590) (lf 2214731791) (lf 2214731791)) (node (lf 11879702697) (lf 963869282075787316) (lf 11879702697) (lf 11879702697)) (node (lf 14564384921) (lf 7231817309306648477710) (lf 14564384921) (lf 14564384921)) (lf 16712130791)) (node (node (lf 10268893333) (lf 1135009369000722437) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487979) (lf 1135039055815114806) (lf 33539064487979) (lf 33539064487979)) (node (lf 107598678076771388835266596) (lf 792716001010778134) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3449251)) (node (node (lf 88255274414894044227608580) (lf 6862972516317008347180) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023060679) (lf 9150612001129799385178) (lf 127008023060679) (lf 127008023060679)) (node (lf 909387) (lf 122056126218266) (lf 909387) (lf 909387)) (lf 3309881))) (node (node (node (lf 335897) (lf 3219847) (lf 335897) (lf 335897)) (node (lf 97318390292621) (lf 1116988373153005614) (lf 97318390292621) (lf 97318390292621)) (node (lf 16443449493) (lf 15235481688) (lf 16443449493) (lf 16443449493)) (node (lf 974899) (lf 108864402407486) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 98961281417221) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 9371927873127721943092) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 7010510423617259749390) (lf 52232909905947) (lf 52232909905947)) (lf 13872496542763149099064)) (node (node (lf 120409073868947) (lf 139647037456462) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570860077) (lf 9371909862027747311674) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407277777095) (lf 91269531746326) (lf 131407277777095) (lf 131407277777095)) (lf 3195157)) (node (node (lf 88858040197222780681601030) (lf 9150395803058917769260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094345) (lf 9372081021903331885156) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 882809985133166624) (lf 2056395) (lf 2056395)) (lf 3342663))) (node (node (node (lf 7379454317793767374980) (lf 9060139013) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 8855401021365870575662) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232641372183) (lf 82472767504396) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 127556637229126) (lf 1859763) (lf 1859763))) (node (node (lf 1243006692703223812) (lf 1135006070465789957) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101716973740197) (lf 963872580610506806) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825364451415) (lf 107761669537806) (lf 69825364451415) (lf 69825364451415)) (lf 2056411)) (node (node (lf 4228128783) (lf 1117018059967332359) (lf 4228128783) (lf 4228128783)) (node (lf 12819325103) (lf 9298276008120105762874) (lf 12819325103) (lf 12819325103)) (node (lf 66527500755017) (lf 107762206408726) (lf 66527500755017) (lf 66527500755017)) (lf 3195173)) (node (node (lf 3288670245) (lf 8412553061706957799468) (lf 3288670245) (lf 3288670245)) (node (lf 6107521091) (lf 1022421578413490188) (lf 6107521091) (lf 6107521091)) (node (lf 16980517101) (lf 122052099670048) (lf 16980517101) (lf 16980517101)) (lf 3277145)))) (node (node (node (node (lf 1597579) (lf 3506535) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 8486529189186280128556) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644899552838074382) (lf 16845553686) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 114360350015526) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 1035922481355735084) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 1116991671687888948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061472918) (lf 675618011578810382) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023543)) (node (node (lf 117657878806662) (lf 138547525812278) (lf 117657878806662) (lf 117657878806662)) (node (lf 66524279136297) (lf 1080983764853276726) (lf 66524279136297) (lf 66524279136297)) (node (lf 1769680) (lf 114359142055956) (lf 1769680) (lf 1769680)) (lf 1148555360443678910)) (node (node (lf 11208532131) (lf 1144046255673950320) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 9150566962934502342742) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 10335027226) (lf 136905372803241) (lf 136905372803241)) (lf 3424565))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 33538393350187) (lf 8043591159733843034158) (lf 33538393350187) (lf 33538393350187)) (node (lf 1761491) (lf 855785090914435128) (lf 1761491) (lf 1761491)) (node (lf 1085498367919587504) (lf 12348784696) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288473613) (lf 1026916381612605486) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849681) (lf 1116991671688085556) (lf 132503030849681) (lf 132503030849681)) (node (lf 136903762043081) (lf 84671925010446) (lf 136903762043081) (lf 136903762043081)) (lf 16577781975)) (node (node (lf 14563877013) (lf 1144016568389681159) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550600218) (lf 1144052852273938486) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134705812644037) (lf 891795194289324054) (lf 134705812644037) (lf 134705812644037)) (lf 3383707)) (node (node (lf 99517413531813) (lf 8412499018511429255212) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 9298194960918998990938) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 11006148640) (lf 614443) (lf 614443)) (lf 3473723))) (node (node (node (lf 1187975) (lf 3441021) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 7896044228741662457902) (lf 130304007577741) (lf 130304007577741)) (node (lf 134154915823764) (lf 14898978910) (lf 134154915823764) (lf 134154915823764)) (node (lf 111830139851395718072385586) (lf 122058542137406) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 981883680853491717) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 9298185932829023305780) (lf 12550824099) (lf 12550824099)) (node (lf 104576584816600607743361050) (lf 101164599672846) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 136904835801273)) (node (node (lf 10335977612) (lf 1144031962157006934) (lf 10335977612) (lf 10335977612)) (node (lf 1423205656064065580) (lf 9298140900131284402234) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 135805726941351) (lf 855766396733718550) (lf 135805726941351) (lf 135805726941351)) (lf 3162391)) (node (node (lf 96218610196643) (lf 94563234922540) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564270279) (lf 9298276032309361573990) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 999903577189629984) (lf 1941613) (lf 1941613)) (lf 3359055))) (node (node (node (lf 1812062219) (lf 810742494416699397) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510375) (lf 9298140893534214635566) (lf 97318524510375) (lf 97318524510375)) (node (lf 103367511432038939215052822) (lf 936825693675978764) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389599349) (lf 127557308317776) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220755) (lf 102258474139653) (lf 1220755) (lf 1220755)) (node (lf 1098979476296319140) (lf 1080966172666970166) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8523604059) (lf 114358739402766) (lf 8523604059) (lf 8523604059)) (lf 14020088513050675347516)) (node (node (lf 4228079639) (lf 1080990361923141637) (lf 4228079639) (lf 4228079639)) (node (lf 139650796044462) (lf 1117010363385823310) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500738601) (lf 108861718052886) (lf 66527500738601) (lf 66527500738601)) (lf 3162407)) (node (node (lf 7046832169) (lf 9297996777246626889772) (lf 7046832169) (lf 7046832169)) (node (lf 6241787979) (lf 15234859020) (lf 6241787979) (lf 6241787979)) (node (lf 16980484269) (lf 14898937888) (lf 16980484269) (lf 16980484269)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p29823 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179c3028f410c5a20cc39f88671e873c7c3874f4187e2108c30282a3054a29141bb829d013e106c54f87e50d5a1ce4437870e9e5b18ac794c85b10ba20d2791ce9910653c5e43488329c0b0fcc376879190d61cd43ff88670e7e216427886fd0c9a136239bc6050e631bb438845cf89c205141a844ab8a4e17f477e44138956104c5788373153d15661b38a9e89573c8c57785ef0955134e78c88668957170c2e685590412080c7918aef0f22104c5788f1f0dd608140f686010ba617442e781cf0e22219c435886d0e7e1cd439b8859105221043d486ff0dfa098c4eb835715623cb456e85211e2e0b4433c865f153e0c3c18b8127064e1edc39887f909562b4c0aa84ec89571bac26984350b822b24255823f048212cc7024f178b8617342e785d30ab208241018f2315de1bac3c8860108262bc478f871110ce1cfc42c86ff040a098c4eb835715623cb456e852106920d3c1498155148a2b4c75087bb87ea2afa3c8c67d0d0a151c56e44139e462bbc2ac8203040a18042e985cf0b86073c47a86190c42187455f8ae9148a2b942f18a9f03d6069c3c8841315620de479c44138d621bac10f82d708260cec1ab8f288827148c3dd87bf0e6a1ce43c48819105a09f420985548f230d841b18f168827104c2e0473d8e7a1e4279fc5531e7b1e2c792c84f10353c5610f82769e1f086415282768ab3073c787819f0ab22b4c78a8a4503c2186c3108abf15e213ec7924f3b8ba6170c1314f2595d22b9435485230c021c3c43687371036154c2b88add0d323c9279cc5d30b9e0d2278ac8f504da3c54578861d03d13a7674e85c09e6b0ec42aa4f31903a20ec3f74f158ab22b4c78a84fb157d3c5655f826d11ea07a47878f1f033e18040e7861715d22a7c1b88f31014e3c52798c5d30b860a8c1528f289e3f1ab454f45618e2e3c4413b455f8b82200c41d882c8ab33c3c010801d0c02073c47a8f1f15ca15642b0855f0c3e185c30e8a4515d22afc5788a9f06ea1bb43568f3109e61c5c433886f0e7e1ce4419878d0fca142456480b1023e029c0898caf1e2a09f43138f349e6f0b5c19d4f358b6616fc316826f08353cc679885011592111c25984969e632a7c35686ed06ea180438b88710e761da42208a9f0ba2173c27781451e622b24053811303253cce10f82d706853cc647a849709423cae09d81169e3f3c7c3588a9e9e3f3cac7988ae90c323c7a798cf2315de1534787819f0c4a3ccc798867d0d0a3c9456e4f338a9a3cac27986250a463c3c0cf86010ba2173c0e788590e7e205c2a9857115ba3cbc7924f318a9a3c8c5778f2b09e6178c31285231e1e067c30081cf1e663c9456e85710aa6205c39f880d10663cc2799c5d10b9e3cbe33284e69e4b17342e18f249e571534787819f0b9a170c7958f3315ba3cbc2d483e70d32152a799cf2315de3cac57485e30a463c3c0cf8601039e15c43428553102e1cfc406883310b23cc629a85e30dd618042e985c30dfe18ac12282a31e513cbe787819f0b9a170c796c6990a8d3cae7918aef0dd63c3c0cf86010ba6170c0e7861b0c3229145788abf06ea1c5c43787390f1a029c78a827d05460864794c26313ad3c9e578870f8dda1c3a792c5471d4e152a787c8f51e1d3c8e2e785c30e113c8626c840d0ffa21a43ec4f1f95e23c762838abe9e371ff478cc86910b13c5e1a48ab09e2b1bb438b8f1104f53c4e41d878c9e231e3441d886e823302c4057801b00d60462787c1e30c3e079a786c04703c6187c7754325864a01743da8f0b90621d1a784c39707790c1e01a8203033e072217ec2fd0cce0c1a783c047040a0a0c0f14f058eae215c3b740e9888e13a2073c0e901ce19ea781c2d90691121e1ee84308907120c243867a9e0300cc09e80769dff067c0e34ded80923bfa6f4c3571d55378e6f18ded078e37a26f1c3cd07a6378a77fc39907750a361468347034a08e277ec6f904561772778c2271de13bee0f881ff1b853bce0238ef29df3011c10380768003001c00081f903613bde27285dc9deb215c3c94ef383ce00941df4ef18c3e0a6a777c04907c201da776ce010c4e37ca3bbc8570eed3bae1018047033e079a774c2831dcf011c10281e89dcb1bd435a8ee09dc70d0c0c987bb10ba1d9a770c62106f61c7a76fc369014e063a76ec6f30bf61a4c3824edb865e0cc403b4ed98dda1ab41b987169daf0fac03b4ed59086213c3de4ed390d21ee2768c6ed05ae1ab41a18eb90e213b3e39a886a9d173a2c2774ea38df23a8a756c5210d1217b47564ecd8b960d22765c5270a893b2608381609d8f1bb430883f50e1e195426c4ec5865a0c02761c3e50dc13b060a583429d7f044c0c6468b8d163af637987069d771a1c2f883590dfd3ad63768eba9d571bb475a873f10b23aac3dd873510d63aee38987150c9216b437f4eab867a193c7554eb990d63ade42e87ba9d6b1bb43dc8867067a195c3894eb385aa0cea758c6f30e093abe2908ead835e14da755c33f0b661bfa754c6f906913a9e1f385a89d4b1bb43fe87ff0e7e1cd442c886b0dfa16b43874ea384560d32750c6ed0c2608643888e9f8b8221ac74ec85d10513a6e33f85ef0dfd3a6643488669d2f0cb408383009d2b1a543854e938e7621c2748c1551d1f13b433c834e9d1b13b4745c44d089e009a2d1c399078516862d080750b45) (ReplayFast.packedGroup 6 0x1afc57885670aca0c1c1dc83b7157e0e9c27d8e6b0a62383a3fec33715de0fcc2ff89d7043617ec56e85210bee2ba437885df0b8e170c3fe8ac91f162bc430285c1104e21a44198f350c511ff619b8aef07e617fc4eb821b0bf62b7429085f715d21bc42ef88670ffa2bc2433c60509ee1aac7ab47fd866e2bbc2fb85fb0b8e170c38e86bb0b4213e474447df828208443dcc0d300ed15663e687c2866f156427986f1066e2bc43dc8ecd10b221a43fe850b15a60fcc0a584dc8f7313c42858ad2866f156427987b913ae17f456e86850a4217e457486f10bbe172c2e186051e3e1c3c433886f10da3814434883b109e2b4c41988590fca20b43d488430dfe2afc1b6850907e2108c56485c10c5a106c20b821f066e0a8c04f8a450cbe0a6c23a81cf0fbd15663dc89d71ea22bc47b88ecd10b221a443385590cae3e02388c2b3053115662fc8ae90c0a1bc42ac87109ee313c47b8844115a53e067a88af106da3c7c3dc89d70bf22ba47a88af10c0a1bc438887b913ae17f456e86850a421bc4433886d10d2213c42c88431d9a197c2198f709ea31ee44eb85fd15ba14842fc8ae90b8e170c391871d1f160d8434f86bb15922b9454f860305ae0dec522811303aa0c5c7a88f7f8f56207641d881c9ee317242e384f109ce2b4a3dcc5c90b8e1ee443488591ee22bc476684f115a6110428584e69ee30db43dc886910b2086c1ab86f10bbe1bfc324864f0d0a0cec56e87c30bea1f3457488730c0a1c423dcc3570f723dc279bc6f106ce3cda7b8c21b153e3d5637882d706ca0cea7a1c3f1157d3cd62118abe9e3b219c3dc86ed0e22195c19d4ecf9da62162766c6f10bbe1bf4380868506ae2b742fe89d69d2305541a64e8f82aa3a8a3efc317153d1cd643487de8e2b148c79a4157957e18440ab87ff0e6a21ac7a1470b8d52182c387449f82260c5a11ec3b10aa1055e38a814502ae2bbc3768f1d02aa2b4c3dd84f109b9055e24f8a450df208c476781570df2199c3854157893e291411888f50b8617142e485f70bfe17ec57489d715ba055c3848ad307e61c540a8823d05420a64414c0cb015908f60a2852102ae181424f8a4504621bb478e8345153e3b64435823d0e6a15bc2b887ff1efd1c5624f834d14891c2637c8e908e0b17dc382449f9d1e127c30986ed0df21c2457787150e6a20a47aa471586ea184c3768f1d1f411c263848e8f028a0dd43098f1d0dda3dc438a47099f021c241ba86130dda3c7476688290e6a3e8643587148e131be4278870915dd3e0e1f380769e873c747a14e8f9d1e2b4c1ba86130dda3c7438a8f831e3a0dd430986ed0e2a21ac39a88291d1e2b4c37c8f559d2a3b362ef85ff0bf6275c56e83f3043214842e04e8f91ea23c41a74e8d83aa09f21a7c6f91d1a0d3c74782df05c23d52383c6f90e0e1c243338ecc9f3f3c2c02e4e8d8df2176c11a82371d193e763b887b3908e1eca743c4f11d0d3e6e414885d0fc11ede40487b69f3310d423e4f978c0a1cfa1a4c66d06913e56302870e9f27186c3214f91905a17027c7c6190e393e3630d82989e5f3cbc3834f8b8d7a1c727c4c3b11ce93d0637c867905be0b847a084ee9f0f1be40aa84eb09d2176c33c835090b71cd442d4f85884618b27c1caef0f231bbc1f985ef0f210d3637c823106ee0d327a5c2310bb91cfe3778f710e7e3d2a7c0c4f115dd3d8e7b187ec9eff138457284350ace1afc564473f8ffa1c3c39f864910b21bf27bec8690ff93d2e37784dd09b616dc7a54f7b8dda1c527bcc6950e0d3dde30887149eeb18643914f738d5a1c4a7b8c6eb10ce21ac39f873510b21ffc26e84db0b62193437e4f6f81d6047a7b6c693157d3dae37c834c9ed30c6415183829ecb110c22280269e3b3c745648503157d3c7627986f91ece2b4c2238f1d0ba205542774f1d9e3a2bc435e84f30df23d927b3c4fd157d3d961bc8724893f05545694499893e19ac24c4f63909e21b27b0c33307153d7e37686a90c161c422aac5230aa93d761be871e9eb7082410185469eb314a429681e49eaf3a7c38748058e7e209c2e0473b8e7620127a9c4c700ed3b1e37c834e8d2717bc27885cf89f61bb42e786fd10b21cfc3fe88671d8d173e27d83f50c221bb4324864d0e1e1ce426c441390ba1ffa0abcabf0d262bbc2f184130b9e0c1c0cf88f104060714255822b0c0a23d40ab82e1153e1ab47a98ad31eab0fec7a04f538bc6181427d8e050e1d055e1f786ed0df223d4478834f0a0e3d0c0ab879115a5055e04881571e830fe40134ecf86ee0d22349c8f10b9e067c1018307038a1a4c2fe86f90e151e36211840c8e733b3c3ff45cf839e2afc2e7822b0462275c52286050a0e3d3443787390f1a3d027a6c6050dda0dd438a4f4186ea3c3a2e7cabf0c0a1bb42e789d7084617941f88f4115a613ec7a6873f1066216431682a31ea62bbc3c884f10e1e192437e4f538bfe098a7a6c6ed10ce3d3438a814506c23a8a7a0cabf0a0e1be474885e5157e108c2e789d70c0a17247a188670e7e20cc31682a304c5173e7a08abe847b21ac39a88290bce170410c8a450ffe219c39f8833101a1be4315823d0a6a0ddc32685ce9ea315c42a94f4f9e4a21b27a6c6ed0ffa219c2708f4b8caa1c3a7a4c52b0a5a009a7a0c4131e813d1e35585010e1d3d1643087db90761f6a7a0c5070846)) (q (ReplayFast.packedGroup 6 0x36399800c8e5b1cb4006472f8e5e0032395c72b00191ca6394800c8f871f0c3e688730e2d0cfe27f836d02960cf432e86ed067e16fc32b85b90e2e402e43587ff90ba1ffc2704f778dda3dda19dc6f106750d0e3788342867b1bc419e43418de20d0237ec6eb0df91c0e37587028e031bac3804e9b8dd63a6a38bc6ed0e2d137637784dc89c31bbc27044d98dde136226dc6ef09b5137e37784de8a6b148429a45378a4214da804c04920153f6e02190089e5701147954fd98dea3f6a414c04310513dd62948fd88e0b1bd47ba46f38de61c127c7c6f51f1d3e2e37a8f8a9e1b080c7864f798de63de27adc5271eb53c260248f089edf01147b74f478c223d1a074c6f701d13c0e37c8f029dff080c77f428d811e0a32770c6f51dc1078e02381e283cb011c0f241e7808e079a0f5c04703d50efe02483be878701241e143bd80920ef21ddc04907750f0602483c08b4701242d147218dea1c8238fc6f50e3d1c8e37a87228e3b1bd438e47258dea1c920f4c04703d1071e01a81c689d71bdc27544e98dee13a21a8c6f906a113be37b84ee89cf1bdc27344ed8dee13b2433c6f710cd06a629681a8873b14ac1ce40b1808602c22b6c5290ad9046e022811a823f011408f411d808a0472057c043015d02ae02180aa815b010c056409d8062027208bc045022d151e29385468a93149c2a4456b8a5215aa2b4c5290ad1159e29485668acb14a42b241c5806a07120e6c0350399072601a81c8839700d40e543a7806e0e9a1a5c6f906953aee3758eba8a97149c2a5500d80864032802c6eb20093fee3758ffa9fef00d47fb4fd38bea3f4a7acc0471eb1408e1d88b0ca0430fc420f501f876239da80ec3750a0a3f2a80dca55162a2cc41e08b0d015e029c80cc3b119f91c9e393800ca02f131437350158d1e1b8a7eecfdd04f93dc61e48f70a02702ac045808d811a1772808cda31b8a05ac66d500f82ce0584041809c9d27182c2a947e78dda184420d87171d261f9a806c0cd2011402e1cc83bca013023405650078086011c14d50058dde1bc45af50038a0e14145c050018d1a3ffe2ca86e09ffb17b40d7824e9ff71bbc3768bcc8dd31ba402484989f97183c35487169d871a3c7e545458d1a3b0c2a24de58d721a3c25a86e49b7b37942988dbc8dd31ae424c849b07360ef2373c6e70cc21ba27fcc51f1f9313347e44ff780c6005c0e44d93998e34f40be8d929b3336646a2817d19953fd634784c90dc13fce291860f0d6207542a94f198dd63c627f8cf3d04ed3fbe34784629fdb1a142f486ff8dd61bfa7f4c5291fd13f6e35a8fda8f531ef43598113109e1ea41884feb8f421e1641d87849d67087c7594fe98b1a1adc7ec4fe7854609da78ec6170c7d3c6637f8f191e391f9641d87e49fcb13dc3874fe3806600c40b342e385c619ea7f0c2ef1027204c41d87a09fbf174c3214fdd9e261efa421c84f0866210a76aced50cbd3cfe30786b103aa3cfc13d4fdb8c321c7a7ecc6170acd3f5e25d86e09fab186c15e863e9fa7149c7e9481b9036213c3f14fd38d1a16542a24fd19076204a7e7c60b0aa11d16423874500b93dc62158f7100b93f3609c80769f97133c372475f90aa1d7a7e4c4cf00ed210642e88410cbd3f1e60f830b1871220e1aa835711053f16498835511d51d1e3a3805c9f871fcc3abc8570ead3bd61f8840a8e971d2c77a82b09f83276c1aa8a008feb1fd44238fbf8ee206527dec4cf1f453eee1b88a6a9f4b2c0c7d28b3e9f7313ec5604fb785aa0b5c5504fb5909e1ea27d9c6891f63213c421c8430cbd1e7642e879c9f5f211c3fa475190aa1d4279acf35179a2e6c27a8bb29f5b20743df4fab86c62cfa798c6af08f63cc42a84fa990ae1d2a79acfa909ee3cd27d4cba10a022e1a7d3c3671f4b0dac52c4fa3885e01da7d0c2c707153e6e04d8266984330840b48c1e8e8f1d1c07b88310eb53c2e02e8f0b0fed3dc67b887449f031fd47b8c8470fd11de642387789ebb033403b4f51828201da7a1c2bd07113cd627d8b809e4f0b3416580769e3f086c1ab833e9e2f186c14e4ecd824e04d423e4465867e3814270445d88ba19942324e9587360e5c22d4e6b8dea18847ae4e058f861f34403482d8dea1aec30e871e904f1bc41b38f72893f1acc24f43378de63a520abc3371562055c57885cb0b8e170c1bc834986921c7a3f6c80109020ee642787ec866f3d0c1dc8ad30b92171c19b84f310cd0cde19b8aef0bee2ba42fd8add157e108c30385df0a4217fc4eb821b0de217044138869106618a42b88ae50ade20b441d886f0b8a170c47883a90aca1a7c35d8f2690cf110427343b9957e219c56483b909e60cdc57783f30bfe275c10d85fb15ba14842fb8ae90de2177c2e285c30c0e108c47885c10752209c43488330c5215bc2b88ae50d7e1592433c33715de0fcc2ff89d7043617ec56e85210bee2ba437885df10ce2bc47028abf0c0e108c2e086291e2e209a702c3b909e60cdc57783f30bfe275c10d85fb15ba14842fb8ae90de2177c2e285c30ade15c457286bb0aca0ea455f88f18c0e108c2e08f9b082d1ff640587e687730cdc57783f30bfe275c10d85fb15ba14842fb8ae90de2177c2e385c30ffa15c457283b91592219c57886bb0e390ee619b8aef0bee2ba42fd8add0ffa15c4572856f0b8e17142e188f11f16) (ReplayFast.packedGroup 6 0xfc428f8421082d412e5988319166a38ac58a906109e6142c58f8b0d07820ec473b85731652409c8254e2b8d4613cc2868509161a2ce458f870b10da1f5c832904f1651207e27981d31662148c40f8b150d5e417459c860b0e1621bc43587e5103a216c58683c1076208f42aa81f51c56419e3458b369c57245c488891512260cb41988edb153a04740598def1d7635fc09289e902e23f2c20e8e2b07ae0ac282ec4f30a162c7c82e8b0c903f143428486b909762c3459c8b1f209e207c10a85a4a0cb1a042b986cea0c708ac7635061842a16a282ec6b520b9417e26286e0a0bb183429186af07621fc411e856f20b7131440fc68f0dc11fc61fa84351032207c20987fd0fe2138420f817d090117ee19b85730bf62ca282cc29d053e08bc0f347998f320172820d05509b91f0e1b687c3067d3a0e04480b0907f38046fa86cb1ba1074e41f81d300e241047c48f73097a2cd42d48e831d114106586806b0a062c5425e84310a3936be6b884731cb520fe0e9806b00e22cc4586883f166a16a48208b1507820ec471d8e770d9639c409d8def1afe05c40b48daea0832cc459a84f30a1a142459c9041163d415e3498b38a0ab3c6c381483f9662074c26780710dce169434686e50d6a2ce4305866d0ade3dcc58a86af09e6148c586823d1e4a21b441f871714aa0d841b68aff20a708c47545051840207cc41d5045822a1d7c39950218d323b2a7b9c6b900e213043738f730dc9074e0e99021208a2ce48288b150a0a3e22828c1d32042411459c8de51d66411459c903320a22c7c22380e909ce12cc0a7811720121262828cb0d209f1a4c825cedd166d411681d8b1502223e22810cb3109e64114284850b023a2c5459c8b0d0782182c38583b110de35fc3f28def02e24082822d04520961442826cedd1e632cd45988b290b421a042b98f30a0972cc48228b39163e379459a8b0d09e64106385886f1fa24104824c693166d41160e9891712264112823c089105141161bd903d071136be67e8daf208702240565041887e12cc19b86951dba116c2ef8b29207f0e7c34085730a6540f615d82b700ed40ee3108f8a9f132c345988b1507823e2281cc37b0c421c8a81bc2d5068540d62f786fc9f231af477041d383a62c3427984fd0a06141c58f8b1516723e2c2e88f90a0672cd45988b290b4215cc74450278cfe40662f784f1205a3c6c37e41d383a6108452a8b31161a029c8138b392062342c2868b1507824062818c0cd015d40be3f28802a05b10d4278902b87e61362813c3750d523dc605383f10fcd074e7b881d30d7a409c279871d2053174458684fd1f222c7a813cf7103a61434812ca55161a029c68580b1003602246ff81171b6e05a46c6502399a205cc658501d8416073280dc2130b493f3e1fa84d89f970b1416080769e43008c08b41d39672074c759c507161920e6075811683a7295459c83751ee22cc441c886f10da3c4c40e87d71f962cd41c58ee71e5e3acc59b81d31dba2ca20e9c6810ae6074a759cb3514aa2ce41ba883910da1f5c437881d1e2619fc0e98eb31dc73f3c59c4eb394aa2ce41ba883910de3c4c3078f211d06388c245854f1ce9074e59c86a914aa0dd430789111c8639fc2a985510d9a074c09a8ee31c02343406280a71d65404e1f984dc856301743cc82b09f9f14245868693163d112e24c84970896045a7e5cde51ee13ef62848f91888e139a7b9c68d0b493dc61c58b3114aa245c7b883c1161a406c05380cb19f93dc68118b149e7f087c1a14f3382e237ba798c6af0aa21b342398d8e9e5f084c2d44f2194aa2ce41ba8d8d1dc6342c0b88dfe9e3f1f8c1dc847a9e1f032c0574ee38546245c489809f019609e403b8219058227a2768ce210a9e39c2741ce410d963a0a760c397077d04462818b0c821b043408887270e653ace0208f7088cb1bc423248f187e223c22b0c6ed0ac13a4e3778f209d171bc477148698086404a42ec5231e61215e2168fbc90ab1bdc74545458a4e1512427c5231e7d08f6357823c909b1bdc79743498dea0d22423c6f11d8121161b38ed0907f1bb480e483b8a463a4a41cc6ed1f9520c63788eb2905f148c7e7482b8de23c7a412c6091e1d0466022811890470d8c79948178dda3dca299c5210a6515462918550836700b40d941b5805a06d20d8c02d03610e8601783a0812b00a404a4115807a045207cc02b01f102a601d80a883b300fc0ec41db807e076a0ebc03f03ad03ee01580fa836f00b40db41dd807e077207bc02b01ed0ece02083b2876b01041da47138dda1c4a2a9c5230aa5203e42e880e8e9321a43a4481190d2205a3d2c8690f491cb6418872c8fa720c43e9477b90621dea3a7c8310e9d202e41888248f2f20c43cb472b908e1caa3eac84710451d8e42387628eb3211c3ac47cd908e1f523d6c7cd0f591e8e3e687a28f0f1f343c3476b8f9a1daa1cac80b07291fc640587f08fbb202c3ee476990161da2404c83b1f21067641d819c8ff720ec41c47d7909e21323cfc84f0f3d1f4642788108f971f2c3fd47cf8f961f5a3e4c8090f911e6640487988f0320243c0477d90121df2394c8570e511dfe42b87d08e4f2154393477590aa1dfa32fc8450cbd1d2641f865e8b8320bc2e04743905617021cac7cf072906763ba819c80bb1d2402e47418e860172399c74100b9))) (q (q (ReplayFast.packedGroup 6 0x429279cc7210e4619b479c50c78d6a1c82862c5f10df9430e35886a717b14306053884ea17f1adc2b646918d6e1a4284fc377213d42f61bb90bb85660e1a85cc6b90d2142de3088ed8a16b070c17e50b38d6a1a42847c2d7211d41562f790548d231a4419686e4a16304dc08b50af85b23b1a856c1c30a8d42ae35f8566a1531ac40ea8ff31eff3dfc18750a782fa0c5a852c3590e05428e29186b11f613fbe1b28b7480d301a47f750a18d3a041c230509f84623c0a84ec21b06ae3d5284dc0a70c2a09e284cc11f1ede03b41a550978e92216284ac6591011424e16b849ea1231a1c568508f85a62aba7ccc1131f313b163488ec4a11b176c133508b82261acc7cc508987ea029c30a841aa10f0b5c19e508582760472841c36f06ca299a840c20703d141fe3108231069141f603783a6a0f71a74083845ea0f31a641ed83a6a0ef117c22e8699074d41d62599073887e117a838c69d060141be11a8ea8a0db0b64180506b8386415e2fe854a8683086c16a8340a0671f5c3de4eb38946317e18c86d0967308ac7544b0d85b219ea54ec32900ed295639d88710e2516c6350867f0b61244e435885b0df924462f486850df9164e04580b0814b02942c9904d16723acc48880a50b26413459c8913163e40cc332868f0d3a2c3459a8a9d09d21844350870f10d6055442d8aff06aa3a6a489c91120ae40ca488c0a50b26413459c8eb30b26244458f8913166e3ac42e488669227244458f80a50b26413459c906b166a1a8462f86ed122e244c2208b0d09d2139c30881450b920fbc2ed83fb07f21c3c2f7886b1d3a05540a7885b15fe009c74d836d1bd20d5410f89e9153a295415981b904c524464889057961a02942c9904d20ad1c2635b8708a0d7164c833c4c50a31413635d861d0e393a961bb90528b633a9426c85b10b6e1bf4269870ea07f0cb43714f639ec611f2771c7cd0fd12c562b783a90ac91c262c5903e8b272c342c98ee316721c24819867d0cce142458a8f4710d6216c34c869d16522a742f48ebb0dfe27a41aa8aff1ec308ac0aa8ec68e132c347718b390c221bb42c984f3209a2cd4350870f10de1c242c98b0d1dc62ce430884f3209a2cd4350870f10da1f5c4378f130cfe11047b089171226128c26184c720d61b441b0831907160a8c81e8fcb20cd41ae25186d120d30c641c2506794aa27a4053821904f13d8628f845b08be0f8c0818107086201b40698f60a0c3028c1f88425083541760dd8026a07f15942b585c30c3e3d6c81f81e2a09b2c347718b390c221bb42c98509162a3d1c437904d0e132cdc76e8eb116520fc42f585c90b9617fc290880913d2086c3848afea09b2c347718b390b26142458a8f4710de3f44052904d0ade162c59485e90d0a14cc1cf84c5209f110422d504d814a1adc82f504b89a61bfa824c1a303890d3e0aa834ea07f067c2a350338d2a2cda798c39707753b8e2858592922b1bfc767833c8b2713cc58f8915162a164c3478b350d2a3b8a2c9c915163e2c542798593166a3af4771d027166d38ae10485aa9663196c4234593922a144458f84f31222029435d859316622ca458a86852031164e26685930dc12cc630e86bb0b161b8c2b28567040e0eec0128ee503c524565868b1f0a1a2ce448a86952091245634989119d7a2cda2fdc43f08b5166e0b48d708a2b0dec416419b9be637bc2088cd0822308240f140a58bf602940888073161a14542818507162a2ce422384b91f161af42e8819a8a2b2c3405281111662145458a83b11cea0f7c48845158bf602940888073088e12e42cd903309ce14542e483e307ba0fac7658661089517ee5868b1f166213f448a8b351c562c5481385fb166d38ae58f84fd014a24548198e2b209e2ce248acb1f09fa02940888b31099a166c58a83b11cea24461ee8514872b104c26c419b893620e427740a5822201cc0cd811d162a029459b84f316622c343068395166a17ec58f850b16721c2c437886d103a1f5c82645fb8762183435785230fe217ec11e4395814a419a0cdc0a5166e13cc0888b311226143425c8b390e1621bc7e88edd165210fc34a83371fde177c22d903f166904363408532814b04440398ee3162a04740528b0d166a13cc598860d0986409c58f850b08822ce4385886f10da20743eb8f310d320e9422d40a589e62cc47718b1520ba2ce4385886f103a1f94438860b022213343578073023a1bac1e28523122224545868511076208f42aa81f508821a3c22d839f07c60f6c2f783f11ce239b46bf8809083e1094235819b014a0e540864ee38a1a3b8a814c81110913fd66fa8def08e6352a2cdc11112263fba2a2c59b0a893fbe35c84cd00ea01cc037843f1fea3bbc1f3849d03a63fba7c4c08901551ba634784c90dc9074e07181168223074c0888eb3167104460e986e90221207e42d884a8dd3074c40f90291f15074e59886e9166a1a8c40f81d3063240cc7c48e2b16721c2c43687d71dba2cdc33f86d10946146267cc0a719f11ba640f904b0dd23e22825c6e90223044458a46e9903e074c25d86e8a07703ac812c139022d1ba635c86e90272045c2258023077938ae81d8b0d14aa4094053806b015e342a40fc1d306322cc4279881f166a1a8c7158b1520962ce4305870b10de21b43f287d720ca2ca476e8b370cfe1b442518b0d0762) (ReplayFast.packedGroup 6 0x2b8a479ced30f35202e06182b084cb083c132479387c60e9a399c2c3042a18fa36dc7290f25161e0f382988ac71e6415544ad860e0a6224ac7750e65123e15a863e88af054c0a7802683a718143508730820b1a6c8564003807a000c658404d9e1612a2025c5c30b960a72001cc0b1812010401f8cfd19b6012c2ae856303a6000c37086e309161b6a001cc09181600fc66d804119fa012c2b181d301de000c0828d028007115c2978003007e336c8a78cdf1812302c0208cfd0096158c0e980ef0aba34342a6804f009a1b2c2c3880b0fee12b48e0811a88af000c01f8cdb229e337c0208cfd00961574686830719aa115c68186cb11e611661738ce288af00fc66d8c091816010467e804b0ac6074c077810483a7010467e803f19b6012c2ae8d0d0ac6000c6058c090cce1a3c34c914f060e337c66a81d31a06114c22b8cf7237232721dfc5fd1d95012e01f8cdb008233f46058c090096079c01081a7077e123c779811a877f010467e803f19b6012c0f38021020a340c7758cd500061a3c34c914f19be074c68683e10b4d074e34c868f12ee1b2c67b88f308b20bac64e4105827644ca025c03f19b63bac66a804119fa01d4038804b1a06122c1df80230235012e01f8cdb040e337c1048d0d00e2000c25186cb0dce23cc17581d31939000e0208cfd1812302c001869d092a03bc08b803f19b63024605804119fa1a74001848f034e122c038895103cd000e01f8cdb008233f400189a9027204ec7798cdf1a0615743658d0c80070b94001804b135204148e08c9d0fe61d5c07c49a9a37e1a7401f8cdb008233f46058c0913514706025804f027612c468144ad808233f4025804f08ce122c2568d02a37f041c0208cfd07be0f6c039869d08c210fc8dec445023525de365853112ed46e6175853111cd26a608d802301de158c1df448f891e125433d4951808233f42488d0b1812302c24a80ef1a0600fc66d855d2372413468689510d96409466f49519352141c4a84ef380e601c477951bb840e079a8dcc55d0ac61b828dbc19f038941be16f906e822315b40888564a36b152c1078ecaa2d71a048b551b381a60e1a8d8c6390c6617727a0c6791e8121562ed8235046e21528d7c43509c146b61bc8704a3570b1c31f51a98d5a1cc28afd15f1091469e2fb90e8a0ab40b427890548c8f412c38746458c8e170c322423d8a4608f278dcf1b09bd469637e8f1b1f9d468e1bc871ea3431bf440f86cca33f0b4c3598748a33b04e408e50298a4615d43679029047920464088858a33721843fd86289e8313bc1fd8f409fcb1aac7f24fbf8e8a3efa8ccc5fd04cd465e2bc86cca32b0ec46bf519390da1f5c3665129845208b489440e98a1203a28c8c0bf055602547d48792a31f1b348c6d0290aa1462e3eb8836a3131afc2b251878b12185c31e51858c323e2a8c1c50b0e3946061f383a6a2ff0ec47a3850110de45f63f28416a2f7193c324864d0cfa3ed41dc831108fa0c6425186e4a2f3086c19d51778ade0a8c3155175833e078a8acc6050d4215e48ac8730a2e70fe41d34ebf86e63afa8b8c66d05fd45868b0886ea2df070c2fe8262a237446c436516d8af214d4407c80f0d9d45ae2bc8532901f203c42551699d321cc28b3c2dd01fa0c028b2c44120f5458e08382fca2c31fec315515f9d321c3a8aec68706aa1bfa8adcf230e1d42b62fe90aca2b33c8c31451579fe6075441087ad062d1b6e09c86dd0db6046c077c0ef01da19ea85fc0d901f116962d290bf0b55455616f82351d8d1d7607c83230f6e1d728a9c1bb22a317f42a3514f8272081c199405b8aae0ef202bc6350c5e1772029c05b00ae014c3fac7f5095145361f3913c9da317d42d347258c3a1c92742ced11d09002600481d6a2970f841e051498cc219ac22f51478dbe16a2796c5e31e5945161e68744a28717242ed8262a2830ca41c1513f842a0fb436f85aa88a71144229867aa27b14ec1d3511d8192447289dc543074d44e6078867aa26f036407b46d98db216ac21783a700323e0a89ac5430b5544ce245811aa2631b7c199512f8e9a0252896c0db01ed44ae3be875c84b317f42ee82590a8d44a616e8026a24f01ec05451258102032405651238e62448675c833aa23f082c0e44f2d9e5a1bf27c1c0371f054476040809ca2371f5c36745b189ee16c288cc5ad0e61195e32b833a9e9f1aa47af8f4f105d445e10f82789d830f6c76051158fae21b2889c1990361444612d81c68ec303e43ab8760998b05f4662510f8f3e0bc2851c2d3214544361be82311cd619b41a8434b86f20d2c7b5866d0ba61c7a885c6a10e2541fe1be907ea21303ac08d510785a60c42882c2192135440e0898310a203174c1a850ff8bfe3ac22b0c6130ac143f60d786890a6943ee1b98816a1f30b4c7d850f78b7e0d0a87aceb7108d43ce1ba8712a1e30dd4878483186aa20c2878c6131ef543be2ff8336a1db0d7c3e4872ea1d71a8c7d850e98d2e3ac2873c369043e211a872c22704cd438e113829ca1c306bc17750df8bd217c4510505f8d6a417a86ec1c30609436e0839070a1b30fd430a841ea1af075424f50d58f5a197a869c0a707e209f4868c73d0b81433e37e84d30e2543361c5838505660dfa74bc68f05b23a5a865c3730d5a1e4438950c9822604746c647098d1a1c22852c6870be2)) (q (ReplayFast.packedGroup 6 0x1aec2b352b38de220044038fb10ab216f41a152b18bfa06ec13152af87621fc411e52ad8132058a667cdfd199e06246a452638452498a955c03500620982954c15901ca059a953c02302b1437607981588d371a6c86e52a584c2056c17e50f98d4e43e2951c6bf1ee94a86067809ca53f056c134529d8be62022663ccc7031234f26fbcccb1a8a06246fb529b990231940c48c6e9f0b181c7c252998aea18aa7a0c575109d215642a8f411d8d4a5e5f18bd30ae62f6a94ac57917bd489e29186b103aa489a949c7fb0c594a460d582f2a2db17848b6528f8c1218aa946c167019e403a945c56f0356151a8c6d18d0d9d4a2609d811aa4c349842735287972e2f1c27a8baca50b18342aac3b10fe215527adcf5b0a8e3a9c2a552838a9646d40e25281903a15521cacfe5086a13dc1ca886aa4ff0f842d5527d858e49ee2fc8642a4f3087c16b81d5061e09dc93bcf130f5545c63309170a4eb3f443fd8535048a18aa939ccdf233a32c2938ce830162022c763526fa33a047409b8300a4db0b5c0a584351daa421a935c5b90e6149a62f486850a69113e226845709d213ac227926787f6009a226c44d07f2139a932c027009248f2931c1b90351498633a85dca4bf0b64831525d8bc215e47e887fb22d6100431440fd87f20fec22b802701fa058292dc15b09d9496637f8ecf1ea943461fa90d12135495e1158262a48315e488dd11b03a53fc60ea8ff12481495610a85aaa2c318142f081d30af24582929c6b50e3d3dfe0ea8f7f24a315cc7f9524f844e17e42ee524d89fe052c7bd87130b7216dc32a8464a4971a242bc91fea0830fcc2789040a4930cdc75e85c30cc21c7a923c50b109b0cdc2e4884c86e30dc48ff9245a22a074a3c3c78710c9412e82587309f4710b47d15243a2ba3b3c41852418ae23fca8bcc2d506a645e28ffc31d0d4e1b3a869c61521a5175e2eb91fe9227178c489523b8bc648ea83cc43f20f1462e0fa918a8ebb04b43ae46d987ca1b6212cc52704b11fc627e87f091e317944784e9387e63a4a8f4c6a123d13afe2828ebea2ff18448bf51578d62455a3e1c4ff0f853dce0398f72a47f0b5c91f523d8c3a48f28d4c60523514876109921ca42704b4909520f87c6483a856c1ef21591cce2fc8732a28f08548a350658d4641920cec5250339476e10791daa433083c90c513d87d644f2900c3eb2401471e09b91c6a26b083c89a5131842a44c28ebc20923ad444e0f79112a2d717848b5405b87c2016a11ec60d0479461e2fa9186a24f02d4893511184164442828c6a920a1437e2f190dea16f141c85b483b8d5220ea417c6a9105d208e3788822a2eb080c8ba40038076000a392c6bb0e4941ae34d906aa0130f748044f0d833e3c32784c3db1e113bfe01a8efea47f086c1b3833aa47b1aec08851ff81e602440ac4913922646a216ec2dd23fd48ee82591a8a4733c4484d5237856a4392844c4fd21113e3e35a8f8ea46b13ec26e512384560d261bc83488b5b16b42d99122a467029c30a83750a0e1c5c4378f130fca09f42df841e9ea308447a852318c3e15a2917c3a7003e0272916c20b038948ae1f5863b2453084c2d5522790821e9c187522587ba0f028edc3e723b515ae35f856aa44700f40948744a44306640d9521f8d1a151a90ec63704ba0b3a14ac233052a023290dc0cd208548662a181c8a42f04d43a2521581963e22909c2eb01f548463128430a41f00dc0688077241b00641d3520b8f2e1dca904c0d101393b5e1098ed6a40f024404785dca40b1a6489c520381a6084c31d82cea40318ec79751ff85b6009a8fec025038d23ce47982f0a0f3452422f845d20f21272204c5ef07e613c42044b0d8df22c328fdc28123f3032c43451f787e210228fac6650cd61b922fbc3dd07790a7e2fb8336852f0a7c2e982968ca3194c32885c0a3e721cc7bd51ed8a0a47b28f8c8611fa214da8acd159221213b28f7c4470a1e139a8f6d0fb1d7e1da44384f17857a3c5a8f5c0a719fd47a633f8646a3cf087c422485d876215cc42e5137824644da257cf9f0fee12ba8f2c0c51f7d44e62fa854681e703cc89c51e3805e0f3c7cf51e187be01da8efcf6508bd47761f585fd0c6a16aa135c0cd0159098613085cb04d544ee1f3913aa3b7150c2d351d98eda0652898c1412261475e2ae81e6a3ab0f741dd51d3838a0efc0e451d187c20eea8e7c21500ed473622084eca39716542fa863ea3931dbc0ca51c781c6046a8e2c2150715470e22084e8a28b01048a240118022005403b400f801e004c03b42fb85f60bdc33d512d825644b2042c085010e17728e0c489237d46de10191b68e8f00ac3a3412f805604bc1ea8746a37f04ec88451bd8cfe1bfa140c281051617728dcc0d1010e027289ac3e722691ede02e87b70645462e01f83cd0a9e01743c081da9f8704bc07b8fc30951456624691bca29f03ac795513383de06640da511f842a08342a34f3187b63cc276bc0d31dad3d261f58430987b00bc1e88f9e985b02247a44c0d981a30b461e82ed181d03e6174812d01f142b6176911295c703245714f0b806a00c413447b59f3e1b2c3da8326985f01f404a4c118a4e14b488f4c0d985e30441738c0c985f0ba41758c2e9de73bcc3a04bfb817a03145fd4ef38eae03ea571c081015526a68c5862a92ef17848ac49518ae6) (ReplayFast.packedGroup 6 0x1bc49cb886d1f6a1f5c96e8bb91436148434082c71f620e2c18c830f0622419436886cf039e2efc235856f25462e8296ec3670e1a1a9c16b833526920c641878311039e4b7416385f926264dbc1bf52dd9ef20cd4512868102264d945094f5f9ef21a9c96e86990bea00dc10d823b06ce0b5c5c8886b1d6e0d0c0a2816102c6041c081938b088213b49c685d12372190a5c8c7311ebe18449a182bd17214b7610d8f7906ce0b5c37885f3272e21bc4358eb722f20d0c0a28161020e2b0456f861107e24b729cbc82709e64ddc80153958cfe135e2f784d6a6df186c97cc22725f20a6a935c36705ae086c2d790f510d5433e353936e972316d45c845af89fe209a26bc4f1219e40d42d784d710b23a64769926aa3b30c440c98727064202dc8ec532786ae4dd2421c7d7108545ae16b9326a19b1a041b381d310d63adc43786050bce45aa75ec6f10c26087c40446978d2e3af2421c5210d02210c86653938d0647fa93ac6f10436179c4044c5f98be0e2a8cbc427085201328b5d275247d43368b58f9b073e128c22d4f9b8d02465a1f2c3e508c5265e4cb899b06ce1c3416b8335172a42dc436886b1f6a3adc9c88a2d1f3614245d5811306220c648664f9b8882146428d844f09ce0fa426382290b9210c47e58f9aa723086c8bc834315d64e3e0a28ec8a71b0b2c16692a10026003c7d184c30a3d4e2e50d917915a94e2616b83431046086c4e153878226284a9c2c11317414afe7c98fd5085a10bc10a92bea7074d2c1885381873e118a99fc32b1f4543a675b933e8bff17fc874537fa49e403414d524d844e098a19fc33f1d7249329bec43f096641ea2dbc55910e61f0439d843509ee1c5c2db84e0a6f7126c35f8f08a653156443987bd086a13dc9948fb0a6f3186c14d5377896614629bac6a70cfe16b29b9c1d30e6218445035371805a23dc29b810512f54dbe0e987310c222e529b6c1d30e62184455e536b95aa286c98b8bc4a6d3184427d8716a6cf18442808716a6b349f431f85911f454d0e30993588b5b0b5c1b385ad0dfe4d0c82553658a120d9c16b870d0d4e03a428c9349028a128c18c86d11096212475b8e9924d5019e1998067027a4a329adc227053512e6284935b09714d8e2e485d10c7d4d8635f861f0acd4d7e036806b06654d7612a825d0bb94d6e069851a8973142428c851b097210c29acc61114e94d5e1bf8386a4d749ac1a15355844e4aac2fc861b1f263f541319007041e3e8a9a9c38b1e0e0e129a8c6170ad14d3e1bf9312a69b3cc42b443b78b1e1afc30b83b70ac94d2e18c838aa6930e2c1c29347857a0dfa8f3c2a307153c2e30991e681fb17242ed8f0b0ba20acc8a19007037203f296cc6cd0c52128c96c5105854a44128ccc22b23314d1605390d8a20f0c7488352f5a5ea4ba2825c5ad20954d0e42c85b91da63cda9a0c1131b093a367898e8c84a308641528250a62b47fc94582f2a313187c8c451699d06341a88cc2d7068503b6076811e8e070d5c84e8ecf0e0516d630b93148b5f44642d785b522d21bf299fc14510454cf62e8829aa477181491d52758af249d299dc5e30df9434e1b7852321a54ce61088f00a66f01ac167533586b24b9a887d10f10bd4cae159932aa62f4c5c0e9532386ce0b5c27384ed09e6051499187128e67083479d8732962b0fc43148b15082d4a0694087eea66740d42698f469f5b208c7d68ff2a66317d431e532f8c363f5414b820920b14cb61ac904aa62b17d498a49138c0a244a402c21f1009434e0ea90d2a657089c8b753298b6a1c5a993c21b108d4c96378821b253b0fc494e53239d720d0a79ecf3d04f907a610481e8a64307549644ed58b7e16ec76a8846a2331bac4208fb110d6217c88c531f86ca0b5c0a592b2a63b1a847ca47398e723f9298dc36d22f13e4e15e8f92a633052c37890e725661ef495b84e0a62f21ac75b9178a62b162431f48058c2a0fc440252cd87ea4b32989c2c7070d4c4615e8296a61f17f4183530d8ba6099a985c5f51d95446688c86fca4cf113493384e6a6131844283870ea60f17e4133509785aa425c8ae530582020bf2981c16102ce020c0ac5301a40e057297fc36924854bf6892815ca5f70c1c14d52f9a24a099a8f7d1ef0ba24ba271cce4d1ca61b2c71c52f78bb60fe41fd8f0b004d4bd62e8844689df143c8c24447888e143c277486390c640d2979ce9903a54bc630285e3209545a68b48858a5df338c0bc8dd4a49f186c92744498936126422483bc9e971bd43108f4aa5db1af42878720a5d737d468181711b094ba62878f8aa5cf029c67152e585b24b826eecceb1ada05c46ee52e3828a0582970c37d20a5152e30e8564806f00dc01a854a892f1af424b52dfa23a0572875c52321d51e8e3d18864a5bb148440452db8b7a196c19d52d98842145a019c0310066057a96bc3d70e89440e3599102a5ab15bc1cf8ecaa3a70e7c8e952d38d6e1592968c03f007609ea967c3f110114b3630a8808a597011c024856ca533180c94c440d87e610320f2c19f03c94b2630185750d46154a963c15501d14b162ba86a30d9d4b0e303862a85c7008c01282e2a3ef108c8fb52c18a46183440452bf9e02403a95ec60725714aee03980710b554ae62118628a56f16ec7d8527f8ace49fc2b649a98bc215e44d4924aa4c70b6c93152b58c3a)))) (q (q (q (ReplayFast.packedGroup 6 0x74c435885b22ba4c9c33f923b10de181437880e108d6051419c816302c2041c08180ff139e110407484ed1396045c4e691b90b5e108c0898c1688d71a641b381d310d63adc43687d70d4e0b5c3788f0b068616f42df822504463ec4219846b020e41ec0b0816708c6128c018808307461b4404e831900be0b74180446b83a621bc3fd87e50c0a21fc44089b31396108c7c285070c52105c3f3856f0b0615d41d4839301720aac4e991890f2a273419fc4390e5503862f1836703a621ac42d915d264e19fc4368fb510de3f4435382d70de2038434e937d020e210c5068161112e226424f814506ce074c4358eb710da1f5c35382d70de23c2c1a185bd044a088c7d8843320f6128c21c84370da21b34397831f0aea1e040ec40e191462742019c36700ce074c43687d71f6a1e7c43787fb0fb63de435382d700660cfc34c85fd01c205140b080f508d60c74341931488d70584083860515aa2b0422091c301d20fc42f284231f0a13b42798acb0fce176c24f82710a6903860338033067e17f434c8f7906ce074c4358eb710da1f5c7da879f10de1fec3ed86050d4e0b5c3788f0b0686085c2d985bd0b7e14d418e868323fe43e418886d10ade160423580e10a8e3f0c948453591da17f434c8ac1148e0acc394433f86ce074c43687d71f6a3de435382d70a6a05140b08107067e0c749258311177203a40898ba48a6b00cc1b381d310de3f444368f790d4e0b5c3788f0b0a6a0cfc34e884317722284541453585ae0d9c0e9886b1d6e0d0c2de8f0b10da1f5c7da86a70de20c74341924b23fe43e49628311061e1b44541856f179e11ac0e7936117490cfe56f833f158100ce3128f7906ce1c34361833511de149c34c8535028a058c0b08033020e03fc9b586f7088203a4276911d0b92176c2e883fb07f249ac950809d0706017c1bf80270536069c0f086c10cf514d61b381d310d63adc4368fb510de1fec3f2860505ae4e241a185b30b7e086c5058507084614d2477c36703a621bc7e8886d0c0a23bc10d9317219a21149c78ade91df1f5c35382d70de2289492588430d3a2762476c10522ee45ba451c67f122622460e9886f0c0a4972394c26304ce06ec0e0809309ad14d631484170ade15d41d48a29246246240e7849f1425135e2118629081615bc8e9433f884625da033c067067e19fc1b386a705ae224426b870d066a14d434e810702c205147858729044e0acc8b788a12606008c222899891430acc113916f020e059c04d80310d3a11048b289990986131c1c5801915391ca60838167013600c453d88c522ca130c263837f1f96450403b4535a6ea0d5433f83670d4e0b5c56888ef08824db455e886f10da21ac2838fd11f6a216c3948227056617bc81a88a301fe228429a85fd0376099c97b925a9143098489288a08a6b2b6c1f881ab0a6a14dc04f84010fcd228e22088ed11de05840b39125114214d434c81bb08c60e8c22b48a1844e3cec8a1829b1f7a073c24f8ac68a6b2b6c0d583070a6a3bc44a84729957a18441b3870d0de20cd4521837f043e029c99183fb0e51224619f806726ea0d54993867f06ce1a9c16b86f113aa4df40838a0f02c205144508891142d22860838161028a4df450788a111461a9c8b28a0726e6128c280886d10e2044c8f68fb507721f5c3b48311032611fc3668321063e02dc1e68fbe9333117c231899789860e9a033c33f0cfe0d9c35382d709ae019a448c43509ee4ca49598827a1ee1382033c067067d1ca60588c050b5d019e9ba8355264e19fc19a8067058e17e4989838b0e521fce30d822726aa3f5413182670206131c195912508ba0a6c0cf92188e531c341bf40678e1a1b0c03382bd07160c6439489cf112a22449be8329065614447d1851a8e530d9c35382d726ca1ca44368fb50fae0c4436884a322ca044c4e6472986ce1cc441386110a0a280a033c70d066a1ca41bf9349070e0b2c033810722ca0cac0b08167098605140188f271e1621f2394c9cf137a041c9718f0a8b5f17bc967433f9ef20d9c35382d70b5e26544cc8997178a3104436886b1f6a1f5c2098eb727220fcc19f84ff0296211c27082250446193421e843b086a1cac39487c50fe60d7c18e91ff06221b441ec810b095131061b390ce932f3de435389969723044c65145af9ebe3de41b386a70d860b5c2d786990bea2e4401b886b1d6e3104163838b24d605840b3814501320d0c10b916f04c6447c0dd8061098e477a935c699020e040c88f4c4185ae1b0c1b38f790b5e1a9c5c8886b1d6e49ac43686990bea00dc3868335115a31049c492bf2691310634c86a70d860b5c378814502c2041c08189d9223e0c743418c411c7e13547d8526b8d3217d401b823b04360d0c0a2816302c2041c081911f271a0e2a88fd11f066516be7bc83670e1a1a9c16b833524d64b7430d82bd0b5e4d2443683191f6a1f5c1878311039e4d0c2fc92f8a6871a9c51293870d0241943678a290ade4d8296ed26b1ef21c34353833525ba21ac75b934f05ae439c4e152dd86ce4d0c3984f5f9ebe3de41b386a705ae4b7429385f5172221b47da937f14360b1c2da838b177e0c6418781cf03aa4dbc53f537f9ef20d9c38686a705ae0cd437b934906320c3c18881cf26ca4e1c163931306fe186c113937f1f254d962849376a5bb3de41b386a705ae) (ReplayFast.packedGroup 6 0x2d3c2208b430a162dbc3558f4710da1f5c7bc8b6d08fe2ab4435885b1d7627e4496851f244a210c23984690dd624ac5b591c7183643e457e492b969e1a3c22f8afd238e044c1698c1b1afe11a44204843969e24bc4958e710756210c5b5868f08be2bf48e39340908737d436886cd06320804173813115060e2c70682c7108524b6743847916b2142c5b78509169e2d0c7a3886b10b63de45b6847f155a3aec4fc86ab10da1f5c49689310946130c26284c716d63f2c62f447f88f22d64743850b16de14245a786ab16863d1c43683b909e645940838ec90946144c0b391c115fa4494089847f196236ce2088d8294cb1a1c5b58aad109313148b2447988f22dbc7bc8b6d0d262d0a23cce871b66051485a885910923de45b684f3125e24ac2868b4f168610d41fa84e1100620043f283b920be299474180a7211243646688421018a0eac28f84a3238213146588b6b024a11e433f86d10d9a08047df505f9dc20dec335869f15fa42ec7cc89f909463aec83d8aac9b673a1c86488591d32417c7be8db309e63de45b684f1205a37ec26c8b4f02da1954286871316dd43368928ce2a1933de45b684f1206a1a1c7648aac9b673de45b684f11b6542d62798f7d1d32417c2708655086a2d3c2868b4326122dba82fc3f516853a1e9bb8e8716de417c85a84c70a3142d65a790c915f942be1f591cea0db029c656505f968613f42818b5923de2d3a743ce8716b22d0c28391c30882139c9bb851b0a3237fc80691bf20bb342c0b88d8c9d0f13fc7bc8e8716d941563558f949fff131428f4fe18d421c3a2a3c6990a8d3ee634c86b9096a3ffa13fc205034a09fc0f1470b8c221c2c4378faf8fca107a7c2c2e106a13d7e0838f538d3a0c1279ec319187d325e0a290ae988313e480c4c3f820e305e34e906c90c71cec4314c15886a13d47e74ba5873e03d42314b8b89ea4152520c10720d6290434d83a322512b6e06c874695b30fcc4044ac58d564d9a55dc5ed21f92ade1f69146953b1a3c82f48d986522362541c2b3071529062fe810720d6070c134869b0746026416e4a2985664932505c06d0b55274e2f690fd035e3f824a8c50b207123be28585c30b92239e8c1866b09cd23961c582c7201d238e1c5864306524cfa2a5c6bb0a95236610782fc8e670b1c39948d786a628d2451c1131ae11cbe039872e9143186493e488184160e2a43fc16b222d210e1058df51f7e02cc05e82cf04b6325a413c36506851e0e16b836502d20d0a3c0c60717351c0e2f887028e5f01ac218472983aa3cf492845bd8c3a159c2a581cf075209f420e87fd0f1d14d639e827c89af14348c2448f843e0cea235c5e51f090e4e1ec804c86bf073c9b0433f820e42d219cc22903c509de1cb83a683b33adc209882681c317e430d848e80cf181431440378c224a72019c14502c900c6018814b00620d9c03381d310d63adc209886f0ff618147bc82d70686085c2d985bf006609dc01b864d0d021a0c27084fb171623b47dc403784ee00cc16b836700ce074c4358eb70686086c11182250b7a16cc19e8f0b00621a9c4368fb5006e1f5c7bc86f11f6210f421d843501c20c748ff92c506220c3c36885830b0204a40ec84a90f961e0a070c1d310de3f441af87c51f5e1cac070802f0ade4dc213bc2d706ce00c4353939480670b5c1b3806700621a9c9ca803281c3074c43687d710de1fec30286a70c521b3488d83d5064212a2019c2d706ce074c4358eb70686086c2df84131ef200cc326868309c2276427b937d142500ce16b836703a621ac75b834304363de44548223044a16f419e8f0b0d4e21b47da80370fae1bc47d8843d087600cc397831d23fe1e04962830f0b060762019c8a9006500de01f803d062d00ce45590ec80630d9c03381d310d6216c019867f2476178c489915d01c200c41c983390d8617f40a2816124d603fc08381630132024c34c803706ce074c43787fb0c0a1c3413b88e3067e0ffc314856f1d96151c1d1905c867f1a641b381d310de1fec3ed8605067e108c55c433f8c524b54205427782c203fc08181070bfa1fec78986f1066a1104276811707de176c2e8880904ee0cfc131838303760dfc80392f684ef09b41bf8383182a30fc151830b04ed0e4e0188067006603842f1836703a621ac42d915d0cfe3adc43686a705ae1bc47858343042e16f42df822504463ec430281d310de1fec47686990bfa1f6c1c98a3f0566098c13381bb0382024c26b8ab8886f1a64231845f074a3d4a1c9c60503a621bc3fd88ed0d3217f401b88710ed221b47da87db0d4e0cfc13182670376070404984d711b2235c46d844f09e6142455b843923da044c21b91d8867f0a8c1598f85147500c603380330bc60d9c0e9886b10b6457433f923b10de1a9c018814506720584083810301fe228c0a2860506ce1bc45678441238603a49918abb022e13cc56283ef0b5e108c08987e702d6304a018c067006603842f1836703a621ac42d915d264e19fc75b886d0fae1a9c16b86f11e160d0c2de85bf044a088c7d88433067e1a74083907b02c2059c4cc84a30986131c018809b00321b447e58077063206fc952433f8bc61a9c45181d310de1fec3f2860511ca239c5208abb08463e142838629082e1f9c2b785830aea0ea41c980b905562b648c48795067e2b12070c5e306ce)) (q (ReplayFast.packedGroup 6 0x9ee27989a1133e09ea258c4af16ea141c5a244af895e2d1428191ef16a112be1bc84af09e63e1a257c4af25da2d42257c50316890fde1fb84e0875f038c858437d80924782182c37306ea295a13dc15510a9052624f927704f9051e16b90b480a72cd41828bc304f613fc3778991131a0dcc3568b93216e0fd4436886b1f6a0ee42098053175210d40898f9909c212040a2814702920ebc7648ae905a60df43438f7917c50df624083cb06222104766852509621f2c006405384f62e4c85b886f1fa210fc259805317c61a5422d90ef073e28ac9be8ae9066e3b742ef8bd10d123aba029d37d096610fc233837d16e209ec5c990b710d6216c209886f0fca0c145e183f50c2213fc4c8898d15d2155491a90a5028a28ac831834d0cce0b84543845f02c6029c84490b1224a340420f8ccb018a0f24655812900a612ba2aac30509e22f0a1bec27b172642dc4358eb70c221ab41b983051786052c16b87c30686211c5d4821b14564df48778ae906aa2f8a13dcb9304f62dc45f28b3506ca0c145e1814b06fa2ea435e850d1f1643248268601043e029c4118bd91d1a1efa1bec305178613f41fa827b16e22f9459a82d706ca052c21a84e11002201c7da85591e72208c42381cf150e086c1bd8711145509ee5f2830517860de4392882d166a13cc2868bd921862ea45c9860d0226155413d81d5150d09ee1be8305178610d4886882d028a2f645c983f507621fb4270427584f616e413a484d84220b3a34bc5f126590cf62789034860b0cf45f18d7b17ca0c145c985091752264c4c7834f16e20db4877869714563ae4574433d9af62f94182850917521aac5c98611067a2dc4948886b1d6e0db44268a2b10563ae40a28ec915d121366bd8be5060a14245d486ab1726184419e8b71252221b47da836d0882264c4c7884d06aa2ba483d8b350986131c16b81131f964e0a426cd7b17ca0c142848ba90d562e4c308833d16e24a444358eb710da1e7c437836d08824b6c426814509da3b240b083ef15d203d42f78ebd05aa2a1c34382f5056606ac8a1484da10e2cd219ec993131e0d3a182d1c302aa054c0a28b71131e264c227844d0a320cf457482dd0d3a11040838999037a0c1219ecd7b17ca0db44268be306aa0b5419e855910e612cc5c98ac5175135ee7de8b930ba2142c8c191ef209a19ac5d48bd90b4613a459a83b11ede140c0898d7a9f7b142c22684e71f7a13ac3358ba9230641345c9862117b20f0c1d88a8717263a0c67cc50319f13ce61b290928b6f0fd460a902f083d0d0e27b84350b6e07641a1886b0b721c5a392c72517b240e43918721150e180434f86bd166a2e4c5d481d50e2a208439e87ad25ba3ce45b852dd86c60b5c78a8f69061d3d0e1bd8f42a5ab15bc11e464f8c9e1bfa38ac6af0e291aa63548716a17717c485d4eb9a2f23ae456252cf89fa1372890c0b71f7d3c6629485270b4d10362f784f108191cc678c87310c9e4482398c7310c923c6291fc357247d4b262f186fea57f15b42b3839923a11c461138710a573085419952af841e071a6afcce11ba605c46af52ab9ac605c467152a58746118a38ac60d0e2948d61fa9234869318641a447118c421c4252aca5509b94a461b685070e2d123e767848e90bb183442e528199be35740b88dd0a2531bc4894527f8ae608f2939c43502961382926d24d09c149ae21a8aac9d134134744512989fa44a28efc521100a20cc8ef512982960fd489487bf10063b7e873865d09c11d9e0a583f51dbe1d9c2098eb709c2197479f518f8d4a0ec4306918ea4b705541a55259814e044c9395251822648ca926c8070ed6064a922c2bd0715477e30391de8223185c08852378bf248da402c6f1100946ae2fc91aaa37b029c20c481f903e46f291dc379105948ce0538cb09f371a847cd51a1a34211e290cc573105d47fe5af803116453e6e9228f9aa31f15cc8c74b6b839e2daa8efc5792571476612980bf049d474e0fc9268a39f2d240188b10a34300c45995189966e00c45b94395a4ba0e528bbc3810c89125630b92a30aca073c24a4f9d826206547ce8322a28f185c2fc92ab26b1450684d8b949ef71a8498e91151f3512561d4923283bb12540ee44d389a63dea32bcf7b0e2616e432b5129843e4b32471c5f9058e238a88fd2b309c1445e3568716a1fb169c32250f990de43c287bc5f91e76190a3b0c0d902461d82876d2810901437615384290c593a262d08e889bd30db46f450cf8c0a3dea864cee1150d42ee10d835724b142d60898e8aa0bf1abc957500181a610c2743c4f9205916b635685ac9ce3141c5854b6fa2ea06fc93f4b6d8c6e17725b5c2a31e292d6630c91828e3f188438f4b4f8d46178c2ba91a09023178c96488110df92d0e30884fb0e1d2bf63bd87c6955b4c7c2704a658aea15c45ea49f9898a24c634786e4925f0b1c98347df82b6118a2a2c5f50b2a472c80085450c7a1f7c371492da40e4372495c08902b1210e081845c88ff141c7bb44799d0e11e45ac850b16de14245a78b431e8e21ac42d861109e63de45b685ef08fe1bfc8f48a6488ff3de45b6847f155a1a1c743847916b2142c5b78509169e2d0c7a38f7916da17bc43787e50fb61844279892d0a3e1084912892b238e210c6bf8def02e21072495c16708ba024c1cf8ef490873a1c23c8b590a12) (ReplayFast.packedGroup 6 0x3f8c7b24ef99fc63be2777cfe31ddd009e7f1802680ef3f8c03b51f182520222048c09107f947ae33a9381132d4786290868905a62102269c4d325911ee67f183e90f71408e811818702ee352a0a3c365028d451e16391468e53183c3944fbd80823ef286bc36f21ad15162a291749d9b010476645b789ea16da1a1c6ab06851d9e1b48766a05f108c8174a2b86a628aa85fc5d1257d417e306905ea11713e484548118cfe20422ebc6810bad313609190be931f032c626443b8d7a263a1fbc43b07ed2c3634e8b0ca2cf1a748b35093887e424a2dec6bb0b79477e378926ca1a31bbc868519b86d24c628c8c2b526a90dc634183709fe3180c7f84f7f8d623dfa8c7c69d24dd16be37585ae806f1bb401b49d38d12274a8b6c6ef2599446e340916ca21b1bdc93050e38d42446a2ebc6a1248117562ea85d6a1c317948fb4fbd818a3ef20bdc17b1bc237fc0c58cd082f705ec72f81771a1505ee0bd817919dd436642d8eb705aa45742d9833a8fdf10d424090d90fca1fba864cd891a0e05c46fd50c382d632aa85ac6bf259542c621f84b520691e660bb81871a810a160f88799050942be1aa8eaaa14b0dcc1b68a4aa127012402284b50d721272775c13302621b422a2cfe30c363bac35b858d01c246dc77f869d0a890c0e34e8302a10f122484241398272045c08e849301dd3c762c88f1c9db73f8c76d45e19fc642ba1d0c5e10bc62cb21c7c38f078e0e82825c199226615cc0ed504582520132820c06f00da16a281fc6a50c0e0ec42ba881b8aa2206c20b50358d1e117a58ac6070ff61f942118b14a05f0fc430384169faf1ae43478fd69e1b0acc87182971e1a3cea80dc2d3063a34ea17fc69d05fd3ff67f180771ea2084c3714fcd8bea165490f43019fc601147e641a38d3a0e0417e83010416068c0e34feb8b1e18f27d9cfe3251a0e1a75cc85b067937e62f192fe86c70d8c9214dbd86de228a6a3c5e123bd34ee34490e0999b075438a4cc58a1a0eea418c6a10da1155630b85548e630d5c398436b86d620c25fdc2d317f5302634e903e980718143154bfd878e2b6e01e8ada85df0c7416982ee903f00f482242eb8cfe0bb4175881e97f714847d94bf98bde41025fbc18502fa351a5facccd0302327a5f9c6610cd6118a5f8cd91198a34ea5f7d17b10012fb66de8df897d70db416a83552095268602380430bb6174415049718a0a141c4a143db819a10c213bc3db04ed0a1613882aa82cb265c1cf86630cea118a01ac0bd016e30245fd8beb006a2fb490d8164806b02f46048bf517f6300c5fe80b717d60a145f98eb917f2153c01a804313422fba01ac9970a4e14a401a89710a622fc25f7c0bd18122fbc60480bd17ea02dc5f58bfb1fd605b45fb4feb850e40c2604c0b7224a30227f0c6ad05ae0d0a75cc5290a5617da626c2870155300e1f58eb897eb2fd48928c0297b3030c0ca4997989a265c5ec4fc19eba44da7dec3c91f3d3e661e68f9e9f0f0a1c5714f7b81f63d763ab91c89b03032c6c04f5995c60acc88e4f33832a482c1554bd9989a2f6428f4bf5818602f45fa416582d22fba044c47300990206040808902c93ca60f8824904e246424cbc5270a56265a56dc12315b53ae629385291d713b361e592169d7318ec80d4eaf8a4e14ac8c04e8d954a2b041ab89ca95d331845748c5498b30c2c4834c1998b2313c23b8c189ceb19a433a8045009212726f8c47916a60ec45a34285840a0a147ac4deb80f602526c0c2871f1135ee01f81f50e81001e0038094982319dc3318301182135e612591129a031a243438a24980702dc0618c02987715cc2b88052985b010c02382a097cb18ac79492c883cf14a4296820503cd235e5d48b7b11ae2bca5f1c6b10c1e0d8c93c4bd98a4e14ac3c94bd197a23182488c5e90d0a47c44884bd1986e153c6294bc398c231342988c30932708544c94ba99f820d641ab8ab4903f207c3674b9387ea4b3a5b8c63b07152d3e3658324966b00b40fc8fbe95d3189c61d4a878416071a515c2d50d12086c0d78ffd1fd60bba4d0c0eb1859267e169830e93270fac78c49918b96174c31f498f8a1a1c824c6c3e91eb925362f185ce8b6310d42d849278bde19fc2ba919b206921562ce859f00ed177e11e8478882b2154499805f00ca177c4918431084601240218cff082a39b242ec67f169d177e42a89330bbe017c0328923084610c473e48558086177c491804510aa2504283905d1bfd215602489230e4a461423c89250fdb0ec42818e748f97029c45b471187e245fa385c6111fc1177e27984a30a26248c2ef89270a1614244a08925098a24d4385893b1dba0a7c388470b8c221aac02480470cfe1c3c43687d70d9a15bc38589291ef6463c499935108f11c2e024804507e21f2c23c83b10e163ccc6bf47cb8092011c0219187246224cc45b842323d51f0e1d884788bbf248c2ef84f30966131449a8049008e018c03284a3124a10d4278893b1dba0a7c19b89290b56170c42e856908f11c9630e86bb25951c464998f7b1251177e49185130bbe012400a801300861c446658169197a056428489250226240a388c1711bd610446f845df8092010c0228d791b02104465545558b1a4b4a258c20703c509ee25892c704f512860228049094112be4a7894d004d09ee25784b104f61496282850716f9))) (q (q (ReplayFast.packedGroup 6 0x285250fca1f1409225e16b8f390296225a50fcfe5143e41b450a89e503aa0dbc13680a71fba27dc1bc8e1b1f1633ba836c9e503aa1ac4307844709e6143c5068a0502261c541d890ed104219743d690d69fcb09b44f28447105a0de44fb821f05ae41b41d490bd142a143c7f28a05141a073c0538113256a0f841dd801f004602c408f8cb0a17b279416b821f06de111c27988470f7e1f949a28a04a0db27944fb82d7043e187435d826d247a15b400e8021039e3f9450a8159029628147c580a7197d3f964f2836f088e143c5028a0d0c2a029c0a44fdd83aa183c1b7821f05ae3f744234f8b816202bc00e806d03c5111e4f2904d143e40e44df860f03aa3e2c51186b5218e1c741b08379140a17444fb80a7043e0b5c13e81490f12283475b8823108e05142238a149f1740e44df904d143e07543078fe5235a461438289f7141a0d8410f82d71f153f963619039137e413450f81d5144216842ba93211c4a207484081eb1dfe21440d3939305fe27427c5cfe5029122662868f8a912f07643d34275940a41b44df80a70c2a0fd427e8897113242f44018801100e3c4c3f28fb507721dac844841f07920ea41d88a1f0d7618742b681cf13ca0dbc08986b3211609d40c88315026a031c86cc1fd1f7d42f621a8a0507ea13f4270814b13ee41b44df80a713ca044c35987ef076248ec50f506d886a28141fa84fd20da13840a2814b069a27da836c9e510020ee48368a230d4a10d427e811309020ec428a8a1ea0db188421a83f509fa1ad49298e6b06c227dc4f2814b05ae044c35984e117de4aca7f2c0a714093ae633f8eb910d53f660ff804c9ec719ec22d839f132d3d362838a049e8b45f440145518d4a3c943eb90eb0aa211a43664881838e0ca44404f1b863a1a9c3684ef583c6081c10486e29c174a4c4374cf99db63792181c20f042a0c0a64dc9cf06ae2aa25a1c58926150f961f2845e8673089c19c4ad985fe0b6c0f140f981b203e24c5c35521b10e561f986051fca0e5443749878402474a4c1c20b05fd25fe35b858b0d1a1b8a23dc6b70aaa16341d486e1094611ea354c60b0d5125be09a87b684070fcc19e84f11e35079610181e492c3021404e49598cd641ea4a4d25f04560b6434d85fd03864a7a488c2a5251d24363778ad891d30de47ec42518bce0942460ce111c16153c70148a18d1e131435a86e4913b0f8c43dc0d1086120561f18430900b10bc28f47dd8d6a2d623ecc3b119f11c061f885e50846102a29bc50502263d8c20644ed819e0b3a255c2d3215110362828ed886c70cb41c540fd81fa3de44c340fd81fa22742f88949005200b4276886110b21e1474c853712c21034129836304360864324868708f223045a188e925ca262a206c0fd113a0d5c1ac84ab08f10d8e27688610f0a03f444e85f1005200b4129821b08f21034276802d10be1e7c015836311d114de27688610f0a03f444e85f110f600a4016923504a6086c90f44ed81fa22742f88ebb11d213b44b09165246a1bfc33f84c5130513b607e889d0be213b423c835709e21c02276c0fd113a3aec255c8e9081b4df44ac8c3f05b2041c4a4802b213e0cac93888c1121a0474053811319350d8e17a82d3121903f61b180fd217a11e207ec02d005603f4474868706aa0b5417a879f10be17bc8ae40fd86c625240178997005200b4995896f0bd2244429b88150fba0fc4278840b12c2108c37b80fd249e25fa1b1c94907e210341638363130619fc46080a7005e12ac4c586a10a0e0dd434987e712c2108487b927d0c8a11048ed85d109da3a0c67b44ab8bde2524450906d1dea3d1437e440d86c6260c33f8949005225fc255896108460cf47a2840c89570d8c4c184ab12fe178c46088051292029c30a8029005e0fc420587d90e6a106c28191ef12b120162118948895725fc46089491316188c35084230bc625247a6886f1fa214dc4b787fb06ea141c05386150fce18a41f7856f0956041423c92ff11d10d8e4a4880512fe108c4bf85e31292230430a836312de14dc40687d11d3220dc314856f1e9a2a744c5436392fe178c4a488c10c2a0d8c2b7862910663a6439a908912c249044c58f4d8a0e3d32920c6b51dfb460c28585d110cd0d8e2fe897f0bc623044a480a7020a23a4486836306de11e477e83791d4633bc72c91b320853bf6460836f1292029c01789971316188c28386ad1dfa0fbc3f3480590f620142f4926112dd201643d802d005e49844029240a0db135c4ac89490a06243408984f112c21104285895109d2146c46090311ede41b2402c94910f617e4930896f0a4214dc40688150fba3bd47c9927d118217444a484f1100a258423c815523993bd6014802f08423bd2930c2c71f9a16540e0864510ae3e8c19886e68a6f00b401786850a6d4906488896ea46b21ec1ab921f869e11e2128c029005a0942856d0ad05da1dec3ad8c4c9fc70ba43ae4f1f8d5e0ec430684f507ea10d478f8416931b3f8c4c648559fc621521becfe306f9238e7f188e291cb3f8c4724a419fc6290221bcfe3086d485e7f19266a4173f8c946444f9fc6113a8fbcfe324c93e8e7f18fa285bb3f8c16e4f519fc63d421a7cfe3069d115e7f184569daf3f8c76b503d9fc640f2807cfe3201d3f2e7f18fca9ff33f8c7fc4fc99fc63f2242bcfe310ad3c9e7f18f269ecb) (ReplayFast.packedGroup 6 0xb6c2318543255d025e2b781070c4a025c87791f5131a128c89f8ab7063241ac34d81c314822524228866d235a1c9496584150ba617443008f3b070205840a286730a76139c279937d008a19cc2f188ed10663a646568921119e36f44af4673919a247c78589b08a77178c47688370fae14ec33f86d68a77254c4d5869312d1025e339853b020e0f9c312832b11b219e4222843f1ea6046c76481671c36025c7c4853c91b347d455b913f06560854083869d08c644d40838f5324164282339c625131919c62f1867f17c914f666e8dcd02e2356a29dc62523ea0fb4083869d11b216ac2d4853b08c619e47a9853d037a19c229dd1f507da041c46c85a90c3e16ac34e91eb226a14ec7a9925f0ce64c04715498d820e1a7486d82fd0cf249121f3d1e7065a26321dec0d11a4109de1f3839704ee162c1de498d9d4e3abc2288625131a479c89f906b0cf2041c7a98167012e403a757c98d0c4a47d2753c98d23ce085415186251d4e44fc55b81411d5e0bdc850c1070d3a118c0b383a3243d3abe3128107131a1a748f884629d4f3abc4c691e70546041c31290a1226a3d4c16c83e724aa0e8c10a8ea7226a041c1c3832b243e057491a837ea43f19b491d805f243d48ee1f38f83001e4b2c79d809c9d5f26348f382151d5e0fb478c8625227e041c34e84630a76499c92f81669d5f26348f38215020e18948508eaf07ce3a9c92a861f0a7649b4339923b24be4c02936d0a124cf263431291351ebd19c633a866b0ce2187c8d68f65010a4c02932c30b0f6d48ee93285a124763a9a932c61f1c55497e33686730b5616a41d1861f235a021416e51ad8c3e4b2a6d8cdb1235a37ca922d13508c548ee03183a305b938ae33683e725960b741cb83a31c5615b28fbc6f50c3a481c8fb52358dea08540838eaf07ce44d475392551ea61c9430e853b0746481c16e408d8466023414d409780de017c04b9255037a3d9290fc09705b947f602f900ea3eb041c83d845d0cf247c689a8f52a3a716a43928076a35b05a46c151a5820e059a4c6c98d020e0b9477691a50c4e2f6468f4d2d82e234b28d2cd2317b23bb27ccc0471f31461601d8ca698cb02e405f8c64a2fb036408a4adb879a2b6a1cdcf3107760e6c231512b807a47c288ccd8f02e23432875c17902e2362a7ccc2dd004e067c7a94c7582e231d277dcd0f02e2327277cd26301323d92690c00f241126368f38f990282041c0b380d102c24df48848d2102820fa477c82e506522f644c6837d1df638046f78d4b19a20f3405c8ada9a43479c08381611f3205049be91090a26344469081751a1d3e66083816702c2020c83d845d0cf2110c1f192090d360e9a782c0411f312f6609580fb1e0a2f627bdc12b1ef5437e05c87469d970a448ba47b587b21ed273dc4f9137539a6248811e9ccb17f43468eca9b3711cc4ad4d9184b64a82693c19f1e0d3496174835a966b04c459a4cb584024b5a0f1c20503c514de355853699671afc24e4cada19e4c741824ca386420c4409486d09933349c6c8817119692fc65f8818302da05fc64f4bf197e205ac0b48ca297ef2fd45fb816902de32b25facc9917ee2fd264cccb31a4a06246cd4c939cca39a464c8401192539a620184051cd139967328c95080e39ea68ecc9d08223472862c32d13f116fe0ea8503076216fa6a9c1d50226354a85ec5f104321bac1fa8615217a202440188611f9e193486250bd8cb2192c8d24e1b819e2132327c357043617c4327833a90af386c216842f10ae3b6c16583889fc3052c7f044db886a13e426d5097844e3ebe29385fd0bb91cc610d873091cf176c2e9850b11cd16fe0538615093e05243d585bf1f5d2636021898c9e93150c8fe913a8c77034c31d8f48a0db1bac84b4fe5814a0c740294bf782d62fda7eec071266d32f60848d9902d205c465e4f4d85aa0b5c5514461a3ea1182345c2d50d1536e606580769a03353c66a81711b7d321610d9118985b029c3f348139a76204c7564531849614c413a4a2780de01d41674a259b4a36c43138db894470ec42db4a218b96170c6164a1f86e60dd451b4a15805e00b40148c84940b0dbc1b48375160927de536837314952796356830e93a3007c0128238937f2c141698ab491372724345c2d313b90a3e147900d0bb9111e1cf843308b509d644d8a150d1627dc2238275144e0ddc4df89e50c2613fc76c8f790f22289244dc68b113627da2d6c68706aa16b2345c275144e28144e8868b144a34041aa85ad13c91a2e14f868a940b1a2c19a844704ea2814511832d248a0dfa502c275143e289a345c275144e3d34223836114422814435868b144a262c4e8832d0716041c0d14f4d9446287e01889e4940b09d45138f4d088e0d8413a90cf144d205e1fc83fb004d1c1e16d81c6888f111c7bc8a24888f281450a89e504ea289c38389f7102e131450f9165088e16b2502c4f113ca1c1c4fb8275144e0d9c72e4707902e09d451387071fba226c51290df142a13c42e78a04902f279413a8a27144600c44fb8817142a226e44d834e9d733dbc6b848179446279413a8a27006227dc3838a2506e613fc75c88169fbb226c262851f1c3710bc2168edb0dce18ec1c44a1f86aa2744506c32d070906ce0cc81ef036644ac89b44478d0e274213ac2750d7a287c77089be84eb283422382750a16)) (q (ReplayFast.packedGroup 6 0x347c82e44d38c0a134a0f5d08103d50d9e1b38fe0937f3d344df4f3389fa4d12791c36522d524462f389108a8b011c2a24f1f8d5e4a123b3c4fd0ecd3c2e091917c9bb3110c6ec4efb841e3d2277cc1ef24413bce01e904496df070c5b745bd8c2a16f2142c03f050905261b78148892b1afc24a4eed8c2a4342757c1f52095206e306881a97d71a1c5f549278c06249a6dbc4790ae22d9a6cecdc51aae05c466d4d9986ea0db44fb4cf582ea05e46554cf199ea0f346784d338e6e3c8c60142998b86172c14c425781aa095a0f5d17503d60b6c17f4ccf8416099240bc81723991c1e8ad862c84cb1c1c0e6418184ca367c6a581811bfd21a60668f8884cb09940b4816f1b190276312809d10d202746678d33238e44946adc15b099934ce66784c50c4a34cc1f4843100da041c7574d33999e11546494d3182b625a2691c3ed1e5d347e0bc81751961333e68f83e9013a059c66792109a3f027428d4ccf81a2146a657ccaf199d31966a58dff03123342434c51b09864002147c28f10d12fde6988d9c8e471c84391866d22012fd60fc81f31c051a6e6ad8e1c88a3319422845d5825604c468b44cd97ea2fdc132cd3302ea36da12bc26500ed027668f809d02b6027422a8513192505969558dd4813b059c89281650c4a347c2668d2307da059c04186f5013a4a847978257245220b430e86bb1f5e1a6427285d50d360d14229409d8c4a13340b28d1f1a46059c0418eed013a01b4820850b105a1aec6cc4eed899a348c1f681670c4a026c26391c523a50b7616e8f529b331bd41bc838b260639dc34e80f29a47144c68f81670106470469192a11b31348e68f850b1a46130c263851323820de498180151f963662757ce77071536c688c8e0095d31a642fe892c8dbb320c6fd84051be5133668f850b0a26059c6d884cc899f26ac2018fbe899b1bd435a84cd099e020c0ac86dd002a0e2c7e5920a8dbb005436f86dd15d136c60b391251a3e47041bc8bf09b333a9c88c853d0c4e23626cbce8317e1334e0b88cd29b2702dc05e8c6c9ab70c2c6bf4d239a3e47045f845bf86de16fa574c0f31a462ba246cc8d91be535066e88d4b0616371269bd1c70ce534864168d209a5b044c8ab4c6581863192664c1250262357265dcd8f1ab6189c6c14ca9999232a40b58d2c995332ec0b48ca89a3f05848e38d1f02c534be1438f0e9a47033c7fe459b9d4e28940b48db118ce189c6c7417f8b36367c6a5817f1bc1166e2cd8dad02e634ca2cdc16d0b3533be6778d149a3f44944b44cef9a46189c68f4cc382d633ba65bcd93196e05ac0b48ca492d325a46618cbf02e234ca661c16b02d232c2650ccc302d605a46504cc3998605f469b4cc99a8233240be8d96997b34bc65e90c31b313a9e7768dcc999735140c38cca995f43ac6574dfd81060272383d0710e0e0bf26cecd491bfa06046ce4c7f807a31fa697ccbd1a5d39de0a08332947b10d451e4e2b84ae097c2ee4deb8b9242321efc5c3261900467b2801087830f7c1e046d7a2e6118a2c9c2270b251b5636a86490dad156e7ad855b034e19ea6ecc6992549004634c92a5004d003e008800e8b0f1a648a8408b815a0074045858697f3052c5fc4dcb94620d544fe439d804e3d941ce49f186aa0d644f84bcf9eba44b2532ca65252a2f3a6daca7514f22a1478f8a7e9b171a1c96449498282372a05fc949017d33a60b9817119d131fe02091848a1f143c0ac49498186252205fc949018e02fc63f4d09803e4a9a657cd0902ea32ba698cd3102d205bc6c54d319a6205d46da4dcb841a0cca6dec075066534a657186728d374a846c8905684731a6c11c452b888a110498142e38a560b8a65bccb702e234a23cccca90f3235a26dcc0c507ae3efa64ac02f018a3252690c62120b132b60618f329933481c0134c95879e3efa63dc047040a01da633cda51b9a05a46ad4bf1a04633bc6f081711ae1030606080b519fd2f960158ef28f6b08043da48cf803a1a6e01081588ce72fc48118c9888070314339400f801e05621f3cc951bd633fa1f2c403012a01ec67b41bd808636e204bc7550ea2108c8934081820e025c0de81050102319c0b341b986ca296a040c1bd020e025c08281670136322c5f281b918f61a741f3808107ca1a6c0a0838a87cf041c0de8097020a059c04d8c8b18f605841f388cf0715322e0df832905f9020602180811ec931ee083825b17c9319e04c810720f6117422184451f320e9c0328ef897cb1a747a982fd0cf2050455bc46307ca483403b49ab935639fc1e68e6c93570f5c1e48e76931b003c04e4949929202f40628c8a929331ec0608dca88a3114466180b518f523b64768cc8837b25240de49699b3e33440be8d4a929301b4490c107201d06f608381bd02cd23b63cc8dd891b333fc0b88d82919f40ec29e469b8086032403b4673816e33fa29dcefb1a210cfe8a78160837b041c0b081bd07ce4df426184c722120cfc03b80cf019214f2265c32921b50ef61f183bc88a302f405b8c66837b41ec33c810708ba059c0b08f5301060cfc0de806f201d0cfe08391fc837b110c7b281bd074d025e083809708a2059c083869d013614ec36f83ed09960cfc17e90db041e19e403b84630032460229dc10720f6117433c844322763d4a273c6b323bd114604b81070d3a0cb476282fd0cf2) (q (ReplayFast.packedGroup 6 0x177601785dc8cf700bc33d4c5d8bc6019a62dc32906563e8a62bc21f206d31567758fbe98a7148c86a90d689570c742554c4f9ede365a493c92700a5202e0f8880a986f07546ce4c3587021b9a613cbdf07622eba60ec3a3038d30661968a82982b00bc35c8de51fae04e413b849c98230b4c86b4c0f86e646a2606c1d51e3d118632e846097ff0b5c7454bbf97422e1c5df8b2314fe2d7c5e8c2d70b7d2f0e3678fd90da119062fa8640963f3dbc5f8499386e62942493cbc7163e00c45ad485da3422f82408c67f2676217c3eb88610ff6178c42e8811124e4a64962803f03e210a44c94b0787e6178c375933b04064254430499789fe13624c9c13522bd220627f8d1e90c7108c5c448279f32498a140cf0f005e032c14047ef90061fec95e47398e1a3662398c9691a5e05fa357c423168d19de30f8fae8ceb141c2828b068cd3108c5a546638d421b3a32ac667182905b61b0816c89ef13dc39c40ed81da463a2e6c0930ced171616b882683c3187c0f0452d87a2367a0d0c2550341136627887911f2a19241f9865510c61362267c003099d14a623392588a4f1a9c651446f88de3bca273c8810395128627a87ee88c31abc87643e9879644aa1e9c36509cd079e2f88730806b1a3c230402f805e149c1e9851303ce265c2038bff0a4e00bc6958f190b8a173402f804900ca10c401a863e83cf19d433484a11a563c640248047008a14a462d8c35189e30648e7402f8a5a149c3318c5d132617142e6863f1ea20fa4793813f1822079c017499387d2265c203887b17fd14b64c9852798ba31544cb43d39cea34ac78c8049008e01142948c57183a2f446cd8c52806b011c293852d22222f0a017c997005e309c6308c37181a00d460783d30eee35ea4c9cd2b0a4e14a44c985a09ea3034c1f48f509327264c5b84c5588023152695c4c50cc52f0e4cb839f0a4e14a45e18d2a86030c047ddc38117e13e9e8428c64981f04ac0988c0e8cdf124408e46638cde198a7d2cfa51f4e3eea8e7c54f12b547161ec92229e3301940318f188097012c99751858c323b428c0d1871da12db63188b6ca2fb049c0988d4aa25b18648965083a106029277bc5f5229a1e4c322463d859a174c2e58f270b2e18f41f1930a9a8704c46a141839eca117a0bbc6f71ded05b60c1817702da32fa771c5f5250537061858dc09a87049c09a8d4287670f241d98ee3085536f60398dbc9da319147688642a2d712dc0a14f0583ea3c127efcd930cee320a7c0ca19054a29f213cc61304f139e62e58fde9ccf12a47c0842a9cc710fc24e4665827a4ae224dc6610cca126a730c0c722bd130673184c11cf20f4c7304e6387aa0f3c1eb8e6689830f441ec8e62897f130425f80768c47155c311515f87aa0132142c0b90509456e220845e84a706bc2f68252a2a30b5c1875135878244d278dc6831e353d5e10c8f568e7310d439c5145a28a13ec27b8b7ca28b2e0c2808b9ca27f148c307890ca1031aac84051359d2a0f0a896c5f50c85446690186e6854313d4377860d0541440630f92d2a1031ab484045df8ade177a0f0c22f03c143f653292969f4f3e9c6fb46cd8cfe1b32875cfcb06c543863739203071142063508b169f9f1a843558b5285430ec429184351f9e16dc2af8803013e085c40e908105414346550803115dd3c7601889ec9ccb473c5cc470980ee3c9c78e458b8b163994384478d87e217943c650c387320242850c2d72151305633686e48abf0fd42af8c14a12f15e455d4b158bca2c5240dc3b110350d0e16a8342a11b0af438a823d039e15bc14c8fd48cc719a43315081839e1c522a8c55110bd41b67f686ff0be209d2835c5750ce13d8e1cf90e09e531a1c8364e659e623992756cedb07150b7e30d82b524f508d611a82df035112c625893529cdf01ec79446779b2602d466846638cc619dc33a8f628473023c11c44ada12e089c2564639841e09922cbc5990b2e01da0d0c1a1150d18ce80686390c6647ea6efc45d07c641da6eec28706fd367e1e983c71cdd060e6cf8cd103063782640c6331d5931d60678e2b12c131ae6408c7518d533b66768d6f02e2377a675cf8918c9332e6758ccb1bb9333e12d8ccea0bb08048a24e81a38e0582739ce811b1211cc7394ead8c720b1c756504f8cd6116a7f7d04f1fdd40d62209034941701bc50550578d6e42fa7f7cfef0149413e1b980a4a09727ec1ac8aae837306e44fb47b5826a1ed2822c0d11bf941060e78f389e2f08c41bb8f1683c3078414d500b86da0dcc5814ffd813603520efc22f03bd3f862e5829a9f571a848af86ce9f2f1a0436747398c0a1ce42704f5da5f6450a7adc68f209d193e4358eb710b6193a7a4c229004d3ab6068896098630fd480593688b9317242e88642981b265c1cf8c31186e30345e191329bef2a447d58b7a974b185c16490fc85eb3ab45d282f49b2b186493d4cf199e20f4c1e38cfa9b0f35fc6c7854f1aad32664678d0901d63262675cd8702e605c46754d879ada05dc6554d3f979247fc5e642c987da0fa432241df83be0a6a15fc55923e50ae615c82bf00ed0b0e16182c900ed34ae5e8897285033f6c140428b85163c3a144c289050615b268fc5e31f2d341635e872099eb37dc67a8d8702e2341265ccd3f02fa3652653cca7197205c46954ca782d605a46534c6598ca) (ReplayFast.packedGroup 6 0xc5c082838106f60de437a82a306c20754271850b1e1e09a42a68ee9058e0e040ea8e132022336c6ce831d014e0ebc64c8aa50bea068a134ca6913fa2d1c5ae82190be23bb2042c31707020dec1bc82a3010a3ba423c82690d62138c0ea8a6914ce15d42f186030c5620dc28c87d713e9138e6e28e2302de05e46d18ead19b509a61bc808508f23ba41bd838104d21434285851f013a138a29fc1d51b4509a6900903104d214e61d7850d0e5109a623c850d0a2648940d3826889c7299c5a28b51181a2812134c47914d237c45a381d5014e33620d3d2811b621b2c742408586f20dec1c0904d1e1e02142a592b526a600847348268810b0de41bd83810c3a41347878085144e3f740d384e326a609fc010811712d200bc46744e38d761874271904c834f48a435d861d209a14e40d384e38ada19bc4b483998a16342466241a78d76413437a9353034e008433d811712d2138c467408584260de41bd904d1e1e0b1404285fd25763bbc91e8021022e09a64b4850b119d02161bc861d0dea09a41f0853f1b3602146f6839925d20ff229fd04d0a7e142c1dd8d0902c514fe286904c84d30dec34a86bb0c3a413478783790dea48f42b68021045245d42ee82690a7e01cc08b8d310de514fe1bd9175045209a437a85dd00420b141bc8c7b24521c7429f855b020614aa38ec6f3075e056c65b8ca9080232f2379d30309ca058234ac3eb200116861028f48862f0de418b86bb08f21af438c869f0cc20e041bd83610b420b1c16686f313fe2ddc5358b550432075430781131fce1e2c7da9107156603b467545a186f20c5c35d84791dd21c641c0837b06c21a5438e8edd0b42213c61d878316c5213e5fb8ead195d1c761518b7714d62dcc61b8575013e213a34ac3170d7a18de1d78728862f0e041bd837905460d8418b86950c6e413423c871d1dba2ddc5358b731692029c7a0471d86f218dc826871d0b860d841bd8381062e1a54151833708f229ac5a490fd218118de7bc86368f0715d42b88b648c6f0c5c38d836106f20dec1c081050d2a0ebc0b08b7314d61bd41518f6f10724ba47ee8b49193218dc05385fd08f236dc42747299ede058234ac2cd075e239231bcf6f119e124491e431786f20c5c2ffcf7916ed0c5e1bc837b07020c5c23c83610c6e3de48268f0f0bfe142c5af869515660c7494046958c3a1a5416282c116de2b6417e856d256a0404777469596e6413415189ff0bce08642868b5502262d240538c011dd918de1bc837b07020c5c23c8f0f0bfe0a7c31b8239847225a231bc4ef16aa49445a4423985960b3416386f5119e342411c923d09624ad431b8b6d0b1e3bbc6cc8ded01fe45aa2ffca6b14d23b7453185ff058e469c4db901d147206bc18e8dbb19a635322ffcedd14c629a45338579250236c418e8213141628e42ff82ce862f0dec1bc854d062e29ac5348edd14c615cc14f85a11e1e36c218bc54d1dd20dec7878c36820b0dec1bc80450086011c392810508f222dc61b8902820b0e041bd837906c2326c0828f79123e0d541ab88d111123e840408916820b1c9403282a311660c5c1aa835710fa087c34a898511ea229c7d080531e5e3fc408289788d2b1ca416386948e53011c0218045186e227a34ac05f008e010c022806300ca0b3c7978695186e23aa34ac21f008e0414040898112ea07542b987291b8605ac7d6431780be018c3c183170d2a23323c1c05f00c6262434ac6950de643fc1674317843e0b5c35881d50c1e3f9c3c587891f6a3adc18b8f3f008e010c3c148b385ae1c9402380431ef222cc4c488cd0d620754307821f1fce1e2c3c48fb51d6e0c5c79f87838f0605f466048b386aa0d5c78c887d916621f47d0808111893c661ab86b5043e3c6435881d50c1e3f9c3c58f250aa615bc80a4f198e4a3f1444f8fa10102260264dc04500860592374cec30dd23c9a4fac4a30d990eb61d685771e9d1e1e3c38c9b06b20d544fa478796be286c1a98ad4849f17c478c8787049d3f9e1c2838b06c23f9a23ac47508d23612077c0ef023d425620d87e521f13f662f292bc9f5f19fc35092f09f330dcc91c90b69f2b0ebc4b44f7582c6058457183af19792dae30b8f7516d618fa7a8cfa31e4e190a7a5c57520bd3d268ba8ad89e431a1c75d8359221d3c662f886fe9de708b47a44ead870a36041c54ea99f6a39d2745d17505fd33ae675818097a345149434a0596b62e745c18bbd17a229ea0dcca05037129560a28a54932710b462d8c1707160404793485789fe432a2fbc3751325147642b842f085a18ec756444b8ade4af2224c50d0d7a413428e872f08960f742fb8f21089139d6353910698a71acc6294e2ba2320e2a61ac8010d6a45ea5c7cb0f171e0754539472386f21c8a31dc63b1869367e979883299db0dcc6764c2d86ea30b2434c86918c905de1c08ea8805f00bc0bb4057805e015a5b6c02f16d931d60178c748c6700bc3194c81805e32026cdc02f1c5532660178c98851f00bc1474ae9805e2ba22adc02f0ab5366601791f6811b00bc0464961805e258209cc02f0271365e017935c925b00bc4964d7b805e481a695c02f1e95347e017924e852b00bc14a4ca3805e47e2586c02f16190216017808481e700bc07942fb805e0bea630c02f236103be01780ee88a700bc22940e7805e039a241c02f0905)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf92170c2e1029a418a29cc4bb0a3e424c25d851c89731a3c25d85fa883b01144b443bb87160af416582cd0775097e2868518834f336c1858cb0810b0e044508085034714349bb4149a06225a2042cf79029242141bd8f0f18ca052404e841d04be02140d3810506f60de437a871b0e3212c45e281a31511052620e85190a3e1c6438d825f034e02141bd83790dea14e40a48bc903462a320a4c37b083a146428f853909e6097c04281a705ae0d84353814914fe29d453c814b07ea044c21a81d909c21e9c3f5931f08fb0c44364847c82930d841bc837b010a097c20e851909e6147c29c81a70dea1c6c38c842109720b5c10f81a317422e1c0538615028e05242de8145039e480c0b190bf1b3514e614f90ef09df289c80044b98d4e3de45df814b034629d46da8a79150a0fd482f86c724d5068e16b82a306c2087c87387bf09723c4c04081a3228112e63df87bd1e263ed484d8b8117322b04232c1131ce9107612f8085034e0b5c082838106f6142c923904d0a3210742778465059a0b2c25c813f11c912e62858fa30a3512c626384c31e4d11965d58bdb151216fc5ca441d8a16146431284b90139097e12f837b083a3c3c2858c64883b0ebc8f7872887a70b1c1668920878305144b4425f834e02141c0837b06c2097c1e0835506ae0f4c1aa8357083a087c1518f0f08ca020430485e311c22b4c55c88df014e426c66f8cd10e7a04c418f883d258636e431643d387020de437a8619058e0f4c4e74465843e0a8c5c18ad1142e426c3c48eb7020e208c17e814504b6057220eca3f137a02041638a7a87830dec1bc8f0f1baa338c0b2816b075e36ac075930284bf0f0412f43d3a1b619b40d143c1858e02140a581a705ae1bc41bd82a306c2135c78783c106aa0d5c1e9821f1e7e1efc3de8f132136272c5018a0901da1acc08984350cfe306c7d843d3829626e473d89bb13820fd435984350cfe2ab21e0cdab1ede0592134c35506ae26ca12fc0850296069c16b838106f60de41b082690782014c33f841d188a36ac1e98ead14ee143412f441d86aa290c083916726050f062f1814b05463c3c1e084fd0c0e020412f850d013a147c210862d106a262c51e81d88783178c539867f122a0d540408a3a84d302140a581a705ae0dec1518361043e3cfc3df85591e261fec432909b04d2178c3048f150c56073c2b792b5171e19fc19e4269834e014c353867f06c2021410f82a3034e0b5c0a58f3f0f7e3c4c84d837b1e1e097c279850d233610d45be425f8a324ddc7d342398102275a0d3c2390a9609a4042810506f60a8c1b081a7058e135c787853909e612c412f8a51149e29344da814b086a0fd410d835708c9097e33f825f13c60f04584425f843e052c5fc835713be10744f041a7814a069c259809c834f0dec11c854b04d202141c0837906c2146438d87190a1a147c2ad82a309e612c40698f0f0dea03bc12f8a271fba480c63d8e39256a0d5c4f39225034d12c652b8b21162e2c3c10f814b0839097e0778f0f00060b04069873125020594467892d1a860d54258825d04be4774800881517ea285441f83c51b261eda2adc69906c20dec042826904721a7428f85190a1a1c6438d84f31e1e152c1c082a32456400439783dd023a1594774855b0b42052c59045a18ab6295c5908b17161e087c20ec4350839156e0d38e3906aa2a6a11cc105070208e4052858f0c76147a2a5c50b020a14e4277c4ef097114e628c809d0a360294069842d058e3c9c09f900e87830d5c973426986f609a429c829f09de142c8268b331632296428c8f0f16220f043ec453984d202141bd82a306c2135c14f8a5916462c6410f814b09f210d4588841da1360fd43ff878883470b34163869d020e068c2fa892d12c20572134c38111420294042838106f60a8c1b08f7914b22cec588821f21361e242098eb704d22c8c285904d0a322ccc04e8d230aea12f497a8839109d09a60a584fd07ea3b7a042c10507020dec1bc8361010a09a21e1cf79160509a613483c311422c021e1caff1ef22c0c525890111fe0a8c18b8af909e219fc3048f2d1bf638fc7ba85830b0204c47df8ead0142341a18bc50b0a3247bc04e426984d20a7c5814269859a0b1c16583bb1602292c4ee821909ae2bdc30c82a315ea1854053850321361e2c3c782691e4a1ff41ac8a930b420c5c23c83b1047a49fc20e856f15f61084998426994962bd40538f0f19c502161c0837b06f2021413483c30a72156c78785f11bca152a2f8ca6713f62abc99a8b448a971ad42a5455b810a3de41bc836106f609a429c8fdd16e627fc2f38a6b043229ac1518f0f1692156c28c858f897602722adc0a70a1614345af811d16aa3bb40898c008a73021408283810d6a14e22a5c09d126114e680a893107da3b0c7e543c3810a1ad408283810d3a42cc37183ed07863b0c87543c3810a0e0435a869d0dc642cc134837b0ade0de41b0810720e2068c168897f08f2379404e8a671a5a2d421ddcfc91c563fe2134c105010a0e0411cc6b50dd102161c0837b06f202141348479209a3c3c285853904710c5e35d86190dea4ad42b690bf0b1e0eec4e88b6c84d30214166837b06f2135c1348a5f02260c5c67590850a310c5e1bd837914be1534285853914ba1cc41d88d09078635fa134c54d1dd2148c04282c70c32) (ReplayFast.packedGroup 6 0x2240248fab0c7619462b79176875b0d841d685f5008602240238039008a0c648288f9310ea22d40518d4106423efa004c75f0eea002408a463b9c7a104471d462b86c2254c4aa910b10de21b44358fd1103a1f5c42d862b128e461c2fa894b0c763e4c45c8ff3120918ee8c3894b0bea15bc3228049008a011c2b78d870086022400985471b2205c436e462b8d4201240238fed0c5615bc2b99351129518ae33f86cf24d20c6417381ab22c6236a2f8c4010a6517361aa81568b8b335c70b84111c3116f60238043262116de79489408b2319b4030805f00c601942888f6102aa26340b1455b9276269c018891e89d71adc8d644e98c321c940218063057a0dec82c44bd998e05e40ba8ca489371a848c981d289331a0c340808115bd12565b98aeb06a628b2247c50b09d613a42e8866b2305106e30383f10846106a241c5070c22029c84a419f845248dc30d9125033d11de69b8160833f17e415a935b033e098a1e3c0a70c2a426c405827c866f271c1ab8aa082af055c1db833715dd0ede2418ad308ee2ac41db850b207241345228a9f15ca087c1b4860f05ae075455f80a70b7e09f4564878921d24bd21dbcaf109062b4c55f8507091e14241db8053084639f439784b3238620e41e343b7957e123c1f885ef15e21844283847715620db43788157076e3f54522821f092a2b942918e9f0d51125610f861106da1afc24a8b6b0e7a19421dbc48315a6123c2f78509157e2bc437b815711ea15bc24c8ae5076e185c2c88f51097a146224cc3f10c22141c23b8ab106da148c354886f103a4c9475e883b13ae29140e782c71a3e186c16f900d26b5123e55f8af1159211dc558836d158a21b47da886f0ff61f9435585070bde0fc424780530846019c81787110fce15bc1d48ae5014e29149189041153d123e2f7847715620db4562886b1d6e120c56986f7091e148429192db15ba2b941ab86170b1246ac4eb448f87e211dc558836d158a21b47da886f0c224c9475e89d7148a0b1c68f861b05be403454f904126b5120e7b68af108ee2ac42418a451f220dec54f8ac902960d940898eb91b59120e7b384771562087c7b68af1153e11dc558814b0b8a1f0439d81a315921eec8d7447782ae0cdc577847715e223d41a78f6d15a511de47a8477069e2b4a23bd07f148a13c41bc8abf014e09b421d8ac9105a2b941d8860d0b6e2b4c28591690e4511661a68f7488a7131c42143e59bce33cc0b88d72878f126424d843f26f617ea1dec1310727030c86c438f91da33a43cc434583fa080431543018e7206e217bcde1198636b20e6c48f0dfd071674a849c836b1a6401383a31dc50306330904e8113338c66880c1011233540da8c6d1b26059c0148ff7008a32c4092804919fa011c66d8003039a33dc2a184551a1a340c0fa8473072506d6060808919aa3fdc0318017038a011c66d80451962096c06b81f1018606d417b8c9c836b0114658804919fa06d45fe8cf6836b012467e80451962150c56d8d0c811301146588125009233f40238cdb00c2018c01681ef036a33dc0448301193a42b42ad823b0eb60ef47de8cfe8603011465882f782b611da044c1b519ee011c66d81ef005a01146588125009233f40018c6d1b26092c8568c9d090611540448d02836b06d463681cd880e341a0dac1b5068a32720dac04719b60114658806100be018c03281cc8183011c66d80451962018402f806300ca041c64e80c11b26030c06b81b519aa0736856823b131906d60098d9081830b940228cb1020e3274626875b0fa61d3c3ab802b024a0c0466f804919fa011c66d801900063c1468681b519aa0bdc1e38741227633dc1c7804719b607c406b830119be012467e801700c6071c888823b18da03040e6922b0dbe340a1e3c04919fa01840318c0b078e0f241e58cf719fe340c2a186d908a506d617280451962041c64e8c4d0eb61dec0158125009233f40238cdb00c2018c00181ef033235e40da8fbd1f3e31b42978cff078e483c67b4345808a34c2180c047008a32c40d383e5068a11641808c9c89070f1c1e58cf708aa340a22cc107068a011c02281a711a10d1618c801700c60b9422c8cd5038a0d1412d838a868b334403182e5002e116466a81c5002a43bc7fb869918da00a41f280450026364c671816317e231941a281590a1225741aa8924868b0f940238045034e336c0f9804919fa32c46058345120e120c1f48d0288ef05a465f43e588ee16f43ad804519620f9489b8c9c87cb0114658804919fa11cc681845507c916f60248cfd19fe011c02281a710ee32c466d81f3024e3ef46684477808a32c40248cfd08ee342c23985131a050c063b08f0a839b07b40e681f119be035c1f580d3060107361e581f300061734668812b00521d043bf8fa91f3e1d6c909874717ca335400282e5041e025411d8efb039a33dc1c7c52f071d16860f9830b103d156e1768c4c80bb0f5409a805c8aaf155c8a544ad84c20f7c6f584ac8a7b10fc6ef40d79b9a035c633853d243638b471a855b080a32322adc0d7224a14f2242c4851e61152e07590251d59035e06b80e3a04a0e2a06bc0eb1b4a05ac66e80e31a2a035c00d854b1c6202b403580cd1c5a0f5408e84671f85152e843813b1c6e05bc41c8da487cf2b7c2788ace87cb341c67b840119fd030606083e70182)) (q (ReplayFast.packedGroup 6 0x17c009801900ca10c41fe8c60856b25c400741dd911600c44534089844e0ad430d9006801f02240ee842b0fba23a4031806100ca017c0078273808610720eec72500c2017c0318065085618640ee82c72356448c2d3838b066645bc76488e7001d0776215861909d2135c01c8f790e4a10840ee82730a162d6447388ef24b61c1428c910d0d3e123c31f8361082a0fbc0a2856f0822252c4ad889f121e230c05385030226086c5ff441188e23eb445d8411117111c648289070823140c40d42738e4a1044238898912aa25741398f1e88e31c942f784f108ea133c23888b9128644fc4018e8688e3148c27885ef0dde183427e855f08e2434c48344cf8dde010c022894b12b6243c46181130c2a029c600855e88eb11d445c8219111911d602184fd0d2a11c645d9027118d10464b58963112a25142f78909117a1bac10c90d283bb018402f8063010a403c1c281070665061e0248047030d02260ee80390086011404483ad0a2636140b88df4875b010c0228c6483bb10442f780430112128c02480450a320774267895f075a13c44b6916511fa05c44b48c1b1afe055423884750b6d133e02180450a1225b4257c4f12191077628c8049008a37ec7fa84f103ba257a215c401007110467bc89b08803017c0328430850b092414243ad8092011473941878b124d4207ec1270b4100e601c8187002a004c00b801901fa12ba139c3ad1199061e0c380fd12ae010c0228969028a319427990231ef22fc407e90cf10d63adc139837712aa248c482882b131600c444688db1832254a139c045008625a47bc80471b3a03f40448955117209c413981550a3e10540408df911b509ce021804517e2178c8118c6509e6433c43787fb008e367402480d718060e042b781f509b221e44848d411992133a0c3c039008e010c392818701fa09cc81c894b080222e4482808903aa0624711427384e6061c3928047002a004c021894b011210040be89050226250c7c8850f0a7e22e2200c9050e4a252c02380451ae2355c1bd81d511710eb64c481d5123d09ce0c38725008e01141398379075a10ec20084111296354c4a144118086011420880a7172210aa200c049008a230c45d88b90762044c6b3427386f2061c1d688b50e4a243c0248043120a029c2088ce7076210ec2154187830e010c1b786951209061e1b08273075a061c4638401212622ea200c36104e60eb40c388c70d6a231445c87251186010c0228467013a100482f88bd02aa19ca200c56f0ae21b8434688be830f0d8413983ad118a22e439288c30092010c022806300ca1b0c2ba85a9087622ec1d88cfb030e35f21d6c9a1144234aa139c273075a10041b288b4880309cc1b483ad916e0dbc48142df854a035a139c3610e4a0124031806514421c7c33086bd0d6a16a47588273133626244aa895d075a269a139c0630e4a01941b0871f0d6a16a44d086210dea28842ee82270d7a01240218047052e0a8c16f8273126611e449a8925075b15d480f427386c2010c02382971342188437a8a210bba089c38f86b505461c941398365123109ce13983ad0c1a10021d6c357110602044524273921e09cc18683ac880341ac1b2891685bf253c4a5895312462234301835720d500e601c82df080216f4482836f117110ae48381d512b5100601c8e5905be100468d80491cae0f240218089017618942a787e90855153e0228d710eb244da200c0391cb2012472b83c90086022405d80451ae20b7c31284011caa115472d84730252399a200c4011cb910460248047008617121d6c0430112012402283ac85bf00e40248043008a022416f8187075b36cc6bf42df9cb2104472b41dd8a1225b2082c0490aaa2624291853912ba00dc4378ac4807300e4279851a807300e40ee861900c2017c00c806300ca041493e86431dee1b1a139c043011201240238e1d0822387a0eec95701fb010c024819b0112011446c8171082235fa01cc29f1ffe010c0448361008e01143158f7710de21b443587d7075a1944337803901fa10446c18e1f0616247a07ec049008e011434d891e80731a8442d8fd10c221bb4021808906c20124023804500c6019416f80fd0ade169c3668617216a077420883d518a2387434d81f3121621dc2f4803883bb012402380451cda360c70f847318b103f630886ed0092011c02289ab26a203f44b985210bd2261c01c8d831c3e0c2c48740398086022402480470072011405d8411081e35fc70e869b1d3a049c13981dc85bf19fc40e86ed00860224024804700c601942a685a70db21b242a78e6d081e0b7c371906c85bf010c04482df014e22fa371c049008e005c03185ef038e09d496082411181153e208854f1c3d1b263648f4e8db315cc90c86c9882239fa337c3ad00c2017c00c806300ca19bc2fc83a70d8f2634649465186c23ddc435885b10da1f5c4378fd10c22010c0448049008e18ec32889a712f23fb4363898526a2185c2b7927d070249a4453824501ad1b1e03180650a9a169c8bb46518d421b1c33f86511f551b1e024804712fa3e5c832856f26a226221d6c043011217d41d68f93014e23321d6c5f5230e010c04483ad1f26029c46143ad8bea3ffc0218089075a3e4c05388c68cdf3ffc3588f93118d0eb61b08f7710de207433f866f075a1ac60218695814e0222337c6110086) (ReplayFast.packedGroup 6 0x3c2c0d28e15061a3914147816482e707dc726816f1ac6152c68c80d9024600f423384731c9203dc3ad8173187a16c20b9cdd502de358c0b2816902e636ac72285911d0507de6ea857102de358c2a58d19024600ac01e816502d205cc6d58e451b02035c0fb8fbf1baa05bc6b181691b56168472581751ca20f241e78e49090a391a0fbc1f103ee38547658e088b43486c2d045919a5e0a442c880d68b633cc472345a182de05922a5c16f1ac637542a5816f1c9e056c648816524361014725454b82d236aa248c5711ba905be6ea84911ca24bbc0b7854b1b55165e02a8051095116460f88e14892312447b78491238e37546d5816b25fa338a248c489092239246ea85711c9a0f2c6ea813308ce1fd22b8c0bd016e4334648455fa40a1e4a2aec3cb07a239241cb8e46808301041dec3cb0779156e31288148aab009460e41a5872e016c89e91d70aba069480485dc8a9f18143c044618b7e044c28183b108c1137e63b8c6d02e2320a06ec36907ea13f40a591290cb2192c329865b223d036e06e80db09bd14fe27c927281df03bc28ed085075e452228ac23702a23daa15fd31b06da0afa24bc5950c8103ce98180f302c1112e772844b06f64922225c44b1f22125c286cf7916a9125e7c88951169a13c431b8d8906f639740b98dfa8897068c31b849712a2143433f851508f2068c31b8ee10cc2310489a8af908962d02286cb0116ba044c2788d88876f1a1c33f83b70973020402944979f2225445af8b7716aa1a945a4849716e60dec41684790c1a0ec43f8908c892f25445af84f507e6108c81f851508f110962618018829f053c0408a67020e059c76480830d3a0b9425c8a5f092e143430b861914ba2b8c23c913514da1c441d884251a3a3dec6f7450d82ce09cc90592090c85125e0a7808114ce041c0b38ec901063de453584b914be125c2fc92091f66146c279902706fe142c530414f8a1a28e40a7851d09e6142c5368a5d092e1c2c437886b0ff6216c75d89b726ae0a8c163846b14cd14762798a610972297c24b8f79204e29aa0a7c14f0972297c2818a5c829f28e47bc8a6b0a3a298425c91c31d06053c28c928918c9147637584970d0612e452f843509e240ac2d8880114da413452590a308f112e625c850d9ef229aa25cc4b9034629b225cca5d0d264d94530400f865a041c1c58ec50cda003a24bca6914ba125c5368a4b216e141c4fb837f098a1a3c7bc8a6b1cbe1e44530850922b6297c8e388a2892f29749208a61092e135c52f8a9d0ade163482f8478892f299c2c7851d087e143425c8497209a3c2228ed24114c2297c27a8a671ef229ac2f18a9d0ade1fbc816450fa552058a073c0e701e60572275c7970f8d0a3e066828e89d30db40f3444b82264652208c4e90c2e1044036844a89d3185c2168fea87770cb41dd40138a1a1af400944d982223b42267c6a121e6445436944bf8d061a8434b42b5859a0ad2258c3a3004d0cee16b833a801f003c3744475801e12c21ddc00f077506d600781b488e3003c28e4457801e3bca227c00f18b5112e0078f50886f003c4c9442b801e33e220ec00f0c79060e0078182882b003c25f4411801e1c22200c00f0b2d0ff600793388573003c15c42c3801e0b0a1e0c00f102d095e007825685bb003c16e439d801e0e72008c00f00210eb6007926086d7003c3dc434f801e178215ac00f10a90a6e007914684e7003c4714217801e29020eec00f086d061e0079216824b003c2274111801e3e8a082c00f069d0226007845680ef003c76b4065801e3e0a030c00f2079017e0078fca808f003c7fc4045801e3f22021c00f1e4d00e60078f64806f003c7804027801e009a00cc00f00ed005e0078eda802b1794225401386f21c82007c00f1ef2004c01c80170032266c49d8089002a2554456855b0436041200bc0390026010c78b8016803300e4009800f008e010c02280190b7a0a5c3398933056605141b688a5105615644398060803300e4009800f00be1aac00c8361006e24cc48b811300620b5c02984eb13021aa4436886b1f6a3adc188923f06322a0c452403780260d8402f800f008e010c04482bd0c360a6c10b89910ade0184437886b103a3adc032823d024a044423c8037030e148449441258026003c44f888909d60772088c3610c9e0182032c923111a42744824061801e017c35580190e2500e601c8625080101263028706802f004c00c800f008601141bb806119da245a009cf790026233402f8f7912aa003c1ba86ab003200e42108f708027004c007870d008601141d6851100ca1ac400b836106da19cc0aa88b6802f019401c842b0d620fc40078611075a017c355801900261c342108049002e2b143f3886f0fca105c1d888c30aaa044445a88c70b2200c43e54065875a004c007870d0a2200e4289806522ca236a032c019001e017c35588b921e621ac75b886d1f6a0eb4009870d0856012400b836b1246164408889051822252a031c1250266361202fc043008a3194009805f11761ac44a1405f8026010c0228061124a0f0402f40618026003c3868e910a21017e009805f11ba003c01c85130e1a4594288405f8026003c1b68f7912ba42bc00cc013056900561b6800e80270114009804318c9004e1398015002614240ac86f900720184031937d21260ccc1c58385068e))) (q (q (ReplayFast.packedGroup 6 0x27a41d289eb0d4a09d44f6855113c604144ef89dd1e8e184443687d717d6271c8b284a308ea317a186cf79054227b418683171ef20f1c4f089ef13da132482a886b10b6178c08289dd22ba1402186c30d078e27842a8855d13c515467bc82a109e227b2186c30d0a0302044e3430d9ef20c344f789eb13da178c1e389e10a02279c30185750aa2277c7a5925b13c515467bc89ed0cfe0f1c4f086eb13ba1a2c2a8915c8a033de44f686bb0c3a20b477091a306c226d492189dc861b3de41e389e113d61a944f6867f0bc60a8430284c90c8e02041868105062d13261e389e10a02277a1e3cf79054227b49b2831789e2278a150cf7913da0a844f7831713d2178c1e389e126ca278c2e789de878f3de44f682a113de0c5c4f489df129a3d1c4f1886f10d61f6c42d933b0cfa19fc4f584c508823d8c22d43179ef20c5c4f08275054227bc4f6933313bd09d67bc89ed0d0a19fc13a89eb0b2a131414a43179ef20a844f789ed26ca19d44f142a18542278c285848f207213242d842a19ef20a844f484d713c227b44ef86530d4a19fc34a89dd110a221c0a58b931006200478987e5103a1f5c18b89b5043e0da43b38f331dd60eac1e3431789ae27841bd882d211a279a150cf790d2a27744f685e3062e278c4ef80dd136a18841bd8f91105a278415089e68d2b004c1a58f6f06f241fc7418cca8ceb1a4c4ef44838d3a041c01c846285730fc424141df8c360ae40ef466f9ef2044c59f4127807a049c932465b9ef22a4459f8ccd17c109e678882788ca70e944f5455d874a0294233855c82ff3a0c0bf42f5835e1f443cf82f48ca31bbc1dd4489827612240af46338c0a367c314408d8c6640c4046826a886301d403684308c9f03fc1e0415fa212471c0af46418fae1e7c9c9928b05dd18f64118e05235d0d0e1b6814b068517461bb8f0c8b8f117444e81668b47096c276455d8a1607aa2aac03903ba040c07f84258d32009c01c83a308b646d421244d3a3122f9a02fc05f254113268a7851888ef041c22e44378af2171a20ec44b029d0eee16b8365077510464c587a71ce90eee21a8ed50a7e10d498f43a18c1243721a4c3f5076213d47a291ae865704fc02f430384b6082c64084ec800b001489741c9806203a20d0c36508c9067e0538b44811b186c04640e981d2072459640e9833e03a458e419f833e2c4c0d08b290606135c59740e9833e2c4c0d08b2909ae03a4597429f86ae016a0e4c1a1053e2ca20cfc1a11652067c0d08b2903920e9459541c98cfe068459481c9165e119c6208b1d0a16219c8268b0b0b461fb459341eb813a14620d0c1a1165e0cac1bd808514a6035c152827503d643bc59641eb83422cbc195837b14a60de457d81eb163a178c06e8b0a865707ac58e81a1165e10ec4168b13164e2c2c82f856f0aea2a7459541eb83422cbc312850b209a2c9c0f590c71a0a2cac5898b0b0aea140c74441eb83422cbc9238b2d0a1640e4529904d07420de40428afb01ae4bfc1528a9904ea07ac931812483433de40d08b2c8393072458e829f165a0c0e3498b0a839303a40cfc29f165903a673880e9033e041413a81451bd22bea0d0c1a1132e2c720d0c605033e041413a84e915f5067e0748145020a2bec1b6870d1616141c0cf80a51d560d540408a98833f17e4163931307160dfc3998a292322067c19581c881d3041457d81a101d219d4585861116260db4562886b1d6e0c0c3868163224a11dc1bf822705663b248e685d11eb90c0e1b685ef04ea0d5c98d91e909a62a6459583bb1651068633e867f0d0e2cac54c91650882041c8e684c90dad003e21b800f0a3d05de21b81771cf20de4781400f820e10dc0bb8e79069212cc16c864520e20504007851b0342110428841a185b20c0c7a9869d0aba118c208829b0aaa45320bbc10705b21a748388f5302ee0cac20e81a08c57040400c46159f2a057217bc211130505b60b682f68bc341f46fe45c7901e04322e2c2c324f50a761d79072852b0e9c373408d8466023414a829c8b7f2a440538b9a8b7b2b4427e8abc8b6f170c7f044ad844e099c2e384ac8b633a0c67a459d8b3a2b5a2d0cad516460c745e4459d964a0c745e5427b84f62f422c8c3af02cd14c669c8c6f1a7a35242988d34871300d41c443a7874e147a2b8cd6519ca05c46eb456798d231c40b88c7c8abb1b04586454b89be092406b4535886a225a24bc56d23a2159a248cd950a2112161aa805a88e30b5c10f860f03aa3fcc7d69157104205f429a43c9865e0cc408880350c8a1b7c28f43a786620cbc08843a5898a11c428f40d181a20d3a15ac0d91fc500d616682cb079200d415a80450dcd050e7d28df6806b01cc24283a5059a0b2c1e48045006a1b9c0a18595074e008c08f4485859a0b2c1e480450dce040c15a428f8d320a3a177c68305dd100624b9180834f069c66f43d1829a0dfa1e4c2cb059a011c19882cb02210e961668de5002e16747eb4337866e0c3637d830d06b20d544ee433793da2c0c1a98aa0861b0cdc549428f874a100498541f7814e2b0a0d2ca4915220d644e241739a9e092c63b416f86e60d9455a4165a2ea0acc8db412386ea0dbc59e40f79e3a27fa02dc49102e607dc726816f1ac6152c68c80d90246311c7e180f707aa0f441ec83cb0aba1d547258e471ca6392489e875f00b6) (ReplayFast.packedGroup 6 0x4144fe8df90471046608c82a50e8e016c1ac829e82730e0406b41198232048c11d81f501ae04e41c2412783e6049a09cc625109a032c9af8c4b02f62fc434e813883eb04641bf805b024608ec2f3862501ae3f741c08305020a0bdc3a58815101e1d1c39d877b04321ab427f8d330ac201240fa81cf1a8233246dc42f7847618947ee8305144e0d640ab82d905fe0bdc2d18019037a137c06988d907b710148644305875e20e40b042eb9ba633846af816b107236a2091c30502462a3a14cc35906a617fa08cc29902310a7e0408156853302141bc80d7054a1d1c14f814e838717e416387f2811b070c5a98789053e0232135c37b009502360e18b530f120234104c48502ad070e5bf801317621e240828693173d06fe06b817f810a012a046c4b914220b1c2048a11058e17e487b86430c8a06fc0e18617174a476c23b408b8b120baa025c209023220b437a82bd0116012c0bf808d04d63d0c14c801d2375082608c82090986131c0308386841311b408c871f0cd6198422d851f07c60f6a045c1190c4220b40378075011634820bfc1190c42494c4168643230a19141048298823310ec236811902fd067e0a78479033e2d145118b5088df052c31e446d8876117a230d03b1f0a40921a5ce291ab211cc71741779d0e2fbc80c401382ee39ac0098379189e0d2a14dc29b0e4505de1bc817685370294385871105361b2222fcb1f02d905de33692e10cda117c35a8385070e11840bb8e1b23491186108935f1b7a2214167445f86f22ce20f4c1e91dce4d8a20cc09b125d102e01a91ca8813113c1c542eb8c2e17d434c930b0a8e45d4951934c85370754307846085172de405c8b74850b147c28c88050a2214f4472420387160a6c39984d9022200641458ffc83f719bc398418b8e62196c384412f80ea01bc02383eb20b5036e1748f7a81732c140408ab50d861ca434380db025e217c19e8b6116964d942368285017104be18e82e505a6140439486870f3e1f5c1799393249606ac2b7858716d1036e353831d0e52036c2518f1b1096216c6c582ed22362da4205856f08da2d2a06dc7290d0e04bc96487a301b504be07a86a7063a1ca434382ed22362da434c915b08be2d8421992e30405036e07a845d073e1ca42f186a70d0e24fc96482ef10c2217c42c82eb03f61f6c3eb8f7d0af23c6c5b4869922b62d841f984f10812036c214812e817311b42b7857916d2102c43087fb08d6181c3f283f10cd2106405c902f10be1f5c78d8fb50b02160c49e846f031639d2205c7290d0e0b946c5882b0bfa102a236c6070e52178c9c988510ff619a4314428587522de4394867f063a2d5c352888908f20b942b7857916d215241428d8b1056102e394833d16c2151c81081bb074602243278160850b1ca433f831d0d4a222423c83a90a9215e45b4856f0756178c16986eb127a218442f88590fb61f943fd8fb50fae3c6c253846d08e611a434c90210626467c3348641073e16ec235841b050a102a2a4c57916d215bc30387290bc60b9433f85c30bfa15a42b28ba9140219a48db866125920fc42a4886110be0e7c3ed87fb0f3e102c316824705dd22263039028910f3f6c82191cc910b0ff4163900e8a7b10fc0b0914908ba14f41cb903b09390dae09f836a91070fb40a0801890fb1ba416b8720897b041c96f43e5897a0f92269cf7909a521e67bc8f348b433de42d045bf9ef216fa2a7cf790a9d06967bc81a481ef3de407b43379ef20cda24ccf79093112567bc849487cf3de41f347879ef21e1a43bcf791cc921d67bc918890e73de4801485d9ef22172434cf79184d21567bc900a909f3de469f48439ef243420a1cf79028520f67bc8a64906f3de46e548359ef23a32415cf7911ad20867bc9384903f3de4802481b9ef23fea40bcf791f6d20567bc89a2901f3de44d2480b9ef223da3ffcf7911f11ff67bc89ae8feb3de446447f19ef226523f7cf7917ad1fb67bc89ac8fd33de446547dd9ef224723eccf7912351f4e7bc8b328fa33de459147cb9ef22c623e0cf7914fd1eee7bc8a468f733de453c47999ef22d223cbcf7917011e4e7bc8ac08f233de45ea478f9ef228c23c5cf7917311e267bc8bae8f073de455947819ef224e23bfcf79126d1dee7bc8bc88ecf3de45af47619ef22baa3afcf7914b11d6e7bc8b108eaf3de459f47559ef22f7a3a5cf7916751d1e7bc8a8c8e773de45f447399ef229d239bcf7915211cc67bc8bb28e533de45bd47259ef22f82391cf7917551c867bc8b368e3b3de45e947119ef22e52385cf7915111c267bc8b9a8e0f3de45f347059ef228d237dcf7911551bce7bc88a88dd33de45b946e39ef22e1a36ccf7917991b5e7bc8bc48d933de45ed46c79ef22a82358cf7915e51a6e7bc8aca8d2f3de456a46959ef22762345cf79138519f67bc8a1a8ceb3de450946539ef227fa323cf791459180e7bc8bb88b9f3de456f45b19ef22d9a2cacf7912f5157678680c9095915460a983c08a033de45bd8a011e422ad21efc1ff03ea3542145d12505160f7a05ac07b016a1d2c04a4273858e09cc30d93568993420439b442b813e329c65c43c7a062147a034c06908550c5e90d851e85431a841b990b70fce21b40b88ea884eb3de413a89ef078e0a844f6863709e2278c285848f061b40e4434851a84eb3de41e389e1061a)) (q (ReplayFast.packedGroup 6 0x1ac436386ad06c20a8c9a3837f0f06125414188430c0a34cc6a088450ade061437390871bfd00ae015805b06ae006c6df824b1906093408f82e71856038c04283811f0e334405d8df3010e0ddc0b2816b1a82028451b4087854620ac19b9347209618147058c0e8057016c1ab801b1b7e093408f82e7005a038c042838106c20a8c015882b066e2354356934706fe412c1418d331a8215bc1d7833f0a9100ae00d8dbf00b6092c641811f05ce038c04282a306ee3e1c6688105005607dc0d2402b80b636fc17382411bf613c401540798ac245f2015c0eb152d006e071802b027601e400d80ab1b02047c042838106c20a8c9a3837f0506021a055c02b00b6006c6c080ab023e0b9c09d80e3010a0ddc1e8815501f611d414240fb9fba045c7bd853a8037021423b801a81d728fc7cc8ab88157047c02d802b027604c41c083af0156006c6c0815b09be092c246819481570ebc08f805b05ce021414181e308ee0dfc0cb8d8102b60cd426f824b06b62bf40d8407987020bfc16c808501d60dfc1c082fd027600ac08f805b050e01e403083af02b60f1405540eb87024c12055c00303f200b409887410002137a043c003166a021c2718d9d210e03ac7108e6907963872043c05b0262065441581f905ce1dbc3b887770f6644cc193916104de412c24a401b80360a1c07d4079850e0e047ca82fc803702ac30a801b01c64a8200dc11f005602141bf8335027601e40ae80cf023e00ac09d808506fe0cd403c815d010e08dc7638667003602ac00186f901c625a40b281171e5601cc7ee8b6d227248bc2608b3482bb016c0ae8541075e092c17640ab810a0dfc19a813b023e016c01580cb1f0e02ac03c8541049631e40ae8169075e05ca09dcd2f027505ae8dc820504fe3184276413b9fbe038c09d840282cb0ddc8dc83af02c20d1c41c8c611fb904ee904808301f725a406dc3af02c100063bb8fa905ce092c00080948057047c02d838102ca380c01f80db057a0a1c07d8cd502e20a646a78073026e04ec689816b1c1a00ac17480eb1ede05e43da8e0f1c22124c73482891ee63cba06dcf0f01b505ae0b58cd4853305c46a7883902d705ac6d041658506078c0b291551b02036e66a80fb023e016c0b88d4f075e036c689416585060592132c29902ad06de41b815681f702dc2e58f8719a9038e08f805b070208ec16082c704ca0cd407180030baa17c409880b7036e15f468982e91a4a1f143ac80fa8afb0ebc0b88d4e836f016c01682e703f20d6c3e287b30ef21d1419381b1036e444c1e286c30afa065c29785ab26a638922f8c05b19aa0b9c1ad87c50ef206c4889819726a6336a2eac05b1b7e0b9c1ad87c50ef206c4889819726a63712071c2b301c5172e6df80bd190d1506173835b0f8a1f1c3bc874f22260254644448d80b60b9c3b78fa90eee06c40009113032e02549a98c8885db31dc0b48c7883630b9c0fc81b084cb0acc0b2c08506fd047e1c0811f191e37447c38cdf02d6369c1c08dd1023e323c02d8d810106337c05b815b1a2e3dec1768d911c0d047e1c0811f1aba374494081691b02369a08fc38100b6374405e85d5032a1dbc7d485cb0496381c105823b0eda1d443b98029010a0ebc13285f1182e059491690491c260074010898f19be047c0bc8e40823f047c6218e69091a124c71d867b1e0a150472145f186fe37749a3826d19be449c0b581791b4e390407588391cd21cbc31d45d58baa0ebc66445cb985e02546d3807b1b02337a2e1c20b0b4516ee2ed85d30b9631d22bdcdaf1cad15a628187308acb183c8c641af8fde1c140d786b08ac30ebc6884555a19e442c029416d97e247040b645499ba237d43da8e008a4b19d44f9835513990d4e286867506a61a6a236c52508d91146439870884e71c943ab873717c61ca205fc0bf24361142104c209066a1cec040805b00a60d5c1398a328413082439d42678566089c2fe8a2904ce06ec2a3c1c1013602642aa453d8bb64cf2280c04302060a1226ac1110a3d12e62da859909b10e9e36f83a684071a3c22d40438086080a23bc2831e0e45541bf446d975a140c5cb44498d1e12cc2fd843f182a1462221c5fd05c240841d1802702a24ab221dcdcf1b823512212c57f0af6014a204c107098e059c83d8099020e110c222882700710c167758db885ef07cc7ce426f905600c419b4221853220da10ec4bb0891048e4c5886b06aa195c7678eb481c73c3c8928260802304140bd82a30102055c0098123043a2c845e591a910da1e7c008810516420b4c3bd868704c2059c0d580f526960bca008c22102a205ec0718105043a2c840098123179646a44378fd10102055c151877b0d0e29f4170815b002209bc2fe81bb24ad09be0ab877b0d0e09ba008c01104df2edc13782b9170909be2f286270be108860b1816115c63e5210ec0e3020a004c40d817b02461794170808102ae13c440a880f0e8e1d2c39d8609054e46a435684ff10de21b443588711f6a104c3b4821d028a13548aa816302c22fec04c809b02061e442fe8424843b0fcc27083f70cb210f4486826f044208740c787270eda0bda071c17b054602041708f7501c60e2c864935f1f110bde0ca810b0262064c0fac271062905ee08c89c10f1e05ec7c081f513fa004c4cb8a3283eb1e3c2f180dd141105ee08c878f1382) (q (ReplayFast.packedGroup 6 0x1da41b981130ba6016438840858a0a1acc879886d1f6a21bc40e861306e6044c0ea8ff321ae0c5432e86cb0a6d01ee39186d706ce1ba41b985050e1a044c1bb90990a2235ba03cc4650ec2044c35981cf062a0c6424f82d1213e3a2a02cc0a7192e064a02ac33509a6014c39187070a0a052c36b86f7028a029438890b70c2221bc43687e51f6a3ce40e7868f098a47340778f5b07de415c79886c9076210ac20f404f8096013c35d837b0535013e3888723014a013c36b850b23064134310829a809f140c02583f506f60de4385846f0dd100fe198821100020aec8298061008e0114333866d07d61b8201ac2190d2900be5718162805710b428f401b80020e12005c6b110861e0a004c001059600d41e980091cee0e12004c2c705960b34807810309a9001e35587ca800b09940db4001800a0ebc00080050b22096c90540058002082c08f805b0702002411d82b3058a096c12e802b001605c400d8281000a3f7c26f8db122ea0804014803d22fa36740d382b50a76001c67e802f1a060f645a7402f827e0df2003c02920ba462c3a680068037302c6c08c20800b00ac005817100120b141598ceb0002097412d82c70476047c8be805b010a0e041408fdf12d2137c8ba8d9d034e07cc15a853b009e00bc6818cfd03e600a401e83cb08e603f43a280048017002416282b319d600ac000825d04b60b1c11d811f22fa082c02d8085070230ac00d8c83050200a47ef896919a201ec04a874d0f9a1d643b180f91a2200fc700804f1bea015408a800b005e37bc1e58ecd076a07cc2a681e51b8900be311825504ba365c01790c280ab30ac2338ff507c2155c6f68d96809f0fb4195403f807a080465a91c51be60dac6fa402b9a960004004825b18ee02f460f825d0476047c8be8281196201ec04a8fa9239100260048f0f023e013c02a8d5703e600fc6a5802b18ee02f4014917d1f7e013c0158c77001200041058381010e016403c8d831b0a480c1ec8d8e810f034c46c84051b1101e6632820b00b2144c6c14055800200248ba404f801200048ba811f009e07cc6ce811f009e07cc00482011c4a30e4000820b01960b3c90e86311945013e027811f000201e477f8055061605a46ce8d811b45015608f800100f24074172804f0012082c0438055059d021e0598f9c80f3013c01e80090056047c8be8001041601e47ee8a27059e06f405980d302e2137c46c8029032a45f43b88773196a478c6d8854319ed01e6004811f00020b3402a830b22ea02bc6ce4055809e0024015811f00aa3f7c7ce804f0012016c0428361054609d41ac875f0eae05c40ba90f1043209e202ac2cd015d013e004802b023e45f4000838100363c3c64180291fbe1b7401e80010416047c1c080d324060b3c700820108ea37d441f83d906490026015811f22fa000402d838104da0aec15e837705060a1c7ef805500f2013c6128c290036320c6e28cd1014a0cdc13a802903e60b940c482430646049c3d787510012449c1d588f0809f3f7c02740799fbe45f46a58c771aae00a40f98c650a2606546c287711d9a121c6bf405580560a1c7ef800305060aec08f917d0002082c1c080551a9631dc6ab8d83005207cc7df8059878a0f541eb83cf003236146d88d77027e150c31c405580560a1c7ef800305060ddc15e82bb04da047c8be80010416016c1c0804f0036320c6e28cd11be6029419b8029012e07cc17280f90f6e34441e2862a809f05c40d38cdb066e07cc1728f9c8057013c0158001023e0e042e18ae300aa01648ba81a700f23f1c1814079816e05c4001917d1aae07cc6c191870a5e18940ca8c950ee235dc3ea85431b1e0f5c2c28f091b0d016657180010b8600ac08f805b00aa25a4041815b2412100c8c381e50a76367417482f680ab2a1c00e8d90805700041c08d4b0036013c5718d310002170c08f805b070200aa027c0cf050e37f44b4402b9a22333c06c8fe3040207cc7008dc50b12079200dcd271a81000608f805b010a0e04071801b1b7e0b9c0fc802b00aa01640008c8300f2344402780871a9603643ae8d410506078c00e92a0809f006c1c08085023e038c015805500b2000464180cf009e016c6df82e7005a30ac6fa854907aa0f2c6f98def237216ec02b8486810f0cfc03cc07900360e04042811f01c600ac02a80590002320c0ad8f8712d101e600d8381010a047c071802b00aa01640008c83019e013c1e2805b1b7e0b9c01691c7026e00641098e010a920f342458dee800336fc0fc805b05ce092c00087b1064e175419a916304dd00ae00d838100560bfc17e82db26a601e41d78d4080f3006c1c0802b05fe0b6c9a98dc5007e0bf408f8dbf03f2016c173802d01c609d4080824b1906033c03c821300ee00646f9911d07da33446fa80bb12dd01e600d805b0702038c17f82d905fa36fc13a82db26a637148b8811f03f20b9c04283611c02302403c8323075e45f203cc1990f5e1ec43ba877703b6075c757860f16021d2c0f38b3c8057047c02d801b1b7e0b9c071808507020d84151802b0d2a276c4e385d50d5a0cd413781b7006a27542f18d330ade1b9c042838106fe0aec15b8283082a42146a0402b823e006c6df81f900b60b9c01680e3010a0e04125824d0482320c01587ff1f0e3344043833506ee0d743dd87c501421d140968078810f) (ReplayFast.packedGroup 6 0x3c665d9109179e2892075c0c31f81038e004838681b31a0c33f87ba81a73aec51f40cf816220a489284ac818b0cd413740bd89f630c205dc507185902de27c85348057130c015407580ea077a055c5e50741029630683488123139404840a38cfe1262039c073051d0286004912c810b0854441407b89e22c1a027c4f30a31010602d8085009e01041ab8355037e012c052837b06c21bd403d814b09a2068c05085bd14862b1c10f814704e214d2050c33500f6134402786eb0d3a041c02a805301e60edc507869f07750216027804106ae0d5419a808515da28bc029c1071916085c34e840902ce14ac04d8ab68083013c03d84f10082004c22580a30082004c05080ab0d76420c052807b009e02dc8138052816f044c0bb40ab829e01ec23c860f0142119c0cf4041810a2dd402780a300f602ac5d6804115da1a1c80c404180f602145d6843501da0102055c04f010a2dd4051807b26fa2bb434383f3067a21647be84dd028a1162051c08500f613f45cb807b09f2028600981a316a1025628f8eb30035021e259843f0d7242c41d7849d09661a3c2fd82771fad0216052807b09fe432c027407b809e02540438b5b00f60d5c1aa8a1715a2085c34e8ec9020e3424295899880f70254052807b010e249c029804f16b6012c1bd8a7b043e0d8433f833b0ab221940424087809e02540098bc700f60cd44b28967010e2e7405280530d4e19fc13d811306e643ec43688711f6a1f5c3b4863708ca2b4416c8c3f020e3b2484f8f5f09960c640b3814522ea168c36786d123da064c1ef84a7094a448204ac105014601ec05280950142044c043846d1fde013c02980b716ea02ac20890850a262bb46a58d83018a3dec0838d0e816f01ec05280a102263fbc37b8053010e013c01890fb168a21bc436886b0c221f947da885b1cea2abc34e80ef1ae2306c1bf800104da035c74d85af20c208fc1ad84eb055902ae05280a10226013c03d805316ea10448b28aec8147021c0528637012a0284089846d1b19028603d8053010e02945a8803117590256043850b091e3bf428e830c80f701ec082809480f701ec920809480f7131405280a102261acc7f780950dee021c027868f206a3d6c07780f51e6201ec5ba8b9705ae028c18887a70f3a0154576868706aa0bc2051c113063227e435b919517b901ee043846d014a028408986b31fde01ec5a290b710de21b440e8fb50772028c188831913f2405c35b85de81471acc32e908f09021a443e1407b810e11b405280a102261acc7f7804f05ae02ac03d8319065a0c4455e8355014501ee05580a1014a3fbc02789f9202e1adc2b7807b171a1034238886b14e23adc84e8a83140d02ae05282d70142044c3598fef216e21b47da80590621028604a8087014a013c5a88bad098a40d416b8b7d01ea42dc436879f00aa2b1c00d868706aa0c641784095812a01545684095814a02845ad8095178e16b402740a38f4e3ed475b886d1e6e16e488b40a1814a02545e38373010e2f445ce81130d66028c74b8ad105a60c447da80a110da1aa45de40a3809e0c640518c3f2121028e18c80a5012a2f1c1b9808717a213145ce81130d66013c37589f9202e195435b856f177a148c354886f10d620747f9882f107629ec184823106ee21041a884691ede35aa050c6b7014a02545e38373010e2e7408986b3170642dc4368fb506220b4c8628ad0812b13140438b9d014a228418c8b83012a2d6c83f8a7b078e14a204acb83153a15bc450831900960d842628087173a029408986b30d1e013c37582d706221eac3d38fd1103a3adc11e909d177a285c2c58bb50a4217a43428533088e2102043d365010e025453d8377069a3a9483780f102a2199c3368027087e025e259829d038902569b2809503462f1a04ad36509662e0c15c84210a3d021e0d1936516b6249c9b284b5178e10fc052804f0b5a41ec5684085809e17bc37f407b8c22182c5c6407986da048a02cc319003501064ce909f15163dd4052836f028a1acc08984db1ada3514400880700023ed41dc876b1ab2422c2408193008207d200dc01b0715013e390804f00f6087438386ad09761ae403c80590dae42e43b082d30e22147c30883f5216e0dcc210886f10da30b43f38fd10fca3ed438584170752021418c8311021205f424e84331861021602790b90ec21ae437386e5150615bc346864715761c7203dc04f0e2212cc03d87070e4242dc4368fb50f3e21bc3f2837300b21b5c1fa861100a6134c35380790fe24df428f87610b8e108416986831fca39d407a908905421f9c20b89e505e61c2c05181ef06ee0fa46ed407b8346013a03cc0590dae13f43884059a6ca013e027872080ab0d8c0008a0c809f0154027870680ab1c8c359870d0a0a0dcc03d870b21e621ac75b80590dd221f402a8f3e80b301e474b805880f701ec03c884900b101e639180590ec20b4c1b981130d66131438890b710de21b440e8fb506220c644fc86b70dce4b54364405986e61c8c282805300b21d842328fb510da155202cc05900a6427c43a405980a621d41b987230a0a044c359870b21e621b47da84650ec2016432e8f3d0621016639180530e160214364887506e6141435990f310da3ed4232876102260ee403c86130a6e120425183a900b225642b640598e46141435990f310e2))))) (q (q (q (ReplayFast.packedGroup 6 0x15a20aec06d015d048e8a4845d1cc60e5c83c4097870e08141c24095888a41da02ec05d0102003a02ec01300ba0414033c01b00ce066473b406780560ada02ec10500ce03ac02e8013012a025c091859d02ba4cec0db885117121fec009860724ba06147ec41b780262c949c9924b030b15bc0db8bba82bb004c59282d30d4e218442f87e51f6a1f5c9c992c50ade2f041638a8106de1824232830f1746073c2b58b8910c60ea41f891bc8247048c0a2806701d6017404a809700260cf42788c4110be21643eb8f7d202613cc9bb8b1b2726492c2b781b7174d048e033834d09e23dd204bc013020a2f2c19e885918823df40468097028a3a8c1a6815c812f13c480984b3009d025603380eb0bc6181404a809706c23a3c751814506e62c8427f84f10e7d025e37582e1030a2ce47478ea320de145433382d10cda19e40a2802703e2025c04684c9210221b40fe8fb51642440c7b4812283fb10d495b84f683e3244c4408b20830b0ddc0aec0010022035a091c10509e22c84607886f0ff611ac5c24095858e019c04a83611d1e265c2fb409583a61a8404a410f85a6149c232804d1e35025603380eb10da1f5c04a80cf803636f49af921080cf033c082805d021e1dec3a58067024613ec3c541238ade1ab4082877b0c0a004c40d870f10de21b40db87fb0f2220f45fd8435011a1afc3c58b1508d6187c008406780ba043c3a582d3019e1ab42f28815101e04143bd8605047613fc1b9870f1a6621bc43680110ff63ed41368067084e10a409181fd0636158a091c3730d5a279418881f10216158a087c0cf020a0174341815d02460574067805d021e15e42b78105036e180a087c5810af215bc3508683047613fc98e886d0f3e3ed43eb86d1030a0b4c1b9910313ca149c73a84a9021e1fe47e1877d1df20bca0aec0cf00ba04142d0831d02ba15bc2bc8185836e03a20aec4ff263a21bc3fd8fd90eb5048e09190e306e61f42067c01300ba1cec0098757019e004c2b78579036e1fba067c013272621443fd8fd90e11017602e8157020a06140ae405d82ae0414009805d06c2145410e80cf1e19087650f8aa306de2922102c4611f750176075801300ba23ec56b84f1067a31044088861159a2b9c3f286bf158613f42118b152112187c524405d8bca0cd411d86a103a63ebc435835b10b61f2419e933b11be238444883e7152e06dc133856f147e438c24d8d330c660a9c18f805c82bb004c35887ff10161a5c363837302ba173c2eb8f9b22c225dc1ca8321063e39820aec4ff0c0a3b6443687d71f6a21bc3fd86a106e60fcc2f2815d0cba10d429381b70ade048c24d831f058506de34c9153088506162f280130c9a192433f868301461a5c35883f30d8e057630285fd045613fc1b98ed910d6104c270814522aa110c2b78d330546098c2a391988247181427f8faa8187147c02fc4410986131426380c305fa017c141820501e206dc093820f0b4e476c34c87de80bf017c061c4c7098a130c37b815d09ca470409180c302bf23641ed84de82bb131c284815d02be25a20aed1cd07f620a46f540c3910e3a0c8238593018601b40ae86770439048e1418123030a081407885d31d06095a02fc2fd0106131c26180810036017c17fd13101850bf6892850905f73a044b442f988821bdc17d82f91df62fca17bc67f0d061e0a176c3af1ab50ba68728261261e16da173c195030a0dfa128c7fb0c5a3c4c968878504320944412811903a20c1461183ff10110b6e08c878e85b309d432980310f1d0b3e38282a50e6d0b3637c844885970c1c29e42c9875e32ca163c3770566174475181510aba02b2161d19700cd060e0c1803901fe12c422d4041a6f20102071c0e3008100ae0158040857b18942aa42b78a02010215ac4b900810ab61d3804080130024020404380860102150c625084907a60f480408117022c020429d8c4a13ba145c6250515070e0e1804085371064020407580ea0102007c00f00810a66312889c852b1894218428f8c4a171a144c3c900810a1e1c48040850b0a5402042838b8a0102140c3a5008109fe248804080e701cc020427b8abe010213cc4d9008109de31283b684e314e402041b5836a0102137c6250e5d09967c6804084bb113c020425b9dee010202bc05700810286050804084ab3b44020424d88020102125ce790081090e98380408483102c020423da356010211bc5c9008108763128a0a84272dc4020420b925e0102102c2c300810806164804083f3189480041f78c4a21ea0fac6251c3507ce3128fdc83cf189451341e5900a01020f1c3ad0081077e23d804083b72d0c02041d78a8a01020e2cfcd008106fe4c8804081c3038402041b7a1ee01020d8cfb90081069e26b8040833f4a8c02041998e6601020cbd191008106569898040831316d402041859a3e0102088c111008105f67c7804082ef318402041738c4a16920b5cfd3008105a67f4804082cb3f54020415d8c4a16a20aac5890081051e2cc80408277163402041378c6a0102098c62f008104b630d80408257186402041278c2e0102091c5f90081047e2fa8040822f167c0204101885e010207ec42d008103ee321804081f318fc02040f18c8a0102075c67f0d0e055a061c51f1d4e131c25980d7018603e4677812b01e204ac07540f988aa471c2cd815b1925) (ReplayFast.packedGroup 6 0x11e04086b102961e9c3d68eb710a6208c791924b008e1cda00ac0910e521cc40c2875706ca028c04480970f561e9c3d68eb710a6005439d80810d62492c8bc80478fde099c3824015903a00041b280550d6245e4382801b065e0cc400a81cf05260a44174809b008e005c1a7870907ba4b4c38a8724802b005438440978e521d5c1b282d7012d00563f287fb205e0ea41d88725002a48c2044c09101461cc43ab86b30e520d940fd818501121b641f980b7029610d429f8651039e4934401864b013e49d414b82b30e090226048872901121eac05940898eae1c240c287310fca40bc1d486370e12108c01083650112144c2bd40b381221ca43ab82d706ca1cc4834910281471ca41bf80a2815b2cc448640a38de21cdc10f83690bca1c240c285bf07e2108c20d87e11d3a31248188c048123068c03b804b06c2028c20e80b304d61ee43e080ad09f21acc08980a10ca2024461a853e81670dec3af40a38166068c04e826d078e01dc056881f0bca028c28f804f04de047405a86e308de1e5a05ac21f0c12179405380dd083620843f08c011d3902ce0d1809d04da0f1c03b80ad00960d842f2850d0f021dfc3cc87670846140c05390890fc61f840408fb50772104c3c191af014618dc359811321160b4c0bf8ca10942327c1de8310815b0fc41f986e281471f443ad83c301ba1d7a04bc059220502261b281131ad101de285802080eb041400982cd0a22419a001c00301ad01be08193770a32046c22a8cf502ea101c1f240458e36012a01fc377004900be6398d61195639bc6aa4025870e00bc02e82c1058a01140128046805f00bc01f921501c601bc5f8403f807e0e1a017c0db0ce60d340174071814610da037d03b107207cc1c1406386c2038c031805d00de0d841c3801b03e608440f381f5037a1644811406386c2018c0378387098a147c012829c80df01bc1b0803f803600fc11880971eb2059a01fc2bb213e0ff401f8dbc80df0d841c3406d86da4da405e886b0cba43d2031c289050d00a60b6851e804b000459c801b0cce19b419880770dc1008e056802100da008c289848900de25a2011c023088202b408280210a12015c28f8ddf238e040c4b48bf10222022403a837e804700840118025078201bc2899165003e02b40368509001201c406b8003238e059a001cfdf0006137c9758db100520f640ff80b3056202d40318cd0816708ec12381b503963402037c06d015a0084284851f237e057a036c0ad020a0194010850909e601bc00f8023004a0fe41e0815b028a376402d80b30a3e3ffc06184a302da46fc8408dfd25420d8429d871300da035c078886d10e2071c2b787d70ed2006c18c86d5011a08845ec8dbf1d7e09144f540b38dee015c173920880df02b4010850905f61104010815b00de030c2898dde80df02240a98021015a041402b90451bfa4a8428f8fff00de05b405f81e106fd02b644380cb02023ffc078912501a901960328105001203c402b838700b6006c12e837f01c220aa032c065015a02cc06480d582ce006c08386648167015c0108105005601940388513001208dc8e680ad017e153405981530a12131c8ac805f01ae035446c815b00b6006c29d882b05f20b9434e82dd17b20e6c1c6819b076637ba05fc06d001209540969356815b00240388085071501c6032802b0882008428486f703ca147c4438137026202b4038810308a645240ee8f3122e6169c8e685dd0ada0ce4146845e815b147c0f2834f0425019608b84c5206a3d6c0f2810300c900869b28021024a007405680cd0a350086632812500424a2428c40b18f16029c3a340a581021e4a050c4f9029610d435282d70ca2044c1b281d90f4e1fac23e409583460254025808d013a0dec5908a7d078e006c0898b85233a48ca04ac04b011a0274009809506f62c040a783c700362d1c18c8528812b012c04e809106f6016c1aa815701da0f1c25740918ef6024404a875481231e2c00985ff0ef6052c2f280dd08461d1c0528621012102561f980130bfe1aec30e878b09fa2c54401853f01232264046408f951e490c5bc40578026015c0b0804b034e471c02b800906f6023c0a480f0811f012c1bd82810012069c095808f078e40c47c580af01620804050806d003e03ec2d3408f834e471c4b48057827e069c07c812b0dea342446780f303ca147c18b80fd23aa024402b8095238e056c287808f1af605dc121811f04b602fc00d84e7006e09740f6805b066e4bac63f80e51bc633c429683d902e235d2072c0e5142a01347df81130a61039609981290a610256079805703ca04ac11e900e80af04fc37a80f901e6147c07e8d090122015c047815901ca0252079c15d02ce057409f804b0e3203e437a80f30d3a144c0bf80f9034e09fc1028dfc82bb03e40ad80e5125605fc09f851301e20354042801a827f069c07c8519210a05e409f80e51256319209fc51902f204fc0d39085209a05f409584cd001240e4100815d04f105e628c904d02fa04ac00482010036050413c806d0332403a0bad29b18d605d40bc8c6281f71aec24b40f983e2012c38c86bb0d6a19b43308441025600241bd91c311de00ac433851911ce113407c80fb03d2131c15a81111332083c07281a9030d0816140935f003507f634782e283e304ac8c141b781d61bf20c2c45110e6)) (q (ReplayFast.packedGroup 6 0x104c75b805302ae0b54024877b0296211c13383f703b208941118791087a1cac3ca878b1fb2418423582a10555012600e800d0bfe00f41b682bd10de014c0ab82d510da3ed43f282b326ca1e2c046841b205e027c4348ef1039e127c3a5403d803a00342ff836d0c0a1e3c2f3821b007a1dec27f82bd10de21ac75b80ac807b00343c7801d0bfe181401084f3057e0a7a006c01d009203dc006936500c2030c2bc856f00da00c4074803b8b0e06ec02b400d8102030c2bc85750b02160c0368049003a0424005836d03a621c43b484ff029600ec435841307ee3adc018868305aa0d0c81b8c57014a07642d98225044610f4006859504ce1fd201dc03d0076064a006c1d310e21da443687d710de1fec3f286a10c0a1cb4006872b0fee1d943e78753076a40bc05180510852165c08a862d10620e4c0c640a398aa028a084c01d02b9030e00e806d06da030a06cc26701d1030e0e9886f0ff63f6443b40a5806209d2036c081003a029442a931d10da1f5c7da886f0fca1a843c182f70786119418e899f2726143496281cf0ade4d940af93610ad601b40ae4049803a215402440a589e613fc010876680db21dc1d48f33029d013e0e485b08093007402481d310da3ed4302804f00da0afc2868465078501b6040801d0015013e040801d0092074c350860526ca013c06187830436052c03680a4818712cc21f886f0ff61f947e8801d0c0a0afc84b85b10d3241d43cc902f1fb20ea42ba82c902bd013e34b82bf0ecd012627984ff10e600849be8767262e1a5a00ec03f00c6041402e82db03a621bc789801d0f8219f488286e2806b492c341804e803b13fc031805d007e0b6c0e9886f0d4218142f283f3010200d400e8a551ee900d6325868301b200d4486401d8102018c02e803f05b600740e9886d0fae3ed443787fb0d1609d437d86f30d2a02ac1b88f1b08ca0b4c2c185810185007604085e500c6017401f82db03a621b43eb886f0ff61a840248d330cc6244400e831d0ebd0126040806300ba00fc16d81d310da1f5c7da85830b020124152801d05521fa43fa810f0ebd030e293804c8093017401f82db0b06179403181d310da1f5c43787fb0d420094000846b0092030c3af87dd0fb23a841828c228187017401f82db00c6074c43687d710de1a8401280010c0a1bb412887388137108c15c8d4700e501a65378b4124862ae2033c05300ce017c03481030112147a048c2b300e2056c8e682cb2285022600d8089052a0ccc00bc017058a026c06682e9027d02260cc811080d3019c010805f0dee05842728069051e05fa034c06701860082033c10900a601a468480890a56024407c906700ce01846ef8516812312cc091408980d23424084805301fe056c4958457041601c408d816d0ace1014203838f0ae246cc2ad4069830e12cc0b081030212058c04481970136014c00d851f00d202420c3c16102c6449407c82ec8113046c694405380aa0174029405f8042144c02f401380260222047c013011d019e0098066830b004c167418180260a2a0bfc01305cd002e009800a82fb004c1394179802606ba0bbc013041102e600980b882eb004c0c540c5802603120b9c01310f105be009816e82e3004c0d2416d80260c020b3c0130371057e009885c82bb004c42741438026050a0acc013137d054e0098f4c8293004c415413f80264d5a09bc013103504ce00988ae8263004c3fe412f80261fba095c0130fd904a600986c0824b004c551411d8026296a08dc01306fd045e0098acc81f7004c5bc40f98026144207ac013149103ce0098ad681db004c3ab40e580261cea070c0130e6d036e0098730819f004c39440cb80261c92064c0130e1103060098704817f004c36c40bd80261ac205bc013158502d60098ab4813b004c4ed40958026287203bc013116101ce0098ae080af1a648ad818301fe154200cc0730031013e169831d0d4e1e7c7da82ef05e20c440d9830e8097000406b40138026015a022c31d0d4e07544cf401d8f760a9434a401380b6020403b804f003a02d404a804b00023b9435a809d00261bd40f5851f008a0a5482d812f03ee09840b1917507322ba40b940b58d86013c04e80cf0a3d024614a8332809f007435e80130dea013c0258001012209842c7843f1fae07f489d820281230074027809b00d1013e00e889902fe097c79d8949003500760d1801c805f27c441a401d802602cc04e8077009607ac0bf851f009e1e1c04a801b06f6467438c9031066e04bc347811303ee0244287816309e200741cc834b1dea00ba059c0b306a5013e0098091034602740598077009e409c3c340b38a4a0d641ab8aa680c342140308c650302486c28d406180c20274288406180420414289801b0282020426180b300c20bfa059c09d26ae0004787816c814702a40c740978f524272044c22d0452176c34c84570746076c1df839d0e4a15bc1d486a30ac901c615982e8808f02442a78014802f13147ff80170ab603040974015802a021c04887290eae0d9416b801526ca1b642f2873b010212cc35386b1063a011c188830f0212042c09180f5011201c439b80dd0e11022635886830eae0c7416b8705018a23cc791407184da073c3ab873b01021ac418e86a70bca08ec13387ef00e2492c88d89a9073e21440d581ef195a49745f686650875) (ReplayFast.packedGroup 6 0x3b406080bd01ca406c3cd87a5002206840674007800e02fc0828148802b04bc00380bf017a030400b80150de2007608280ce802f1a2407682d308661a3c08282f5019e1ef410d8f54802b03b434482d30a42467c3cd80591a75001e07686b3017a1a2416980c10a4213443778435233e197c8f0880d0f361eb43f58abb0ade0054072868f002e001c69d4017800203b43598467017a0b4c0a4803f01c205cc62981df0195005680d81490023018c232400d817a033c06081490681001e18c90168003000400384bb00c1001e008800d000e000400a80550a3e041481881670236052400b833105d5005e008800d21c20002008c03f001a001c040814900b500360008055010e00040088fff002e006a003c00100aa003419a836d002a4d94010806109e6147c210801d004a0b54867800710de21b443587db0fca3ed475b931b00360c6401486750f2e1f2c1f8841b062202ec04f80670f721e3404980708053000400a936500c2147c00d833106320034012802109e60db400e90cf10d63adc98d886d1f6a21bc3f2800705aa108402a910304ea1d6c1f8841b205e02ec04f83a907621d7c3e9807101a24402012c01d002a4d94006836d000201543c9869b158a21b47da801b0632205c88186c6803b000400a936500c2147c210802109e600341b6833500aa18142748079219e21bc43687fb1f6a31742b786e706320cc40448275139a0b5c881400d803a000402a800d00c2146428f84f3002a1bdc3478f5b206a03bc1f18299020602242ad81f9019a408c867886d0036016c7da831901660cdc2a5889b2205007603a8000802304140084015801a004603080f90a3100360438000800f1ab4003400580c6050a000c00d00221814000803f000a265c00e801516ba00849b2805f0102099c2798b470d5e02347e7870f07e245fc43784790fca187c20d8b15013e02448a44015803a0014008800d06da0054435898b00a10076008800d0002001400e802506da00c400a886b10b64cec44880d8804b00fc014933b04ce014c3028067004a21bc436925d1f6a2aac07483731ce900a601f88591d320092002c08100090096607931d09e613fc0108af8800b0044002801d00020034012886b10b64b24062801d001a00440008005004a21ac42d92c910da3ed443787fb0d4200fc30285e3066e0dcc014856f0aea11e401a802d005e18b201ac9c9063a11944cf835f0a4900b600280290af20044000803f003a0034012886b10b64b24437833706e61f6c30284bf04922aac34c89970f0e4d942208aa500c2116c1cf8700805300342f18011003a0004002802510de1fec01f886b10b64b2443687d7066e0dcc01a88710ed21a8413686050dd618a49c98c0325b21b3401688d51392234c06384f307aa1d148f2823f009a1d4c75f8113028a06440b0807f075e02a4609840f1d390096350803f03a64c74984836d09e613fc0108b40800b0074000803f00221814006802509d2020400292c910b23a646078b00804b000401f8011001a27f41b6801510d6262c11c401d84ee0032000c00d04ee0044302800d0bc600ec1ba801d002a0a8c000886f004a1fec31684211e1e00f40298997084601a40148020807b0204006801100760dd400a886b10b64b2430285e3003a0a8c43787fb0c5a0004012802f884600ba01dc011001a011c00a886b10b64b2401e800d029e00ec0408268807700340a7835500a600ec0ab404780c6429201ec05d020a265c4de808101a500ee0088605001a053c274803106aa00ec04089b28077014c51b401d85be007402e813e806b18141a2858321c500b687181350935007609f800d00220dd400a886b10b64b2400e886d0fae3ed4082827501ae02044cb82a70d420dd4449888f139e0dc42328e75063a16040858bc2803b00441ba801510d63adc4378f130c0a003408c802d003a05ec01a8105132e286201ac11b13fa372443f8822803b0174029801c805b09d402e80530b9a2c0200ec011001a178c0ab92ff168e1abc15c4015802211fc86781d309e613fc0108b848023020400685e301d6004401f801500360c6401680b5024a007485d86a7013a099c03985790d9e2144425925d10b606da016c011007e00342428180803b181c05b4011803a00b407d8011009100b6016803500ba027401280f500020b7a016c035020a009402e8063001a03ac016817100b500b6000800d0bc6182401d8219054a3aec1ac8139049e19c46e3886110be389c01681ad1e261fec3eb86c525a20c14316403b84ea025419e82d3063a1a9c03b813310c2217c3fd8fb50fae11944cf93931e36149c0e885810156013201ac0b9003b003407585e3066a054c0b6803b006a03d40e6801d018900d619a816d001a178c97f835522ba262c08e885f109642ec01a403b811e055a00ec67f0bc6182497f821f003a03cc010936509e602dc03080a70136106c39a88331fb215bc01d401d829601ea00ac17701f500360068015007e011a00ac00d01c2182400e805d00290076006801d017e03840608185007a01260258024807b179c00680cf01ba032200ec00d01c218240828014801b007400685ff06da012415e803d10de1f943c580b1083501460298156809313cc27f80210ef500f601e826d0476007400685ff06da20544078605057a21bc43587e50ff6))) (q (q (ReplayFast.packedGroup 5 0x13c3c8400785b200160008007000a09040008007000a05ac0e281d702d200340088ec101b603042f980cb0a4603b4300812d01c205d4064821903aa3c941f883b118661d0a008c0010361001600980cb01ca00440028105017e000401f80e100c6005c00680c101da17cc1f98019001e02f2002c001019e001406d80e501da028403280be802700040048189000d00160008011002e03b407286a7001a030400385f3002600540708005003a032c29181d50c1e00642e080bd0e7a003c13e80cf05ae1eb42ac90a719090076000808a8033148c30780450f5a170200ac0010012039400380150312032a00ac00101da1a9c003811f002a15bc0b24015800e1a6400b8015046608bc2598182802f003406082190436038401f80ce802b0004009800d018217cc2918011001203b4064860d253a3a743df88190aa63fcc0e780e104ca010401f8361019e45e464280bd028a12f2009c3f101910046378801d026d00360008007023e0034008869900124ac4105829b04c602640e08019096e060a008c001000e004409381550479004606d800704ce001c008800103c5004600080cb01c2183c07681d5000e085c05e82d30d66003408f813101ca0174341831d019e050c004817d21424544378821f04c60a6c0ff85770f561e9c91381ab03820064789879d0872048413e90df05e50036000800701da17642e985db0456089c116822901c2050c00680bd0d32004401c801301960904072812909560b8c2b7802704b2039a009c001000e089c04540118002089c003808b000203b411380e10196001c2e9822b001a02f434c80cf0286176c2ec81b101ca1a0c18e84ab008a15bc3d382591d6e004c41180ff0065003610b80078002001c00681c315050036000800d0236038a006c001000e0a0402e4007825e00340728681000e0304000800901da0394353838b001e0e1c18c825d019e0d8428f80f11d92128c2b781450da640cc642400d80aa001e00380db001a004418c8de4802300340978011000203b405e82d3018215bc09d89d30196052401f806321520382008c00d000e3f5c06d400d800e036c07680bd05a605e409780c10bda1484072831d0d4e00340a4803f00c6038410c8011039e0c3c3d580c922da041405f4011800202f407680e5063a00340a4803f01c20b4c0318f7f0196049c35380c1215615bc55d8fd110a23e5a006c00101da039435380bd063a1a2416980c10bda1484098812b2036204c4e987a10f3615bc2bf85730f0a1e9476980cb033e073c189830f00c60014067800d04da1bc410d8a2b01be1d2412991d9033a0abc1c8807d0db5001e0978007002a) (ReplayFast.packedGroup 4 0x15412580f10a3e021414d80070be60fb42b7838706c20ca434e8005025a0934006852100264d9443b90810c22041c220871708c621bc1cf8fd1264a0042009c0010012002c02a800f07160974078851f07da0ca4096824d0496021414d8ec901aa020c4678d090bc2120a005c0150006004c01f800a802b000414040138006004c00287bb002a10843c980190d361aac05d40198002000c3dd80150f261084009800504e2055c35080ba802b0024000800301e215bc00287bb0c26004c376851f0a36128c1f684f309661a6c355801500360c64156814102ae010c34a8f570c96133a00ac003000217ac2e782810036051c73b401380060fc43c9400980020022001c0010026000c26282848007000400483870002004c00480f10006146400d810105ca39dc0cc900f002a37f407f904300dd00560b1911d05d9000e0008013001203c428980fd020206fc00d8017201e0ebc01b820d002a046c1e38003208a4824763801f0cce19e413d845a8007000400d8013001203c407e8101201e00dc103820d046a144c1728163029a054400140158002006c00480f101fa04048078037040e06fc020911d2436058a009c01300360054035813d201e005e000819500ba070c08d401580360854172833300270004156801a802304342ff400d800a)) (q (ReplayFast.packedGroup 3 0xc002800900462ae442b8a948013001c00180b70006001c00d80150012005c04e40098006001400380090a3213cc00a812501d6002c08b936501e613c438180b5007e42f407a400b800e000c002823b00121464092801b06320054075846700162e2c0798105016a05640b780968017001c0a4810501f10026000800700060014004801b002a03ac0159131098e12cc0788043022e108428985ef013a0084079843509ea2e2c2788e93049238ca003c00900020e2c12e80f10a3e0fb4194800f070e046c096824d0d3a3b24083852b1332008c684400580120004005800f027e0024000800b0716097428d84f3001e) (q (ReplayFast.packedGroup 1 0x24007800d000e002c0ab80230d261a8454b8031155200fc031805d147e006c4e78ea126be029c0578c06801f0fc4005400d8bde0012005c001000e) (ReplayFast.packedGroup 0 0x6c00180010511000e00280010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29823 : (runProg 6 (evenMask 217) (s29823,get4 s29823 0) p29823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h38 h64 h78 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29823 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z990 4),Z5114,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u38 Z1935 38),Z6033,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2806,(R (R (R Z7488 u64 64) u80 80) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z202 65),Z4127,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,Z5291,Z1158,Z1158⟩,⟨Z2215,(R Z6790 u80 80),Z2215,Z2215⟩,⟨(R u57 Z2948 57),(R (R (R Z7845 u64 64) u110 110) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4315 u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1337 u94 94),(R Z5428 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2418,(R Z7027 u110 110),Z2418,Z2418⟩,(R Z3182 u64 64)⟩,⟨⟨(R u15 Z718 15),Z4696,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1637 96),(R Z5723 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2683,(R Z7279 u110 110),Z2683,Z2683⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3792,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1039 53),Z5179,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2030,(R (R Z6292 u64 64) u128 128),Z2030,Z2030⟩,⟨(R u117 Z2847 117),(R (R Z7626 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4173,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1181,(R Z5325 u91 91),Z1181,Z1181⟩,⟨Z2241,Z6905,Z2241,Z2241⟩,(R u57 Z3000 57)⟩,⟨⟨Z546,(R Z4368 u91 91),Z546,Z546⟩,⟨Z1404,(R Z5485 u91 91),Z1404,Z1404⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7171 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z843 65),Z4720,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1736 u42 42),Z5794,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2713,(R (R Z7319 u64 64) u128 128),Z2713,Z2713⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1081,Z5202,Z1081,Z1081⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z6529 u64 64) u128 128),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2908,(R (R Z7731 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z347 4),Z4233,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1219 96),(R Z5371 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2278,(R Z6933 u80 80),Z2278,Z2278⟩,(R Z3050 u91 91)⟩,⟨⟨(R u68 Z592 68),Z4420,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1472,(R Z5534 u103 103),Z1472,Z1472⟩,⟨Z2601,(R Z7196 u80 80),Z2601,Z2601⟩,Z3351⟩,⟨⟨Z903,Z5070,Z903,Z903⟩,⟨(R Z1816 u103 103),Z5831,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2736 53),(R (R Z7419 u80 80) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3877,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1123 u94 94),Z5227,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 Z2186 106),(R (R Z6710 u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2930 121),Z7803,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4283,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),Z5407,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2321,(R Z6992 u94 94),Z2321,Z2321⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),Z4629,(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨Z1553,Z5565,Z1553,Z1553⟩,⟨Z2658,(R (R Z7253 u94 94) u110 110),Z2658,Z2658⟩,Z3424⟩,⟨⟨Z956,(R Z5093 u91 91),Z956,Z956⟩,⟨(R u68 Z1854 68),Z5868,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R Z5145 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u38 Z1945 38),(R (R Z6098 u64 64) u128 128),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u53 Z2810 53),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4132 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1164,Z5308,Z1164,Z1164⟩,⟨Z2222,(R (R Z6817 u64 64) u128 128),Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R (R Z7852 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z493,(R Z4340 u91 91),Z493,Z493⟩,⟨Z1343,(R (R Z5456 u91 91) u103 103),Z1343,Z1343⟩,⟨(R u112 Z2428 112),Z7034,(R u112 Z2428 112),(R u112 Z2428 112)⟩,(R (R (R Z3208 u94 94) u110 110) u128 128)⟩,⟨⟨(R u15 Z723 15),Z4704,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5731 u103 103),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2693,(R (R (R Z7289 u64 64) u110 110) u128 128),Z2693,Z2693⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3803,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),Z5185,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u38 Z2046 38),(R (R (R Z6347 u64 64) u80 80) u128 128),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2880 u64 64),(R Z7669 u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z304,Z4181,Z304,Z304⟩,⟨Z1198,Z5332,Z1198,Z1198⟩,⟨(R (R Z2264 u42 42) u48 48),Z6911,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z555 4),Z4400,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1431 96),(R Z5495 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7180,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3319⟩,⟨⟨Z859,Z4727,Z859,Z859⟩,⟨Z1765,Z5811,Z1765,Z1765⟩,⟨Z2717,(R Z7353 u94 94),Z2717,Z2717⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3858,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,Z5207,Z1090,Z1090⟩,⟨(R u121 Z2123 121),Z6577,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4245,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1224,Z5387,Z1224,Z1224⟩,⟨(R u106 Z2282 106),(R Z6940 u80 80),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3068⟩,⟨⟨(R u15 Z614 15),(R Z4533 u103 103),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1495 u94 94),(R Z5540 u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2610,(R Z7200 u80 80),Z2610,Z2610⟩,Z3357⟩,⟨⟨Z914,Z5074,Z914,Z914⟩,⟨(R u4 Z1825 4),Z5835,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),(R Z7425 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1127 u94 94),Z5232,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2191,Z6722,Z2191,Z2191⟩,⟨(R u121 Z2936 121),(R (R (R Z7814 u64 64) u110 110) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4293,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,Z5412,Z1300,Z1300⟩,⟨(R Z2344 u110 110),Z7003,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u15 Z706 15),Z4640,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u15 Z1567 15),Z5576,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2662,Z7259,Z2662,Z2662⟩,Z3465⟩,⟨⟨(R Z968 u91 91),(R Z5098 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1862 68),Z5872,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z7466 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),Z5162,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1984,(R Z6130 u94 94),Z1984,Z1984⟩,⟨(R u53 Z2820 53),(R (R Z7566 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4158,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1172,Z5312,Z1172,Z1172⟩,⟨Z2233,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2233,Z2233⟩,(R u121 Z2976 121)⟩,⟨⟨(R u15 Z506 15),(R Z4353 u91 91),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1364,(R (R Z5462 u91 91) u103 103),Z1364,Z1364⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R (R Z7081 u64 64) u80 80) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u15 Z730 15),Z4711,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u1 Z1668 1),(R Z5745 u103 103),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2699,(R Z7298 u80 80),Z2699,Z2699⟩,Z3543⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),Z5190,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z6398 u64 64) u128 128),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2892,(R (R Z7681 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4187,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1208 u32 32),Z5337,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z6916 u64 64) u128 128),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z563 4),Z4404,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1439 96),(R Z5499 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2576,Z7186,Z2576,Z2576⟩,Z3326⟩,⟨⟨Z885,Z4732,Z885,Z885⟩,⟨Z1782,Z5815,Z1782,Z1782⟩,⟨(R u53 Z2724 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3862,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1099,(R Z5214 u91 91),Z1099,Z1099⟩,⟨(R u106 Z2164 106),(R (R Z6649 u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2919 57),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4256 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1235,Z5393,Z1235,Z1235⟩,⟨Z2295,(R (R (R Z6945 u64 64) u80 80) u128 128),Z2295,Z2295⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z633 78),(R Z4543 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1499,Z5555,Z1499,Z1499⟩,⟨Z2634,Z7215,Z2634,Z2634⟩,Z3382⟩,⟨⟨Z922,Z5082,Z922,Z922⟩,⟨(R u4 Z1833 4),Z5857,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3885,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1135,(R Z5264 u103 103),Z1135,Z1135⟩,⟨Z2197,Z6755,Z2197,Z2197⟩,⟨(R u121 Z2940 121),(R (R Z7826 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4302,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1311,Z5416,Z1311,Z1311⟩,⟨(R u38 Z2356 38),Z7009,(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z710 15),Z4674,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1571,Z5581,Z1571,Z1571⟩,⟨Z2667,(R (R Z7264 u64 64) u128 128),Z2667,Z2667⟩,Z3471⟩,⟨⟨(R u4 Z976 4),(R Z5104 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 (R u38 Z1874 38) 53),Z5974,(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u53 Z2762 53),(R (R Z7475 u80 80) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3786,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),Z5169,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2000,(R Z6218 u110 110),Z2000,Z2000⟩,⟨(R u117 Z2834 117),Z7599,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4167,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1177,(R Z5321 u91 91),Z1177,Z1177⟩,⟨Z2237,(R (R (R Z6880 u64 64) u110 110) u128 128),Z2237,Z2237⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R Z541 u79 79),(R Z4360 u91 91),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1394,(R Z5479 u91 91),Z1394,Z1394⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R (R Z7136 u64 64) u94 94) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,Z3256⟩,⟨⟨(R u1 Z814 1),Z4715,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5750 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2705,(R (R Z7303 u80 80) u110 110),Z2705,Z2705⟩,Z3550⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨Z1070,Z5194,Z1070,Z1070⟩,⟨(R u57 Z2099 57),(R (R Z6448 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2901,(R (R (R Z7696 u64 64) u94 94) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z340 4),(R Z4212 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1215,(R Z5365 u103 103),Z1215,Z1215⟩,⟨(R u112 Z2273 112),Z6925,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z580 68),Z4415,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1455,(R Z5505 u91 91),Z1455,Z1455⟩,⟨Z2597,(R (R Z7192 u80 80) u94 94),Z2597,Z2597⟩,Z3335⟩,⟨⟨Z895,(R Z5062 u103 103),Z895,Z895⟩,⟨Z1805,Z5826,Z1805,Z1805⟩,⟨(R u53 Z2729 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3873,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1108,(R Z5220 u91 91),Z1108,Z1108⟩,⟨(R u106 Z2182 106),(R Z6690 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2926 57),(R (R Z7786 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4271 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z5403,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2316,Z6964,Z2316,Z2316⟩,Z3086⟩,⟨⟨(R Z651 u79 79),Z4601,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1518,Z5561,Z1518,Z1518⟩,⟨Z2646,(R Z7234 u110 110),Z2646,Z2646⟩,Z3415⟩,⟨⟨Z940,Z5086,Z940,Z940⟩,⟨(R u4 Z1838 4),Z5863,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),(R Z7455 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3671⟩⟩,⟨⟨⟨Z175,Z3942,Z175,Z175⟩,⟨Z1153,Z5283,Z1153,Z1153⟩,⟨Z2209,(R (R Z6778 u64 64) u128 128),Z2209,Z2209⟩,⟨(R u121 Z2944 121),Z7835,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4307,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1328,(R Z5423 u91 91),Z1328,Z1328⟩,⟨(R u15 Z2414 15),Z7019,(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z714 15),Z4684,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1583 96),Z5585,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2677,(R Z7274 u110 110),Z2677,Z2677⟩,Z3491⟩,⟨⟨(R u4 Z984 4),Z5110,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),Z6002,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2783 117),(R (R Z7484 u80 80) u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z999 68),(R Z5139 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u38 Z1937 38),Z6054,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u53 Z2807 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4128,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,Z5301,Z1160,Z1160⟩,⟨Z2216,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2216,Z2216⟩,⟨(R u57 Z2950 57),(R (R Z7847 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4316 u91 91),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1338,(R Z5429 u91 91),Z1338,Z1338⟩,⟨(R u15 Z2419 15),(R (R Z7030 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3183⟩,⟨⟨(R u15 Z719 15),Z4697,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5728 u103 103),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2684,(R (R Z7282 u64 64) u128 128),Z2684,Z2684⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1041 53),Z5180,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u38 Z2033 38),(R Z6301 u80 80),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2857 u103 103),(R (R Z7631 u64 64) u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u15 Z290 15),Z4175,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1182,(R Z5326 u91 91),Z1182,Z1182⟩,⟨Z2242,Z6908,Z2242,Z2242⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z548 4),(R Z4380 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1415 u32 32),(R Z5486 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7172 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z845 65),Z4721,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1746 106),Z5795,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2714,(R (R Z7331 u64 64) u128 128),Z2714,Z2714⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1084,Z5204,Z1084,Z1084⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6532 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2909 u128 128),(R (R Z7732 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4236,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1221,(R Z5372 u103 103),Z1221,Z1221⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6934 u80 80),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3052⟩,⟨⟨(R Z595 u80 80),(R Z4520 u103 103),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1473,(R Z5537 u103 103),Z1473,Z1473⟩,⟨Z2602,(R Z7197 u80 80),Z2602,Z2602⟩,Z3352⟩,⟨⟨Z908,Z5071,Z908,Z908⟩,⟨(R Z1817 u103 103),Z5832,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2737 117),(R Z7421 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3878,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1124 u94 94),Z5229,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6714,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2932 121),Z7806,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4284,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u91 91),Z5408,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2334,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2334,Z2334⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),Z4632,(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨Z1564,Z5573,Z1564,Z1564⟩,⟨Z2659,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2659,Z2659⟩,Z3425⟩,⟨⟨(R Z964 u91 91),(R Z5094 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1857 68),Z5869,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),(R Z7461 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),(R Z5146 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u38 Z1947 38),(R (R Z6100 u64 64) u128 128),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u53 Z2817 53),(R (R Z7551 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4136,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1165,Z5309,Z1165,Z1165⟩,⟨Z2224,Z6823,Z2224,Z2224⟩,(R u121 Z2973 121)⟩,⟨⟨(R u15 Z499 15),(R Z4348 u91 91),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1349,(R (R Z5458 u91 91) u103 103),Z1349,Z1349⟩,⟨(R u112 Z2430 112),(R (R Z7035 u64 64) u128 128),(R u112 Z2430 112),(R u112 Z2430 112)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R u15 Z725 15),Z4705,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z5741 u103 103),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2694,Z7290,Z2694,Z2694⟩,Z3539⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3805,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),Z5187,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2055 u48 48),(R (R (R Z6348 u64 64) u80 80) u128 128),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2881 u64 64),(R (R Z7672 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),Z4183,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1203 u32 32),Z5334,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6913 u110 110),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z557 4),Z4401,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1432 96),(R Z5496 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7181,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3321⟩,⟨⟨Z864,Z4728,Z864,Z864⟩,⟨Z1770,Z5812,Z1770,Z1770⟩,⟨Z2718,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2718,Z2718⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3859,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1093,(R Z5208 u91 91),Z1093,Z1093⟩,⟨(R u121 Z2125 121),(R (R Z6600 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4247,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1226 96),Z5388,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2284 106),(R (R Z6942 u80 80) u110 110),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3072⟩,⟨⟨(R u15 Z615 15),(R Z4536 u103 103),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1496 u94 94),(R Z5541 u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2611,(R (R (R Z7201 u64 64) u80 80) u128 128),Z2611,Z2611⟩,Z3373⟩,⟨⟨Z915,(R Z5077 u103 103),Z915,Z915⟩,⟨(R u4 Z1827 4),Z5836,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),(R Z7428 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1128 u94 94),Z5233,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2193,Z6728,Z2193,Z2193⟩,⟨(R u121 Z2937 121),(R (R Z7816 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4296,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,Z5413,Z1302,Z1302⟩,⟨(R Z2345 u110 110),(R Z7005 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z707 15),Z4644,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1568,Z5578,Z1568,Z1568⟩,⟨Z2663,Z7260,Z2663,Z2663⟩,Z3467⟩,⟨⟨(R Z969 u91 91),(R Z5099 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1863 68),Z5954,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R (R Z7470 u80 80) u110 110),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),Z5163,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1990,(R Z6173 u80 80),Z1990,Z1990⟩,⟨(R u53 Z2821 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z228,Z4159,Z228,Z228⟩,⟨Z1173,(R Z5313 u91 91),Z1173,Z1173⟩,⟨Z2234,(R (R Z6862 u64 64) u128 128),Z2234,Z2234⟩,(R u121 Z2977 121)⟩,⟨⟨(R u15 Z512 15),(R Z4354 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1365,(R Z5475 u91 91),Z1365,Z1365⟩,⟨(R u112 Z2485 112),(R (R Z7094 u64 64) u128 128),(R u112 Z2485 112),(R u112 Z2485 112)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u15 Z731 15),Z4712,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u1 Z1674 1),(R Z5747 u103 103),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2700,(R Z7299 u80 80),Z2700,Z2700⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3826,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),Z5191,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2083,Z6423,Z2083,Z2083⟩,⟨Z2895,(R Z7682 u110 110),Z2895,Z2895⟩⟩,⟨⟨Z334,Z4192,Z334,Z334⟩,⟨(R u96 Z1210 96),Z5338,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6917 u80 80),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z564 4),Z4408,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1444 u91 91),(R Z5501 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2581,(R (R Z7187 u64 64) u128 128),Z2581,Z2581⟩,Z3327⟩,⟨⟨Z887,Z5057,Z887,Z887⟩,⟨Z1788,Z5816,Z1788,Z1788⟩,⟨(R u53 Z2725 53),(R (R (R Z7394 u64 64) u110 110) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3864,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1101,(R Z5216 u91 91),Z1101,Z1101⟩,⟨(R u106 Z2176 106),(R (R Z6650 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2920 57),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4257,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),Z5394,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2300,Z6948,Z2300,Z2300⟩,Z3076⟩,⟨⟨(R u78 Z634 78),(R Z4544 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1505,Z5556,Z1505,Z1505⟩,⟨Z2635,Z7218,Z2635,Z2635⟩,Z3385⟩,⟨⟨Z924,Z5083,Z924,Z924⟩,⟨(R u4 Z1834 4),Z5858,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),(R (R Z7444 u80 80) u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3886,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1141,(R Z5265 u103 103),Z1141,Z1141⟩,⟨Z2198,(R Z6760 u110 110),Z2198,Z2198⟩,⟨(R u121 Z2941 121),(R (R (R Z7829 u64 64) u110 110) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4303,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1312,Z5417,Z1312,Z1312⟩,⟨Z2401,Z7013,Z2401,Z2401⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u15 Z711 15),Z4676,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1572 15),Z5582,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2668,Z7269,Z2668,Z2668⟩,Z3472⟩,⟨⟨(R u4 Z978 4),Z5106,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 (R u38 Z1879 38) 53),Z5978,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u53 (R u38 Z2763 38) 53),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),Z5170,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2001,(R (R Z6229 u64 64) u128 128),Z2001,Z2001⟩,⟨(R u117 Z2836 117),(R (R Z7604 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4168,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1178,(R Z5322 u91 91),Z1178,Z1178⟩,⟨Z2238,Z6884,Z2238,Z2238⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z543 u91 91),(R Z4361 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1397,(R Z5480 u91 91),Z1397,Z1397⟩,⟨(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R (R Z7144 u64 64) u128 128),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128)⟩,Z3257⟩,⟨⟨(R u1 Z823 1),Z4716,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R Z5752 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2706,(R Z7304 u80 80),Z2706,Z2706⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3830,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R Z5197 u103 103),Z1076,Z1076⟩,⟨(R u57 Z2100 57),(R (R Z6490 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2904,(R (R Z7717 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z341 4),Z4220,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1216 96),(R Z5367 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u112 Z2274 112),Z6926,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z581 68),Z4416,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,(R Z5506 u91 91),Z1469,Z1469⟩,⟨Z2598,(R Z7193 u80 80),Z2598,Z2598⟩,Z3337⟩,⟨⟨Z897,Z5064,Z897,Z897⟩,⟨(R Z1813 u103 103),Z5827,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2731 53),(R Z7400 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3874,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1114,(R Z5221 u91 91),Z1114,Z1114⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6694 u110 110),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2927 57),(R (R Z7790 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4272 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5404,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2318,(R (R Z6970 u64 64) u128 128),Z2318,Z2318⟩,Z3088⟩,⟨⟨(R u78 Z683 78),Z4604,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5562,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2648,(R (R Z7237 u64 64) u128 128),Z2648,Z2648⟩,Z3417⟩,⟨⟨Z941,Z5087,Z941,Z941⟩,⟨(R u68 Z1848 68),Z5864,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R Z7456 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3954,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1154,Z5288,Z1154,Z1154⟩,⟨Z2210,(R Z6781 u80 80),Z2210,Z2210⟩,⟨(R u121 Z2945 121),(R (R (R Z7839 u64 64) u110 110) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4309,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1329,(R Z5425 u91 91),Z1329,Z1329⟩,⟨Z2415,Z7020,Z2415,Z2415⟩,Z3158⟩,⟨⟨(R u15 Z715 15),Z4685,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 Z1588 96),Z5586,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2679,Z7275,Z2679,Z2679⟩,Z3493⟩,⟨⟨(R u4 Z986 4),Z5111,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),Z6006,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2784 117),(R (R (R (R Z7485 u64 64) u80 80) u110 110) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),(R Z5142 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u38 Z1939 38),Z6065,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u53 Z2808 53),Z7507,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4129 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,Z5305,Z1161,Z1161⟩,⟨Z2220,Z6798,Z2220,Z2220⟩,⟨(R u57 Z2951 57),(R (R Z7848 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4328 u91 91) u103 103),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1339 u94 94),(R Z5430 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u15 Z2420 15),(R Z7031 u110 110),(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u15 Z720 15),Z4700,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z5729 u103 103),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2689,(R (R Z7286 u64 64) u128 128),Z2689,Z2689⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3797,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),Z5181,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u38 Z2034 38),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2859,(R (R Z7632 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z296 15),Z4176,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1186,(R Z5329 u103 103),Z1186,Z1186⟩,⟨Z2250,Z6909,Z2250,Z2250⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z551 4),Z4388,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1419 u32 32),(R Z5487 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7173 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3263⟩,⟨⟨(R u65 Z849 65),Z4723,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1752 106),Z5805,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2715,(R (R Z7342 u64 64) u128 128),Z2715,Z2715⟩,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,Z5205,Z1087,Z1087⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2910 u128 128),(R (R (R Z7740 u64 64) u94 94) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4240,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1222 96),Z5384,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6937 u80 80),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3061⟩,⟨⟨Z599,(R Z4524 u103 103),Z599,Z599⟩,⟨Z1485,(R Z5538 u103 103),Z1485,Z1485⟩,⟨Z2607,(R (R Z7198 u80 80) u110 110),Z2607,Z2607⟩,Z3353⟩,⟨⟨Z911,Z5072,Z911,Z911⟩,⟨Z1818,Z5833,Z1818,Z1818⟩,⟨(R u117 Z2738 117),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3601⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3879,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,Z5230,Z1125,Z1125⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6716 u80 80),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2933 121),(R (R Z7807 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4289,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z5409,Z1288,Z1288⟩,⟨Z2336,Z7001,Z2336,Z2336⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4633,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u15 Z1565 15),Z5574,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2660,Z7257,Z2660,Z2660⟩,Z3427⟩,⟨⟨Z966,(R Z5096 u91 91),Z966,Z966⟩,⟨(R u68 Z1859 68),Z5870,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R (R Z7464 u80 80) u110 110),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z5159,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u38 Z1948 38),Z6114,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u53 Z2818 53),(R (R Z7560 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4148 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1166,Z5310,Z1166,Z1166⟩,⟨Z2228,(R (R Z6828 u64 64) u128 128),Z2228,Z2228⟩,(R u121 Z2974 121)⟩,⟨⟨(R u15 Z500 15),(R Z4349 u91 91),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1358,(R (R Z5460 u91 91) u103 103),Z1358,Z1358⟩,⟨(R u112 Z2433 112),(R (R Z7036 u64 64) u128 128),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3211⟩,⟨⟨(R u15 Z728 15),Z4709,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1659,(R Z5743 u103 103),Z1659,Z1659⟩,⟨Z2697,(R (R Z7291 u64 64) u128 128),Z2697,Z2697⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),Z5188,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u112 Z2073 112),Z6358,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2883 u64 64),(R (R Z7677 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4184,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1206 u32 32),Z5335,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2266 u42 42),Z6914,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z560 4),Z4402,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1433 96),(R Z5497 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7182,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3323⟩,⟨⟨Z875,Z4729,Z875,Z875⟩,⟨Z1771,Z5813,Z1771,Z1771⟩,⟨(R u53 Z2721 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3860,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1094,(R (R Z5211 u91 91) u103 103),Z1094,Z1094⟩,⟨(R u121 Z2126 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4248,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1228 96),Z5389,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u112 Z2285 112),(R Z6943 u80 80),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z631 78),(R Z4538 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1497 u94 94),Z5551,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2613,Z7204,Z2613,Z2613⟩,Z3375⟩,⟨⟨Z916,Z5079,Z916,Z916⟩,⟨(R u4 Z1828 4),Z5837,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3883,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,Z5234,Z1129,Z1129⟩,⟨Z2194,(R (R Z6730 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u121 Z2938 121),(R (R Z7822 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4298,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,Z5414,Z1305,Z1305⟩,⟨(R Z2346 u110 110),Z7006,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z708 15),Z4648,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1569 15),Z5579,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2665,(R Z7261 u110 110),Z2665,Z2665⟩,Z3469⟩,⟨⟨Z970,(R Z5100 u91 91),Z970,Z970⟩,⟨(R u68 Z1864 68),Z5962,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),(R Z7472 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),Z5166,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1995,Z6197,Z1995,Z1995⟩,⟨(R u53 Z2822 53),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4160,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1174,(R (R Z5316 u91 91) u103 103),Z1174,Z1174⟩,⟨Z2235,(R (R Z6873 u64 64) u128 128),Z2235,Z2235⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z517,(R Z4355 u91 91),Z517,Z517⟩,⟨Z1366,(R Z5477 u91 91),Z1366,Z1366⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R Z7117 u64 64) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4713,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1680,(R Z5748 u103 103),Z1680,Z1680⟩,⟨Z2703,(R Z7300 u80 80),Z2703,Z2703⟩,Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3827,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),Z5192,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2095 57),(R Z6434 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2897,(R (R (R Z7684 u64 64) u110 110) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z335 4),(R Z4196 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1212,Z5339,Z1212,Z1212⟩,⟨(R u106 Z2271 106),Z6923,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z566 4),Z4412,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,(R Z5503 u91 91),Z1447,Z1447⟩,⟨Z2582,(R Z7188 u80 80),Z2582,Z2582⟩,Z3331⟩,⟨⟨Z888,(R Z5058 u91 91),Z888,Z888⟩,⟨Z1789,Z5824,Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z7395,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3866,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R Z5218 u91 91),Z1103,Z1103⟩,⟨(R u106 Z2177 106),(R (R Z6670 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2921 57),(R (R Z7775 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z384 u80 80),Z4259,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u57 Z1242 57),Z5395,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2302,(R (R Z6958 u64 64) u128 128),Z2302,Z2302⟩,(R Z3077 u64 64)⟩,⟨⟨(R u78 Z635 78),(R Z4548 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1507,Z5557,Z1507,Z1507⟩,⟨Z2639,(R Z7223 u110 110),Z2639,Z2639⟩,Z3412⟩,⟨⟨Z935,Z5084,Z935,Z935⟩,⟨(R u4 Z1836 4),Z5860,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3906,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1150,(R Z5266 u103 103),Z1150,Z1150⟩,⟨Z2204,Z6761,Z2204,Z2204⟩,⟨(R u121 Z2942 121),(R (R Z7831 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,Z4304,Z440,Z440⟩,⟨Z1313,(R (R Z5420 u91 91) u103 103),Z1313,Z1313⟩,⟨Z2412,Z7014,Z2412,Z2412⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z712 15),Z4680,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u15 Z1573 15),Z5583,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2671,Z7270,Z2671,Z2671⟩,Z3483⟩,⟨⟨(R u4 Z980 4),Z5107,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z5982,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2780 117),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3789,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1036 53),Z5171,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2002,(R (R Z6230 u64 64) u128 128),Z2002,Z2002⟩,⟨(R u117 Z2843 117),(R (R Z7617 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z277 u102 102),Z4169,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1179,(R Z5323 u91 91),Z1179,Z1179⟩,⟨Z2239,(R (R Z6900 u64 64) u128 128),Z2239,Z2239⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4363 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1398,(R Z5482 u91 91),Z1398,Z1398⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R Z7157 u64 64) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,(R Z3258 u128 128)⟩,⟨⟨Z833,Z4717,Z833,Z833⟩,⟨Z1706,Z5792,Z1706,Z1706⟩,⟨Z2709,(R Z7305 u80 80),Z2709,Z2709⟩,Z3564⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3832,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1077,Z5199,Z1077,Z1077⟩,⟨(R u57 Z2102 57),(R Z6494 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2906 u128 128),(R (R Z7722 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z4224,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1217 96),(R Z5369 u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u112 Z2275 112),(R Z6928 u110 110),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z586 68),Z4417,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1470,(R Z5507 u91 91),Z1470,Z1470⟩,⟨Z2599,(R Z7194 u80 80),Z2599,Z2599⟩,Z3339⟩,⟨⟨Z899,Z5065,Z899,Z899⟩,⟨(R Z1814 u103 103),Z5828,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2732 53),(R (R Z7407 u80 80) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3875,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1115,(R Z5224 u103 103),Z1115,Z1115⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R (R Z6698 u64 64) u110 110) u128 128),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2928 57),(R (R (R Z7793 u64 64) u110 110) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4280,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),Z5405,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2319,(R (R Z6981 u64 64) u128 128),Z2319,Z2319⟩,Z3094⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z4616,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R (R Z1523 u14 14) u32 32),Z5563,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2649,(R (R Z7247 u64 64) u128 128),Z2649,Z2649⟩,Z3418⟩,⟨⟨Z942,(R Z5088 u91 91),Z942,Z942⟩,⟨(R u68 Z1851 68),Z5865,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),(R (R Z7457 u80 80) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4124,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1155,Z5289,Z1155,Z1155⟩,⟨Z2212,(R Z6784 u80 80),Z2212,Z2212⟩,⟨Z2946,(R (R Z7841 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z472 78),Z4312,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1335 u94 94),(R Z5426 u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u15 Z2416 15),(R (R Z7021 u64 64) u128 128),(R u15 Z2416 15),(R u15 Z2416 15)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u15 Z716 15),Z4688,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1594,(R Z5721 u103 103),Z1594,Z1594⟩,⟨Z2680,Z7276,Z2680,Z2680⟩,Z3495⟩,⟨⟨(R u4 Z987 4),Z5112,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6022,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 Z2786 117),(R Z7486 u80 80),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),(R Z5144 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u38 Z1942 38),(R (R Z6097 u64 64) u128 128),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u53 Z2809 53),(R (R Z7521 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4131 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1163,Z5307,Z1163,Z1163⟩,⟨Z2221,(R (R Z6805 u64 64) u128 128),Z2221,Z2221⟩,⟨(R u57 Z2953 57),(R (R (R Z7850 u64 64) u110 110) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4336 u91 91),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R Z1340 u94 94),(R (R Z5455 u91 91) u103 103),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u15 Z2421 15),(R (R (R Z7033 u64 64) u110 110) u128 128),(R u15 Z2421 15),(R u15 Z2421 15)⟩,(R (R (R Z3207 u94 94) u110 110) u128 128)⟩,⟨⟨(R u15 Z722 15),Z4701,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z5730 u103 103),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2690,(R Z7287 u110 110),Z2690,Z2690⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),Z5182,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u38 Z2042 38),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2878,(R Z7633 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z301 15),Z4180,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1192,Z5331,Z1192,Z1192⟩,⟨Z2252,Z6910,Z2252,Z2252⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z554 4),Z4392,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1420 u32 32),(R Z5494 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7179,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3317⟩,⟨⟨(R u65 Z851 65),Z4724,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u102 102),Z5806,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2716,(R (R Z7352 u64 64) u128 128),Z2716,Z2716⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,Z5206,Z1088,Z1088⟩,⟨(R u121 Z2121 121),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2911 u128 128),(R (R (R Z7747 u64 64) u94 94) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z4244,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1223 96),Z5386,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6938 u80 80),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,Z3066⟩,⟨⟨(R u15 Z612 15),(R Z4532 u103 103),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1487,(R Z5539 u103 103),Z1487,Z1487⟩,⟨Z2608,(R Z7199 u80 80),Z2608,Z2608⟩,Z3355⟩,⟨⟨Z913,(R Z5073 u91 91),Z913,Z913⟩,⟨(R u4 Z1822 4),Z5834,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),(R (R Z7424 u80 80) u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3602⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3880,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1126 u94 94),Z5231,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,Z6719,Z2189,Z2189⟩,⟨(R u121 Z2934 121),Z7810,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4291,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,Z5411,Z1299,Z1299⟩,⟨(R Z2342 u110 110),Z7002,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),Z4635,(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨Z1566,Z5575,Z1566,Z1566⟩,⟨Z2661,Z7258,Z2661,Z2661⟩,Z3462⟩,⟨⟨(R Z967 u91 91),(R Z5097 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),Z5871,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),(R Z7465 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),Z5161,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1981,Z6126,Z1981,Z1981⟩,⟨(R u53 Z2819 53),(R (R Z7565 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4157,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1169,Z5311,Z1169,Z1169⟩,⟨Z2230,(R (R Z6838 u64 64) u128 128),Z2230,Z2230⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u15 Z505 15),(R Z4352 u91 91),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1363,(R (R Z5461 u91 91) u103 103),Z1363,Z1363⟩,⟨Z2439,(R (R Z7052 u64 64) u128 128),Z2439,Z2439⟩,(R Z3232 u64 64)⟩,⟨⟨(R u15 Z729 15),Z4710,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u1 Z1663 1),(R Z5744 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2698,(R (R Z7292 u64 64) u128 128),Z2698,Z2698⟩,Z3542⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3809,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),Z5189,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u112 Z2076 112),(R Z6362 u94 94),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2891,(R Z7678 u110 110),Z2891,Z2891⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4185,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1207 u32 32),Z5336,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2267 u48 48),Z6915,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z561 4),Z4403,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1438 96),(R Z5498 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2560,(R Z7184 u110 110),Z2560,Z2560⟩,Z3325⟩,⟨⟨Z882,Z4731,Z882,Z882⟩,⟨Z1776,Z5814,Z1776,Z1776⟩,⟨(R u53 Z2722 53),(R (R Z7382 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3861,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1098,(R Z5213 u91 91),Z1098,Z1098⟩,⟨(R u121 Z2128 121),(R Z6638 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),(R (R (R (R Z7765 u64 64) u94 94) u110 110) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4252,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1231,Z5391,Z1231,Z1231⟩,⟨(R u112 Z2287 112),(R Z6944 u80 80),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z632 78),(R Z4540 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1498 u94 94),Z5554,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2623,(R (R Z7214 u64 64) u128 128),Z2623,Z2623⟩,Z3376⟩,⟨⟨Z917,Z5080,Z917,Z917⟩,⟨(R u4 Z1831 4),Z5855,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2743 117),(R (R Z7440 u80 80) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3629⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3884,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1132,(R Z5260 u103 103),Z1132,Z1132⟩,⟨Z2196,(R Z6749 u80 80),Z2196,Z2196⟩,⟨(R u121 Z2939 121),Z7825,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4300,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,Z5415,Z1310,Z1310⟩,⟨Z2347,(R (R Z7008 u64 64) u128 128),Z2347,Z2347⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z709 15),Z4673,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u15 Z1570 15),Z5580,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2666,Z7262,Z2666,Z2666⟩,Z3470⟩,⟨⟨(R u4 Z973 4),(R Z5101 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z5966,Z1871,Z1871⟩,⟨(R u53 (R u38 Z2761 38) 53),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3784,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z5168,Z1023,Z1023⟩,⟨Z1998,Z6209,Z1998,Z1998⟩,⟨(R u117 Z2833 117),Z7598,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z256 78),Z4165,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1176,(R Z5319 u91 91),Z1176,Z1176⟩,⟨Z2236,(R (R Z6877 u64 64) u128 128),Z2236,Z2236⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4356 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1367,(R Z5478 u91 91),Z1367,Z1367⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),(R (R Z7127 u64 64) u128 128),(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,Z3237⟩,⟨⟨Z811,Z4714,Z811,Z811⟩,⟨(R u65 Z1689 65),(R Z5749 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2704,(R Z7301 u80 80),Z2704,Z2704⟩,Z3548⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3828,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5193 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2097 57),(R (R Z6446 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2898,(R (R Z7686 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z339 4),Z4200,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1213 96),(R Z5364 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2272 106),Z6924,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z574 68),Z4413,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1452,(R Z5504 u91 91),Z1452,Z1452⟩,⟨Z2585,(R Z7190 u80 80),Z2585,Z2585⟩,Z3333⟩,⟨⟨Z890,Z5059,Z890,Z890⟩,⟨Z1799,Z5825,Z1799,Z1799⟩,⟨(R u53 Z2728 53),(R (R Z7396 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3868,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1105,(R Z5219 u91 91),Z1105,Z1105⟩,⟨(R u106 Z2178 106),(R (R Z6686 u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2922 57),(R (R Z7781 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z387,(R Z4269 u103 103),Z387,Z387⟩,⟨(R u57 Z1248 57),Z5396,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,Z6962,Z2308,Z2308⟩,(R Z3078 u64 64)⟩,⟨⟨Z644,(R Z4552 u103 103),Z644,Z644⟩,⟨Z1509,Z5558,Z1509,Z1509⟩,⟨Z2645,(R (R Z7226 u64 64) u128 128),Z2645,Z2645⟩,Z3413⟩,⟨⟨Z938,Z5085,Z938,Z938⟩,⟨(R u4 Z1837 4),Z5862,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R Z7453 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3914 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1151,Z5281,Z1151,Z1151⟩,⟨Z2207,(R (R Z6763 u64 64) u128 128),Z2207,Z2207⟩,⟨(R u121 Z2943 121),(R (R Z7832 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4305,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1316,(R Z5422 u91 91),Z1316,Z1316⟩,⟨Z2413,(R (R Z7015 u64 64) u128 128),Z2413,Z2413⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z713 15),Z4683,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1581 96),Z5584,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2674,(R (R Z7271 u64 64) u128 128),Z2674,Z2674⟩,Z3489⟩,⟨⟨(R u4 Z982 4),Z5109,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1888 53),Z5994,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2781 117),(R (R Z7483 u80 80) u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3791,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),Z5178,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2003,(R (R Z6232 u64 64) u128 128),Z2003,Z2003⟩,⟨(R u117 Z2845 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z281,Z4172,Z281,Z281⟩,⟨Z1180,(R Z5324 u91 91),Z1180,Z1180⟩,⟨Z2240,(R Z6902 u80 80),Z2240,Z2240⟩,Z2999⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4364 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1403,(R Z5484 u91 91),Z1403,Z1403⟩,⟨(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R Z7162 u64 64) u128 128),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z840 65),Z4718,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5793,Z1712,Z1712⟩,⟨Z2710,(R (R (R Z7306 u64 64) u80 80) u128 128),Z2710,Z2710⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1078,Z5200,Z1078,Z1078⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6497,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2907 u128 128),(R (R (R Z7729 u64 64) u110 110) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4232,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1218,(R Z5370 u103 103),Z1218,Z1218⟩,⟨Z2276,(R (R Z6931 u64 64) u128 128),Z2276,Z2276⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z587 68),Z4419,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1471,(R Z5508 u91 91),Z1471,Z1471⟩,⟨Z2600,(R Z7195 u80 80),Z2600,Z2600⟩,Z3341⟩,⟨⟨Z901,Z5067,Z901,Z901⟩,⟨Z1815,Z5830,Z1815,Z1815⟩,⟨(R u53 Z2735 53),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3876,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1118,Z5226,Z1118,Z1118⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z6705 u64 64) u128 128),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z2929 57),(R (R Z7795 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4281,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5406,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2320,(R (R Z6991 u64 64) u128 128),Z2320,Z2320⟩,Z3098⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4620,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5564,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2657,(R Z7248 u94 94),Z2657,Z2657⟩,Z3422⟩,⟨⟨Z944,(R (R Z5091 u91 91) u103 103),Z944,Z944⟩,⟨(R u68 Z1853 68),Z5866,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,(R Z7458 u80 80),Z2753,Z2753⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4125,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1156,Z5290,Z1156,Z1156⟩,⟨Z2214,(R Z6787 u80 80),Z2214,Z2214⟩,⟨(R u57 Z2947 57),(R (R Z7842 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4313 u91 91),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1336 u94 94),(R Z5427 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u15 Z2417 15),(R (R Z7026 u64 64) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u15 Z717 15),Z4693,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5722 u103 103),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2681,(R (R Z7277 u64 64) u128 128),Z2681,Z2681⟩,Z3498⟩,⟨⟨(R u4 Z989 4),Z5113,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u38 Z1926 38),(R (R Z6026 u64 64) u128 128),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u117 Z2788 117),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29823 ok29823)
