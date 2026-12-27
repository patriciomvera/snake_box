import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s25157 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3457359) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 819742000042917918) (lf 56628540203047) (lf 56628540203047)) (node (lf 9371806279240076607646) (lf 1022399588314824718) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 53332690051161) (lf 96767761432624) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 13624254603) (lf 963857190736281630) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 1026915280557473836) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564270277) (lf 1044959919126413348) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 891817186132803646) (lf 1941613) (lf 1941613))) (node (node (lf 10182836931263069331460) (lf 1144034161180262490) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33538930286629) (lf 981884780768084022) (lf 33538930286629) (lf 33538930286629)) (node (lf 1071971074416656526) (lf 972865489838211084) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 15571026104)) (node (node (lf 33537050976269) (lf 100062001020956) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 1135020364117311566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691792317210438467608) (lf 7674638249566820237332) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3195157))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 8043744273325080887326) (lf 7046766631) (lf 7046766631)) (node (lf 14161633475) (lf 124805308399638) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1044938478381236284) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136398098436) (lf 94566926385196) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91277957943850287122169870) (lf 8043708253324154880046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698504331) (lf 1044959919931719728) (lf 14698504331) (lf 14698504331)) (lf 7584211047)) (node (node (lf 118209782145171) (lf 125353251962980) (lf 118209782145171) (lf 118209782145171)) (node (lf 846777897163571348) (lf 8043744288718243676218) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14027440332) (lf 882782499087351820) (lf 14027440332) (lf 14027440332)) (lf 139105000063164)) (node (node (lf 52231030431767) (lf 1135019264605519900) (lf 52231030431767) (lf 52231030431767)) (node (lf 8389107741) (lf 1135024762163953750) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825607806998102042) (lf 87970997321750) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3522847))) (node (node (node (lf 319495) (lf 3457387) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 7527055302971760164908) (lf 15637881001) (lf 15637881001)) (node (lf 98530627489893313900199942) (lf 1022425977399590938) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071984270166999206) (lf 114359947477072) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 113811198828687) (lf 98964972896308) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 1135002771931398190) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301325) (lf 1022435875957178438) (lf 121510062301325) (lf 121510062301325)) (lf 62129722695761)) (node (node (lf 12416393367) (lf 1026907583170199580) (lf 12416393367) (lf 12416393367)) (node (lf 105015642841239) (lf 8043708269816829296716) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564352197) (lf 990879888481943566) (lf 14564352197) (lf 14564352197)) (lf 8389533793)) (node (node (lf 855771900802187414) (lf 119853210615836) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4228341791) (lf 126451354222688) (lf 4228341791) (lf 4228341791)) (node (lf 68725987057741) (lf 87971265757210) (lf 68725987057741) (lf 68725987057741)) (lf 3522861))) (node (node (node (lf 1384583) (lf 3408255) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 918828888426643500) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 124807858618438) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 8117414165925346115632) (lf 614443) (lf 614443))) (node (node (lf 10134659219) (lf 1135019265209892940) (lf 10134659219) (lf 10134659219)) (node (lf 11879678120) (lf 1135006070466150452) (lf 11879678120) (lf 11879678120)) (node (lf 52232238784527) (lf 1044959922884509788) (lf 52232238784527) (lf 52232238784527)) (lf 1859763)) (node (node (lf 102815008776331) (lf 963865983540641820) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638710399003) (lf 1135019264605814860) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232775720983) (lf 990869989656068110) (lf 52232775720983) (lf 52232775720983)) (lf 3227913)) (node (node (lf 55528894275619) (lf 139646433361948) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823216672799) (lf 1022401787203895308) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701911) (lf 990882088713158692) (lf 69825498701911) (lf 69825498701911)) (lf 3522875)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 837756398552432670) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4228325425) (lf 1022413881966198798) (lf 4228325425) (lf 4228325425)) (node (lf 6510338137) (lf 936849888300892216) (lf 6510338137) (lf 6510338137))) (node (node (lf 11476885643) (lf 86870344990750) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 6863008546213539004462) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638143177) (lf 1022431475763118118) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 990896377935134782) (lf 8389501029) (lf 8389501029))) (node (node (lf 1237015) (lf 126452897726560) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 1135007169977778230) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412365) (lf 738667311011233804) (lf 53331750412365) (lf 53331750412365)) (lf 1007675)) (node (node (lf 10478164998020038606868) (lf 1144014369366392860) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094124061) (lf 981902372954128470) (lf 4094124061) (lf 4094124061)) (node (lf 14564384969) (lf 846758100114833428) (lf 14564384969) (lf 14564384969)) (lf 3162391))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 981871586628550686) (lf 3825606697) (lf 3825606697)) (node (lf 55530505183301) (lf 1022431474689376278) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 972881983854805054) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 918828891447050372) (lf 837765197128482862) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155303) (lf 9298086850338686091310) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132727140365) (lf 1022424880169648188) (lf 51132727140365) (lf 51132727140365)) (lf 8523735143)) (node (node (lf 7896026202252887867526) (lf 126452897808486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 981886980865081402) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 6493920524759159963662) (lf 6107619411) (lf 6107619411)) (lf 8523604031)) (node (node (lf 88521357615255) (lf 113256140750876) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399665325) (lf 119854284406874) (lf 103916399665325) (lf 103916399665325)) (node (lf 1126020867820241098) (lf 8117423158830949711894) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3260709))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 3959808043) (lf 9297942734051098345516) (lf 3959808043) (lf 3959808043)) (node (lf 118211393167559) (lf 1022438072027676698) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908841) (lf 120957017243740) (lf 1908841) (lf 1908841))) (node (node (lf 927837191354310790) (lf 100064484393014) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 62125695688749) (lf 7600896326860307644468) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886822541) (lf 1022435876628267088) (lf 130305886822541) (lf 130305886822541)) (lf 62129454063665)) (node (node (lf 14563877013) (lf 810742494416699420) (lf 14563877013) (lf 14563877013)) (node (lf 828762948696850582) (lf 9298086866831360507980) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14161584277) (lf 7674584203072756809742) (lf 14161584277) (lf 14161584277)) (lf 1729451534465237088)) (node (node (lf 10805821592) (lf 1144034160575987740) (lf 10805821592) (lf 10805821592)) (node (lf 8523341879) (lf 139646433362016) (lf 8523341879) (lf 8523341879)) (node (lf 12839366271999406604316) (lf 7231916395095520575514) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3522863))) (node (node (node (lf 1646725) (lf 95666437472284) (lf 1646725) (lf 1646725)) (node (lf 103915728511147) (lf 927836087681400876) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436416069) (lf 124809335013468) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 8560172052492199690288) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 981897977524863054) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 7896044233139708969014) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644900102929465358) (lf 720657313635139596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389566517)) (node (node (lf 120409073868939) (lf 95665028186140) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178115550791936065562) (lf 8412679181188222074958) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103367511432038389123694614) (lf 738678309751390228) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195149)) (node (node (lf 88253503491431971867082756) (lf 6715389548831227346974) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911243935) (lf 792710506875322380) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825498701855) (lf 846768000148668454) (lf 69825498701855) (lf 69825498701855)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 9371783745845017919518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 499769) (lf 1022401787740766228) (lf 499769) (lf 499769)) (node (lf 6510321745) (lf 1044936279357980728) (lf 6510321745) (lf 6510321745))) (node (node (lf 42333143932939) (lf 783720902088310828) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707709976289488437388) (lf 9371765740242601426990) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893214411) (lf 846773493613166640) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 990899676470018116) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517438318590189256710) (lf 9060614240) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996995749) (lf 7600977394952135344186) (lf 103915996995749) (lf 103915996995749)) (node (lf 62127843434513) (lf 7674638245168773726220) (lf 62127843434513) (lf 62127843434513)) (lf 2056379)) (node (node (lf 17044242358287) (lf 102262098051100) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860085) (lf 9371927891819419615318) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777865) (lf 828750302433181718) (lf 1777865) (lf 1777865)) (lf 3293463))) (node (node (node (lf 303109) (lf 3408231) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 9371927861033094037534) (lf 11879653543) (lf 11879653543)) (node (lf 13758931139) (lf 124804636852246) (lf 13758931139) (lf 13758931139)) (node (lf 1062975421309026468) (lf 936856485370658884) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 43433863667727) (lf 1026916381478387758) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458762415) (lf 981880382721572910) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082885) (lf 124807186989116) (lf 114912724082885) (lf 114912724082885)) (lf 8523735087)) (node (node (lf 1677910037) (lf 138547525812336) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 102262098362426) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728707) (lf 720660612304289806) (lf 1728707) (lf 1728707)) (lf 17114808510)) (node (node (lf 105014166282391) (lf 1135020364117164060) (lf 105014166282391) (lf 105014166282391)) (node (lf 103916332548268) (lf 9298185953719744233562) (lf 103916332548268) (lf 103916332548268)) (node (lf 1126020317460381850) (lf 792721505682587674) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211559))) (node (node (node (lf 598021) (lf 3449251) (lf 598021) (lf 598021)) (node (lf 12550774955) (lf 819749696624312364) (lf 12550774955) (lf 12550774955)) (node (lf 127008023044291) (lf 124805711134758) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243881) (lf 8560081975002093977638) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5435957263) (lf 918836587491065914) (lf 5435957263) (lf 5435957263)) (node (lf 7583703085) (lf 7600977391653600460852) (lf 7583703085) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 138002668699728) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1007735)) (node (node (lf 1269787) (lf 963864884028997660) (lf 1269787) (lf 1269787)) (node (lf 101717107974313) (lf 981896876469731404) (lf 101717107974313) (lf 101717107974313)) (node (lf 14832672917) (lf 7674692289463813898254) (lf 14832672917) (lf 14832672917)) (lf 3326211)) (node (node (lf 1335331) (lf 138546787385372) (lf 1335331) (lf 1335331)) (node (lf 34638576148527) (lf 1144039658134306916) (lf 34638576148527) (lf 34638576148527)) (node (lf 139103053766861) (lf 7969840201240773361690) (lf 139103053766861) (lf 139103053766861)) (lf 3424567))) (node (node (node (lf 900812294652477572) (lf 113258757996572) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 103915460059277) (lf 9371909854331165917228) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047094345) (lf 127558583844968) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 990888681353740336) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 113258758275150) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 9371783759039157452854) (lf 12148170899) (lf 12148170899)) (node (lf 131405666967751) (lf 720660612170072076) (lf 131405666967751) (lf 131405666967751)) (lf 7986798679)) (node (node (lf 981886983952621706) (lf 1026919677798285340) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103916399648939) (lf 9371909873022863589454) (lf 103916399648939) (lf 103916399648939)) (node (lf 118761685926086) (lf 855771900063236116) (lf 118761685926086) (lf 118761685926086)) (lf 3326221)) (node (node (lf 99517413499043) (lf 774706003769131038) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551833775) (lf 1022420478901846028) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451407) (lf 91270203293734) (lf 69825364451407) (lf 69825364451407)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 8043708244528061857822) (lf 1384489) (lf 1384489)) (node (lf 4765294659) (lf 1022435872601735188) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 936852087324147772) (lf 1876195) (lf 1876195))) (node (node (lf 80999653353768227677749252) (lf 927836090298646572) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994319) (lf 9371783754641110941742) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893198019) (lf 1022435874480783408) (lf 13893198019) (lf 13893198019)) (node (lf 16980484301) (lf 972891875030270032) (lf 16980484301) (lf 16980484301))) (node (node (lf 100615985504407) (lf 139646433230855) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916265447573) (lf 927843784262795322) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901350691461164236816) (lf 7674692288364302270476) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8389369917)) (node (node (lf 52228882915343) (lf 981896874993221660) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094074909) (lf 1135024762163822678) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357961290) (lf 891800697216483350) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3490077))) (node (node (node (lf 1351813) (lf 3539303) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 1144001175227203614) (lf 12416524453) (lf 12416524453)) (node (lf 8412634141899923931268) (lf 1022407285701640218) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 990900780410830918) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81605370723245044590043142) (lf 1135002772535476270) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403384938639) (lf 1135002771931267118) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 1130524465500487742) (lf 121510062301381) (lf 121510062301381)) (lf 16040911023)) (node (node (lf 5972893717) (lf 1144052852877934716) (lf 5972893717) (lf 5972893717)) (node (lf 101717107957911) (lf 1035930176393625658) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134419) (lf 846764700405825550) (lf 14430134419) (lf 14430134419)) (lf 1040509)) (node (node (lf 105014032031887) (lf 1035945568885194780) (lf 105014032031887) (lf 105014032031887)) (node (lf 138551150149804) (lf 9372081016405773746266) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332555816989) (lf 882793498230161434) (lf 53332555816989) (lf 53332555816989)) (lf 3375405))) (node (node (node (lf 598041) (lf 3416479) (lf 598041) (lf 598041)) (node (lf 11745452171) (lf 837764096207568940) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 138001327063100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 7674674293757002055728) (lf 893003) (lf 893003))) (node (node (lf 1204243) (lf 1135009369605242938) (lf 1204243) (lf 1204243)) (node (lf 97318457409704) (lf 9298086853637220974644) (lf 97318457409704) (lf 97318457409704)) (node (lf 1695823) (lf 124809066037336) (lf 1695823) (lf 1695823)) (lf 2056419)) (node (node (lf 50031738740763) (lf 1135001672419213340) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622761) (lf 112157703012428) (lf 12416622761) (lf 12416622761)) (node (lf 120960373522580) (lf 882783598598979598) (lf 120960373522580) (lf 120960373522580)) (lf 3547567)) (node (node (lf 12013838499) (lf 1144039658134208540) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 1144052852273938544) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690034767) (lf 747687708834709540) (lf 53332690034767) (lf 53332690034767)) (lf 3391803))) (node (node (node (lf 1812062219) (lf 9060614172) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511117) (lf 1026915279752134700) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399367) (lf 1022424878559035428) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 7674737350748855124028) (lf 1859755) (lf 1859755))) (node (node (lf 29139004497941) (lf 1035945571099918422) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824099) (lf 9298086854736732602422) (lf 12550824099) (lf 12550824099)) (node (lf 131405532684431) (lf 846764700271607820) (lf 131405532684431) (lf 131405532684431)) (lf 1900760)) (node (node (lf 51129237069845) (lf 1144013269854748700) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150620029098) (lf 9371927887421373104206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 118211594469526) (lf 87970863104020) (lf 118211594469526) (lf 118211594469526)) (lf 3260687)) (node (node (lf 6641602578041397330052) (lf 783713204097630238) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1144019321196298414) (lf 1022435872064864268) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 52232641437727) (lf 855780696961564720) (lf 52232641437727) (lf 52232641437727)) (lf 3342663))))) (node (node (node (node (node (lf 155659) (lf 3178833) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 8412535039611866890270) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228358201) (lf 124805308334094) (lf 4228358201) (lf 4228358201)) (node (lf 53332690051153) (lf 1044931881311469616) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 10403045515) (lf 86867861291013) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 1135001672419770412) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012101) (lf 1022420480646676518) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 8117504245614475083838) (lf 8389533805) (lf 8389533805))) (node (node (lf 12147925139) (lf 125353251864672) (lf 12147925139) (lf 12147925139)) (node (lf 33538930286613) (lf 981884781841825846) (lf 33538930286613) (lf 33538930286613)) (node (lf 1071971074416623758) (lf 990879888347725836) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1024123)) (node (node (lf 51129237020685) (lf 1035927976698888220) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 1144027563506270286) (lf 1548349) (lf 1548349)) (node (lf 1549291054346977304) (lf 8117396136133673811988) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3227925))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 963857188119035934) (lf 3288670245) (lf 3288670245)) (node (lf 8338874188302428700867) (lf 1022408384944848918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 882809991307231294) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552835723) (lf 1135001673023848492) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943849737030778894) (lf 927837187193028654) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 1022424879901212728) (lf 1679437) (lf 1679437)) (lf 8523751535)) (node (node (lf 118209782210711) (lf 1135032459349426276) (lf 118209782210711) (lf 118209782210711)) (node (lf 828761849185206420) (lf 963872581281824826) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14027440328) (lf 936825694615896076) (lf 14027440328) (lf 14027440328)) (lf 139104999932092)) (node (node (lf 52231030431759) (lf 1144026463994478620) (lf 52231030431759) (lf 52231030431759)) (node (lf 33538661785629) (lf 1144031961552912470) (lf 33538661785629) (lf 33538661785629)) (node (lf 121510733439179) (lf 1044923084547358742) (lf 121510733439179) (lf 121510733439179)) (lf 3178789))) (node (node (node (lf 581639) (lf 3539307) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 8043564137036567134252) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 1022431474957811738) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 1044949473497514064) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 783713206178758790) (lf 1144013270325116980) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 1144009971320356910) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 1022438074980466758) (lf 130306155323533) (lf 130306155323533)) (lf 7584194641)) (node (node (lf 14563877015) (lf 86868935032860) (lf 14563877015) (lf 14563877015)) (node (lf 105015642742935) (lf 927853679867445324) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564352149) (lf 87970460450830) (lf 14564352149) (lf 14564352149)) (lf 1024113)) (node (node (lf 855771900802187406) (lf 1026940568519524380) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8523341883) (lf 1135033558256894048) (lf 8523341883) (lf 8523341883)) (node (lf 53332555702301) (lf 1044923084815794202) (lf 53332555702301) (lf 53332555702301)) (lf 3408175))) (node (node (node (lf 1646727) (lf 3506559) (lf 1646727) (lf 1646727)) (node (lf 33538124849165) (lf 8486421102795223040044) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416071) (lf 124808529707088) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 846773493277622320) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403094675) (lf 1144026464464650316) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 1144013269855109172) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 720654015100207116) (lf 43435743043599) (lf 43435743043599)) (lf 1728691)) (node (node (lf 120407194820747) (lf 981880382318559260) (lf 120407194820747) (lf 120407194820747)) (node (lf 94905178124558541550665770) (lf 1144026463994773580) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 48934106488855) (lf 720658413683654676) (lf 48934106488855) (lf 48934106488855)) (lf 3260681)) (node (node (lf 55528357437477) (lf 1144052852273938460) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911309487) (lf 124805308317708) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690001951) (lf 90170691665956) (lf 53332690001951) (lf 53332690001951)) (lf 3350935)))) (node (node (node (node (lf 548899) (lf 3424599) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 8412553054010376405022) (lf 100617059360931) (lf 100617059360931)) (node (lf 516153) (lf 1022431474152505358) (lf 516153) (lf 516153)) (node (lf 6510338129) (lf 972878685319921720) (lf 6510338129) (lf 6510338129))) (node (node (lf 13624369291) (lf 86870479208478) (lf 13624369291) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 8043600166933097791534) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302231115) (lf 1130517866820010022) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 7674737355146901635140) (lf 7315693645) (lf 7315693645))) (node (node (lf 47832447000599) (lf 7516979205) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447603) (lf 1144014369366736950) (lf 103916265447603) (lf 103916265447603)) (node (lf 62127843434573) (lf 6789194529629104635916) (lf 62127843434573) (lf 62127843434573)) (lf 2072827)) (node (node (lf 10478164998020038606860) (lf 981886979388424220) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107771) (lf 8412697199984778100822) (lf 8389107771) (lf 8389107771)) (node (lf 1777879) (lf 8117423157731438084116) (lf 1777879) (lf 1777879)) (lf 3211543))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 8412697169198452523038) (lf 7046832169) (lf 7046832169)) (node (lf 11953832472922519257092) (lf 1130517865746268182) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1062977070778040516) (lf 990896382364319806) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 112161729912964) (lf 927837189810274350) (lf 112161729912964) (lf 112161729912964)) (node (lf 97318524477583) (lf 8043744282121173909550) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458639373) (lf 1022431477239513148) (lf 51132458639373) (lf 51132458639373)) (lf 7449927759)) (node (node (lf 7896026205551489900678) (lf 1135033558861054054) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638441930775) (lf 9298140900131284402234) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107586627) (lf 666610816484802574) (lf 6107586627) (lf 6107586627)) (lf 115457101795695841518534718)) (node (node (lf 88521357615247) (lf 1026933971449659420) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021045) (lf 1135026961187078234) (lf 139100906021045) (lf 139100906021045)) (node (lf 1126020867820241050) (lf 891795195900248086) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3309861))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (node (lf 3959775243) (lf 9371729710346070769708) (lf 3959775243) (lf 3959775243)) (node (lf 127007486189767) (lf 1130524463084568602) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243941) (lf 127554087092318) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7600842271574514024582) (lf 100064484524086) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583703087) (lf 837768493180338228) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629901) (lf 1130522267685158992) (lf 130306960629901) (lf 130306960629901)) (lf 7583965233)) (node (node (lf 12416458905) (lf 819749693805658140) (lf 12416458905) (lf 12416458905)) (node (lf 855784546461073558) (lf 963882476886474828) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832836805) (lf 738668410522861582) (lf 14832836805) (lf 14832836805)) (lf 3162371)) (node (node (lf 1319070) (lf 125351037239324) (lf 1319070) (lf 1319070)) (node (lf 4228243487) (lf 1144052852273938528) (lf 4228243487) (lf 4228243487)) (node (lf 12839492374438441746460) (lf 7305703371390492999706) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 3375413))) (node (node (node (lf 1384601) (lf 95666571690012) (lf 1384601) (lf 1384601)) (node (lf 97318390292621) (lf 927836088755142700) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286981) (lf 138003474546780) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 7674737344151785357360) (lf 1941707) (lf 1941707))) (node (node (lf 12013723795) (lf 113258758144078) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 8043618185729653817398) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644899552838074382) (lf 6789068428839538032652) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7852564533)) (node (node (lf 837756402512576650) (lf 819754091852234780) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124557991190806554) (lf 8486466157483194499150) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441748119) (lf 792721505279934484) (lf 119311441748119) (lf 119311441748119)) (lf 3244301)) (node (node (lf 88255274378863047984037892) (lf 6862963501421172195358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866543) (lf 1022413881831981068) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232909938767) (lf 855775199403425830) (lf 52232909938767) (lf 52232909938767)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 7600977379558972555294) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 499761) (lf 124805308383252) (lf 499761) (lf 499761)) (node (lf 6510288977) (lf 855787294031331388) (lf 6510288977) (lf 6510288977))) (node (node (lf 24740957921293) (lf 783720902222528556) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 8043618181331607306286) (lf 1433647) (lf 1433647)) (node (lf 13758980291) (lf 1022424879364341808) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 936857580453101638) (lf 16980484325) (lf 16980484325))) (node (node (lf 84023517546404981246148614) (lf 138547525812320) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996995733) (lf 918836585008037946) (lf 103915996995733) (lf 103915996995733)) (node (lf 62127843418185) (lf 8117360102938608271372) (lf 62127843418185) (lf 62127843418185)) (lf 2072701)) (node (node (lf 34636696870935) (lf 1135009369000722460) (lf 34636696870935) (lf 34636696870935)) (node (lf 33539064438813) (lf 1026938369496318038) (lf 33539064438813) (lf 33539064438813)) (node (lf 1777817) (lf 846764700942696470) (lf 1777817) (lf 1777817)) (lf 3326231))) (node (node (node (lf 565253) (lf 3424615) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 1035914782559698974) (lf 12416524455) (lf 12416524455)) (node (lf 15369543875) (lf 1044959918186889238) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 972885282389688388) (lf 1892455) (lf 1892455))) (node (node (lf 81604190059559036492267526) (lf 1035923580733145134) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 981880383795314734) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 1022431477373730878) (lf 114912724082829) (lf 114912724082829)) (lf 7449731119)) (node (node (lf 3825410071) (lf 139646903238768) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407855638) (lf 1135009369001033786) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 6493947546356924235790) (lf 1728659) (lf 1728659)) (lf 140204511707326)) (node (node (lf 105014166282383) (lf 1144027563506122780) (lf 105014166282383) (lf 105014166282383)) (node (lf 1135011022429913260) (lf 9371972930014716657754) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1810525) (lf 828750302701617178) (lf 1810525) (lf 1810525)) (lf 3227943))) (node (node (node (lf 204817) (lf 3187075) (lf 204817) (lf 204817)) (node (lf 11611234443) (lf 819749697698054188) (lf 11611234443) (lf 11611234443)) (node (lf 127008023109831) (lf 124806382223408) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960214593576) (lf 855775194974240806) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 3288473613) (lf 927843786880041018) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 918833286473154612) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854109071898132620) (lf 1044959922079203408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974947)) (node (node (lf 32437673631771) (lf 94564442800156) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639157) (lf 9298140910026889052236) (lf 12416639157) (lf 12416639157)) (node (lf 120960776290500) (lf 855762000834707470) (lf 120960776290500) (lf 120960776290500)) (lf 3416479)) (node (node (lf 2617548835) (lf 139646433230876) (lf 2617548835) (lf 2617548835)) (node (lf 34638576148511) (lf 1135033558256975974) (lf 34638576148511) (lf 34638576148511)) (node (lf 16980353229) (lf 846761398649716762) (lf 16980353229) (lf 16980353229)) (lf 3473719))) (node (node (node (lf 1138699) (lf 8926265372) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 981879283209945132) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047159881) (lf 1022408385884373028) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 855785090578890808) (lf 1958091) (lf 1958091))) (node (node (lf 7748434236364146507923) (lf 1135020364721520718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 918834387058524214) (lf 12550856883) (lf 12550856883)) (node (lf 114912858267791) (lf 6789095450437302304780) (lf 114912858267791) (lf 114912858267791)) (lf 7986798647)) (node (node (lf 981886983751221386) (lf 1035926877187244060) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399648923) (lf 981897974907617358) (lf 103916399648923) (lf 103916399648923)) (node (lf 118761685926038) (lf 936836693356052500) (lf 118761685926038) (lf 118761685926038)) (lf 3162383)) (node (node (lf 125906229436579) (lf 774706004842872862) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551833759) (lf 1022421578413490188) (lf 140200551833759) (lf 140200551833759)) (node (lf 52232909873183) (lf 1044926383753330726) (lf 52232909873183) (lf 52232909873183)) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 927828391100006430) (lf 2751782949) (lf 2751782949)) (node (lf 13356277955) (lf 1022438071625023508) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 972880884343177276) (lf 1892579) (lf 1892579))) (node (node (lf 81000833945388945089052676) (lf 963864887317676076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 25841409253391) (lf 7600977388355065577518) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698537163) (lf 990888681689284656) (lf 14698537163) (lf 14698537163)) (node (lf 16980484269) (lf 990906273539784784) (lf 16980484269) (lf 16980484269))) (node (node (lf 118208171548823) (lf 139647037456480) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973625493) (lf 927843785336537146) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912858317001) (lf 7969840193544191967244) (lf 114912858317001) (lf 114912858317001)) (lf 114852565098911132447113276)) (node (node (lf 52231030431771) (lf 112156629106716) (lf 52231030431771) (lf 52231030431771)) (node (lf 8389107765) (lf 1144031961552781398) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357961242) (lf 936836693490270230) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522845))) (node (node (node (lf 1613957) (lf 3342697) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 9298185920734395400222) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 1022413882771505178) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 108862389338182) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81605370723245044522893318) (lf 1144009971790233646) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131404458745999) (lf 1144009971320225838) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323589) (lf 124807321206846) (lf 130306155323589) (lf 130306155323589)) (lf 17114718415)) (node (node (lf 5973155865) (lf 927828389891653660) (lf 5973155865) (lf 5973155865)) (node (lf 105015777091751) (lf 1135009369001164858) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569923) (lf 855771899660582926) (lf 14698569923) (lf 14698569923)) (lf 8523751521)) (node (node (lf 105014031999119) (lf 117655261069340) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 125351842578528) (lf 1564735) (lf 1564735)) (node (lf 68725718605901) (lf 936836693758705690) (lf 68725718605901) (lf 68725718605901)) (lf 3391789))) (node (node (node (lf 598057) (lf 3506557) (lf 598057) (lf 598057)) (node (lf 12550758563) (lf 9297996777246626889772) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489772093574) (lf 124807321747518) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 828759094768107568) (lf 909355) (lf 909355))) (node (node (lf 1543675923) (lf 1144016568860000314) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409704) (lf 963869283820683316) (lf 97318457409704) (lf 97318457409704)) (node (lf 44535523139599) (lf 138003205570648) (lf 44535523139599) (lf 44535523139599)) (lf 2056403)) (node (node (lf 85232590831888008332066826) (lf 1144008871808172060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 1135019264605683788) (lf 12416622745) (lf 12416622745)) (node (lf 120960776175764) (lf 891790797853736974) (lf 120960776175764) (lf 120960776175764)) (lf 3383707)) (node (node (lf 11476983971) (lf 126451354222620) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705567) (lf 1022395190134030348) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701915) (lf 828752502127525924) (lf 69825498701915) (lf 69825498701915)) (lf 3440955))) (node (node (node (lf 9597722763) (lf 138547391594524) (lf 9597722763) (lf 9597722763)) (node (lf 130304812916909) (lf 94565516967980) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564270279) (lf 1022431475628900388) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 8117504244514963456060) (lf 2056395) (lf 2056395))) (node (node (lf 83417800140907063963435012) (lf 117656804786262) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 9371873831031705026614) (lf 12550824083) (lf 12550824083)) (node (lf 1071971074416656582) (lf 855771899526365196) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1900728)) (node (node (lf 33537051025421) (lf 927841584031383580) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 1026933971449806926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 1044923084413141012) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 8412490009117514285188) (lf 9371729702649489375262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1144019321196298398) (lf 1022438071088152588) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 69825364418591) (lf 936845490254381104) (lf 69825364418591) (lf 69825364418591)) (lf 3408201))))) (node (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 819742001116659742) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228358193) (lf 137999447867406) (lf 4228358193) (lf 4228358193)) (node (lf 6510338141) (lf 846777895753318456) (lf 6510338141) (lf 6510338141))) (node (node (lf 11476787339) (lf 86870344859678) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884109) (lf 1144008871808729132) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564335817) (lf 1022421580158320678) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 936853182406590526) (lf 7584194637) (lf 7584194637))) (node (node (lf 12147957909) (lf 125353386082400) (lf 12147957909) (lf 12147957909)) (node (lf 31339638464533) (lf 9371927874227233570870) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071970524325265550) (lf 87970326233100) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1040507)) (node (node (lf 51131384569877) (lf 100063074762780) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124085) (lf 1135020364117442638) (lf 4094124085) (lf 4094124085)) (node (lf 1549287205854838808) (lf 7674692292762348781588) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3277077))) (node (node (node (lf 1335443) (lf 3342685) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 963857189192777758) (lf 3825541157) (lf 3825541157)) (node (lf 1613893) (lf 1022413882503069718) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 891817190561988670) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 94567463469188) (lf 1144008872278605868) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015240155307) (lf 8486430111093989425198) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132727140421) (lf 1022431476971077688) (lf 51132727140421) (lf 51132727140421)) (lf 7584211023)) (node (node (lf 6715326495144419672198) (lf 1144039658604183652) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 846776247694688404) (lf 9371909862027747311674) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14027423944) (lf 990868890144440332) (lf 14027423944) (lf 14027423944)) (lf 1139548160517701820)) (node (node (lf 10551960982613777399830) (lf 963883575726948380) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723570810925) (lf 1026940568519573594) (lf 68723570810925) (lf 68723570810925)) (node (lf 121510733439131) (lf 7674638250666331865110) (lf 121510733439131) (lf 121510733439131)) (lf 3195173))) (node (node (node (lf 1171591) (lf 3285391) (lf 1171591) (lf 1171591)) (node (lf 3154485291) (lf 783720899605282860) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 1130517866014703642) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1044962122311188646) (lf 990910676015480920) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 927828394254614662) (lf 927841587856785462) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1450033) (lf 6863008549512073887796) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 124807858077766) (lf 130306960629957) (lf 130306960629957)) (lf 7584161873)) (node (node (lf 10805780629) (lf 1144001175226662940) (lf 10805780629) (lf 10805780629)) (node (lf 855785096552530086) (lf 8412643151291691417676) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14832787653) (lf 1044923084010487822) (lf 14832787653) (lf 14832787653)) (lf 1024097)) (node (node (lf 855771900802154638) (lf 119854284357660) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228309039) (lf 1144040757645852768) (lf 4228309039) (lf 4228309039)) (node (lf 68725987057693) (lf 6494001596149522546714) (lf 68725987057693) (lf 68725987057693)) (lf 3440943))) (node (node (node (lf 1253509) (lf 3211649) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 918828889500385324) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286983) (lf 138002669240400) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 855780692532379696) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 1144026464598868044) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 1035926877858742324) (lf 3691421747) (lf 3691421747)) (node (lf 52232104501263) (lf 6493893502061884063756) (lf 52232104501263) (lf 52232104501263)) (lf 137454121795762)) (node (node (lf 120409073901723) (lf 95663954444316) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550665754) (lf 8043744299713359953998) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232641372183) (lf 720660612706942996) (lf 52232641372183) (lf 52232641372183)) (lf 3326217)) (node (node (lf 55528894308389) (lf 6420241643651337650206) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015911309471) (lf 1022407284762116108) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701903) (lf 1044925284241702948) (lf 69825498701903) (lf 69825498701903)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 837756399626174494) (lf 127005875364007) (lf 127005875364007)) (node (lf 516145) (lf 1130517865209397262) (lf 516145) (lf 516145)) (node (lf 53332555800657) (lf 990893083829436472) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7453250302387237781643) (lf 1134993976442454046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 819750796135940142) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107537483) (lf 1044959919260631078) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 891820484667686980) (lf 7315693613) (lf 7315693613))) (node (node (lf 47832447049751) (lf 8926396512) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740197) (lf 1135007169977909302) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843434569) (lf 6936768482219049484300) (lf 62127843434569) (lf 62127843434569)) (lf 2089211)) (node (node (lf 10478164998020038557708) (lf 102261024309276) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 33539064504365) (lf 981902374027870294) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564384969) (lf 720660612841160726) (lf 14564384969) (lf 14564384969)) (lf 3227927))) (node (node (node (lf 106501) (lf 3375461) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 981871587702292510) (lf 7046897705) (lf 7046897705)) (node (lf 97926681079912863791333380) (lf 1022435872735952918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062977070778040484) (lf 104464342827070) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1171471) (lf 963865986829303854) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 963865984212058158) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 1022438074309378108) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449927727)) (node (node (lf 7896026205551422750854) (lf 1135033558995271782) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772698647) (lf 9371927876426256826426) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761491) (lf 720658413281001486) (lf 1761491) (lf 1761491)) (lf 17114808558)) (node (node (lf 105014166282395) (lf 1035941170838618140) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021037) (lf 1144034160576036954) (lf 139100906021037) (lf 139100906021037)) (node (lf 1126020867820175514) (lf 936831192174034966) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3326245))) (node (node (node (lf 139271) (lf 3424627) (lf 139271) (lf 139271)) (node (lf 11745468587) (lf 6862999537914772619308) (lf 11745468587) (lf 11745468587)) (node (lf 118211393151171) (lf 124804905287706) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273498697) (lf 6936768495413189017636) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1140973581) (lf 100064618741814) (lf 1140973581) (lf 1140973581)) (node (lf 62125695688721) (lf 837768494254080052) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854109071898132676) (lf 1022438075651555408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 111225344864161882050265136)) (node (node (lf 14563942553) (lf 837764092583575580) (lf 14563942553) (lf 14563942553)) (node (lf 1515577) (lf 963882477960216652) (lf 1515577) (lf 1515577)) (node (lf 14832836757) (lf 7674638246268285353998) (lf 14832836757) (lf 14832836757)) (lf 3195139)) (node (node (lf 10805821592) (lf 126450683084828) (lf 10805821592) (lf 10805821592)) (node (lf 8523341871) (lf 1035953266137808996) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 8117396139432208695322) (lf 14832853197) (lf 14832853197)) (lf 3473717))) (node (node (node (lf 1646745) (lf 102263507337244) (lf 1646745) (lf 1646745)) (node (lf 103915460059301) (lf 8043744281021662281772) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047028805) (lf 15235022942) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 936845485825196080) (lf 1941675) (lf 1941675))) (node (node (lf 14161207443) (lf 1035941173053407310) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 837769592691966006) (lf 12550840499) (lf 12550840499)) (node (lf 114912858300615) (lf 666609716973174796) (lf 114912858300615) (lf 114912858300615)) (lf 8523800663)) (node (node (lf 981871590588432522) (lf 837768490630152220) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105016045559987) (lf 963883577471844430) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311441649815) (lf 828750302298963988) (lf 119311441649815) (lf 119311441649815)) (lf 3260685)) (node (node (lf 88255274414891845003001860) (lf 7895981169550786134046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866527) (lf 792710508485935116) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451415) (lf 972868789715271718) (lf 69825364451415) (lf 69825364451415)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3227993) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447494) (lf 918821191845249054) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 466993) (lf 1022425976996937748) (lf 466993) (lf 466993)) (node (lf 827491) (lf 882808891795603516) (lf 827491) (lf 827491))) (node (node (lf 42333143965709) (lf 819749699107340332) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637904994343) (lf 837765194645454894) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698520779) (lf 1022425978875985968) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 972886377472131142) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546408279781031942) (lf 139646433230853) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 918836586081779770) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192781) (lf 8117396131735627300876) (lf 62128917192781) (lf 62128917192781)) (lf 8389566557)) (node (node (lf 52228882915351) (lf 1144016568389681180) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723570860061) (lf 1035945568885276758) (lf 68723570860061) (lf 68723570860061)) (node (lf 1794139) (lf 855771900197453846) (lf 1794139) (lf 1794139)) (lf 3244315))) (node (node (node (lf 1155205) (lf 3457383) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 86868935573534) (lf 15637749927) (lf 15637749927)) (node (lf 13758963909) (lf 124805308432410) (lf 13758963909) (lf 13758963909)) (node (lf 57731273252903) (lf 990899680899203140) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370651179753903570950) (lf 95666438012974) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105904783) (lf 1035923578652721198) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793849541) (lf 1130517868430622782) (lf 121509793849541) (lf 121509793849541)) (lf 17114718439)) (node (node (lf 5972893719) (lf 139647037456496) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730988573316399126) (lf 1144016568389992506) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698602707) (lf 747685508603494414) (lf 14698602707) (lf 14698602707)) (lf 8523849841)) (node (node (lf 87421577519247) (lf 981902372551442460) (lf 87421577519247) (lf 87421577519247)) (node (lf 138551150198964) (lf 1135026961187209306) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332555817037) (lf 846764701211131930) (lf 53332555817037) (lf 53332555817037)) (lf 3260711))) (node (node (node (lf 335889) (lf 3219847) (lf 335889) (lf 335889)) (node (lf 11745452195) (lf 8043618180232095678508) (lf 11745452195) (lf 11745452195)) (node (lf 7896134315035445444742) (lf 124806919094328) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257893) (lf 891803991993270310) (lf 15638257893) (lf 15638257893))) (node (node (lf 5435957261) (lf 102263507648570) (lf 5435957261) (lf 5435957261)) (node (lf 7583703057) (lf 927840485727911988) (lf 7583703057) (lf 7583703057)) (node (lf 8707854107422429315212) (lf 1130531063778312272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 679987)) (node (node (lf 50029859676187) (lf 1035922479140667420) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639145) (lf 9371927886321861476428) (lf 12416639145) (lf 12416639145)) (node (lf 120960776290452) (lf 7305793436785970806798) (lf 120960776290452) (lf 120960776290452)) (lf 3482023)) (node (node (lf 11208532131) (lf 125351842578460) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 1144040757645934694) (lf 69823216705591) (lf 69823216705591)) (node (lf 138553297944780) (lf 8117423161029972967450) (lf 138553297944780) (lf 138553297944780)) (lf 3522871))) (node (node (node (lf 1006739467) (lf 9060483100) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 981879284283686956) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485877828) (lf 1022413883442593828) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1958059) (lf 990893079400251448) (lf 1958059) (lf 1958059))) (node (node (lf 1220629) (lf 1144027564110495822) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 927841585239539766) (lf 12282388643) (lf 12282388643)) (node (lf 131405666967695) (lf 792721504743063564) (lf 131405666967695) (lf 131405666967695)) (lf 7986667575)) (node (node (lf 15944730714125) (lf 98963563118620) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 981897975981359182) (lf 103916399583387) (lf 103916399583387)) (node (lf 972895731106496662) (lf 972865490375082004) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211535)) (node (node (lf 99517413531813) (lf 6862972508620426952734) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551768223) (lf 1022425976460066828) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825364451359) (lf 828759099197292592) (lf 69825364451359) (lf 69825364451359)) (lf 3260743)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 3288670247) (lf 927828392173748254) (lf 3288670247) (lf 3288670247)) (node (lf 13624729795) (lf 124804502634516) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 990895282852692028) (lf 1859779) (lf 1859779))) (node (node (lf 81000834017446539126980612) (lf 94566926254124) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 918829987938271278) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893197963) (lf 1130524464560963632) (lf 13893197963) (lf 13893197963)) (lf 15906480301)) (node (node (lf 100615985488019) (lf 1035953267547095140) (lf 100615985488019) (lf 100615985488019)) (node (lf 103915996881045) (lf 9298086856935755857978) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912791199944) (lf 846753702068322316) (lf 114912791199944) (lf 114912791199944)) (lf 139104127525053)) (node (node (lf 34636696838159) (lf 1035940071326973980) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094009373) (lf 8486529212276024311894) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357895706) (lf 972865490509299734) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3408159))) (node (node (node (lf 122887) (lf 3359083) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 1134993975838375966) (lf 12416589993) (lf 12416589993)) (node (lf 56630151028807) (lf 1022420479841370138) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608413863) (lf 972891879459455056) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 96217938911371) (lf 1144009971924451374) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 1035923579323858990) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 1130517868833275972) (lf 114912724033677) (lf 114912724033677)) (lf 17114718383)) (node (node (lf 10268893333) (lf 981871586225405980) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091735) (lf 1144016568390123578) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569875) (lf 936836692953399310) (lf 14698569875) (lf 14698569875)) (lf 1040497)) (node (node (lf 7010483411371519295630) (lf 1135024762163740700) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341815) (lf 1135032458745249888) (lf 4228341815) (lf 4228341815)) (node (lf 51133398229021) (lf 972865490777735194) (lf 51133398229021) (lf 51133398229021)) (lf 3440941))) (node (node (node (lf 79791760605869320014184452) (lf 3359103) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 7600977387255553949740) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489704943750) (lf 138001461280830) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811083) (lf 7231970450385677025328) (lf 811083) (lf 811083))) (node (node (lf 1812111379) (lf 112159112298572) (lf 1812111379) (lf 1812111379)) (node (lf 11879694508) (lf 981883682330198068) (lf 11879694508) (lf 11879694508)) (node (lf 52232238784583) (lf 124809334472796) (lf 52232238784583) (lf 52232238784583)) (lf 2056371)) (node (node (lf 102815008776339) (lf 918829986595848220) (lf 102815008776339) (lf 102815008776339)) (node (lf 833265998702641304) (lf 1144026463994642508) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1761367) (lf 936826794127523854) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 12013854883) (lf 1144040757645852700) (lf 12013854883) (lf 12013854883)) (node (lf 34638307647519) (lf 1022398488668962828) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332690034719) (lf 846766900637040676) (lf 53332690034719) (lf 53332690034719)) (lf 3473723))) (node (node (node (lf 10403029131) (lf 139646903238684) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577741) (lf 1135001672419639340) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012103) (lf 1130517866685792292) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 936852082894962748) (lf 1663147) (lf 1663147))) (node (node (lf 10182728842672787832836) (lf 1144031962022789206) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 6863008549520194945170) (lf 963870382258569270) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 936862535504150670) (lf 882793497290637324) (lf 936862535504150670) (lf 936862535504150670)) (lf 1769656)) (node (node (lf 51129237069837) (lf 963870381587218460) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150619963546) (lf 1035941170838765646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287348809) (lf 6789194534027151147028) (lf 53332287348809) (lf 53332287348809)) (lf 3326223)) (node (node (lf 8412526037914533249156) (lf 810734800788160542) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1144019321196232862) (lf 124803965763596) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364353055) (lf 972874287273410608) (lf 69825364353055) (lf 69825364353055)) (lf 3457357))))) (node (node (node (node (node (lf 548875) (lf 3260753) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 9371765731446508404766) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516157) (lf 1022408384407977998) (lf 516157) (lf 516157)) (node (lf 53332690018385) (lf 855785095008075832) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 13624270987) (lf 86870479077406) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 810743597954924590) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638077641) (lf 1022425978204897318) (lf 15638077641) (lf 15638077641)) (node (lf 7584194605) (lf 8117540274411494113342) (lf 7584194605) (lf 7584194605))) (node (node (lf 810731505810817156) (lf 126452763508832) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 100063075106870) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 1044923083876270092) (lf 1712209) (lf 1712209)) (lf 1007707)) (node (node (lf 51131384569869) (lf 1135007169977434140) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124077) (lf 1144027563506401358) (lf 4094124077) (lf 4094124077)) (node (lf 1549291054346862616) (lf 7969840197942238478356) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3293461))) (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 9371909846634584522782) (lf 7046766629) (lf 7046766629)) (node (lf 55530236715075) (lf 1022425977131155478) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307766132933) (lf 936853186835775550) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112159649513604) (lf 1144008872412823596) (lf 112159649513604) (lf 112159649513604)) (node (lf 97318524510351) (lf 927837188266770478) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388872717) (lf 1130517868027969592) (lf 44535388872717) (lf 44535388872717)) (lf 7584210991)) (node (node (lf 7895918115861830975622) (lf 126452763590758) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 846777897163456660) (lf 981886979791339578) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728595) (lf 720657313769357326) (lf 1728595) (lf 1728595)) (lf 2089087)) (node (node (lf 10551960982613777399822) (lf 981897974504865820) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 68723570810909) (lf 1035947767908532314) (lf 68723570810909) (lf 68723570810909)) (node (lf 121510733373595) (lf 7674692293861860409366) (lf 121510733373595) (lf 121510733373595)) (lf 3227941))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (node (lf 3959791659) (lf 8486285994806401679404) (lf 3959791659) (lf 3959791659)) (node (lf 98531217821735768226848774) (lf 1022435873004388378) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071983720075411622) (lf 118757993988184) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 927837190347636870) (lf 963870384875814966) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3288719405) (lf 819754095744565300) (lf 3288719405) (lf 3288719405)) (node (lf 121509793800333) (lf 1044959921408114758) (lf 121509793800333) (lf 121509793800333)) (lf 7584161841)) (node (node (lf 12416393365) (lf 783720896249823260) (lf 12416393365) (lf 12416393365)) (node (lf 855785096552530070) (lf 927853680941187148) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14832787605) (lf 6493992582353198022670) (lf 14832787605) (lf 14832787605)) (lf 925793)) (node (node (lf 10805821592) (lf 1135026961187029020) (lf 10805821592) (lf 10805821592)) (node (lf 4228309023) (lf 138546787516512) (lf 4228309023) (lf 4228309023)) (node (lf 68725718491165) (lf 6789194537325686030362) (lf 68725718491165) (lf 68725718491165)) (lf 3457327))) (node (node (node (lf 1384581) (lf 86870344319004) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 9371864818334892130348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028807) (lf 124809066578008) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 7674728336952530599984) (lf 1941731) (lf 1941731))) (node (node (lf 14161191059) (lf 963883579015348302) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 1144013269855240244) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644900102929465414) (lf 7674485122781442850828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8389566565)) (node (node (lf 120409073868947) (lf 1035923578652311580) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 963883576398102606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038939215151174) (lf 6789095454835348815892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178765)) (node (node (lf 55528894341157) (lf 6641602572536254922782) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866551) (lf 1022408384273760268) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689936415) (lf 828753601639153702) (lf 53332689936415) (lf 53332689936415)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 9297996769550045495326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4094107697) (lf 124804099981326) (lf 4094107697) (lf 4094107697)) (node (lf 6510321753) (lf 101165807943736) (lf 6510321753) (lf 6510321753))) (node (node (lf 1155085) (lf 1144001175831429150) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 819750797209681966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107553867) (lf 1022418282294476848) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 936856480941473860) (lf 8389501005) (lf 8389501005))) (node (node (lf 84022336846697872777953286) (lf 7516979207) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 1144014369366868022) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192783) (lf 7010555458514021908492) (lf 62128917192783) (lf 62128917192783)) (lf 2056411)) (node (node (lf 1302559) (lf 1026922976333217820) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 9298140915524447191126) (lf 33539064504349) (lf 33539064504349)) (node (lf 14564384921) (lf 792721505414152214) (lf 14564384921) (lf 14564384921)) (lf 3277079))) (node (node (node (lf 172037) (lf 3424613) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 9298140884738121613342) (lf 11342766245) (lf 11342766245)) (node (lf 11953940561512800755716) (lf 1022438071759241238) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8707908163813707907236) (lf 1044939577892864062) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 43433863553039) (lf 95666437881902) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155279) (lf 9298122879135705120814) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939107644646129676) (lf 1130524465366270012) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523735119)) (node (node (lf 1253401) (lf 138547391594608) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 1035930175722487866) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794259) (lf 675618015739559950) (lf 1794259) (lf 1794259)) (lf 140204511707326)) (node (node (lf 88521357582479) (lf 113257214492700) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971885) (lf 1026940569324912730) (lf 139100905971885) (lf 139100905971885)) (node (lf 9224362949183415074970) (lf 738678310154043418) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162407))) (node (node (node (lf 598023) (lf 3252619) (lf 598023) (lf 598023)) (node (lf 11611234467) (lf 9297969755648862617644) (lf 11611234467) (lf 11611234467)) (node (lf 127007486173379) (lf 124805576917028) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243913) (lf 7674638259462424887334) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288473615) (lf 1135007170581987382) (lf 3288473615) (lf 3288473615)) (node (lf 3288702993) (lf 9297996781644673400884) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 124808529166416) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 958547)) (node (node (lf 14564139161) (lf 927836086473162780) (lf 14564139161) (lf 14564139161)) (node (lf 3825655861) (lf 981896875395989580) (lf 3825655861) (lf 3825655861)) (node (lf 14564237461) (lf 828740403070435342) (lf 14564237461) (lf 14564237461)) (lf 3227907)) (node (node (lf 1319064) (lf 7516979228) (lf 1319064) (lf 1319064)) (node (lf 8523341855) (lf 9298194966416557129828) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 7674692296060883664922) (lf 16980353243) (lf 16980353243)) (lf 3408183))) (node (node (node (lf 1646761) (lf 113258623778844) (lf 1646761) (lf 1646761)) (node (lf 95119232770189) (lf 963864884700430380) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973352521) (lf 16845635678) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 8560226095687728234544) (lf 1958115) (lf 1958115))) (node (node (lf 12013756563) (lf 113258624057422) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 9297996782744185028662) (lf 12148170915) (lf 12148170915)) (node (lf 114912858300559) (lf 720658413146783756) (lf 114912858300559) (lf 114912858300559)) (lf 8523800631)) (node (node (lf 981886983952621714) (lf 98962489376796) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105016045559963) (lf 9298122896727891165262) (lf 105016045559963) (lf 105016045559963)) (node (lf 118211661586583) (lf 846764700808478740) (lf 118211661586583) (lf 118211661586583)) (lf 3293453)) (node (node (lf 88255274414894044227608580) (lf 8043555122140730982430) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 105015642808479) (lf 1022418279878557708) (lf 105015642808479) (lf 105015642808479)) (node (lf 52232909938719) (lf 990883188224786470) (lf 52232909938719) (lf 52232909938719)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 7896134291938117009438) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1597507) (lf 1022431474555158548) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 891816091050360892) (lf 843875) (lf 843875))) (node (node (lf 42334217805837) (lf 837764097616855084) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 837765195719196718) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 1022431476434206768) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 990900775981645894) (lf 15906676909) (lf 15906676909))) (node (node (lf 118207768879251) (lf 139646903238752) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447589) (lf 7896134307331279798330) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553310987325458780586000) (lf 828739303558807564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8389566525)) (node (node (lf 34636696870927) (lf 927853678659469340) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094074925) (lf 117655261151318) (lf 4094074925) (lf 4094074925)) (node (lf 52233044189211) (lf 882793497961725974) (lf 52233044189211) (lf 52233044189211)) (lf 3375389))) (node (node (node (lf 1220741) (lf 3506535) (lf 1220741) (lf 1220741)) (node (lf 11879653541) (lf 1134993975838244894) (lf 11879653541) (lf 11879653541)) (node (lf 15369609413) (lf 137999447965722) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798918) (lf 107762877710404) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370723237347941498886) (lf 95666572230702) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105872015) (lf 95665028595758) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 1022438074443595838) (lf 112713566560397) (lf 112713566560397)) (lf 16040911055)) (node (node (lf 3825410069) (lf 1144052852743716988) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091763) (lf 1026922977138868282) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134467) (lf 792721504877281294) (lf 14430134467) (lf 14430134467)) (lf 8523849825)) (node (node (lf 105014032031895) (lf 117654187327516) (lf 105014032031895) (lf 105014032031895)) (node (lf 138551150198956) (lf 1144034160576168026) (lf 138551150198956) (lf 138551150198956)) (node (lf 68725987057755) (lf 855771900465889306) (lf 68725987057755) (lf 68725987057755)) (lf 3309863))) (node (node (node (lf 598033) (lf 3375485) (lf 598033) (lf 598033)) (node (lf 12550791339) (lf 837764095133827116) (lf 12550791339) (lf 12550791339)) (node (lf 8486430125394151096454) (lf 124807187529788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1049465172316979368) (lf 6936804530807277813808) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5436219409) (lf 102263507779642) (lf 5436219409) (lf 5436219409)) (node (lf 97318524526761) (lf 927840486801653812) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854109071898083468) (lf 1022438076188426328) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 111830139851395718072385586)) (node (node (lf 50031738724379) (lf 94565516541980) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639129) (lf 1026932871938179148) (lf 12416639129) (lf 12416639129)) (node (lf 118761350267028) (lf 7674728318260832927758) (lf 118761350267028) (lf 118761350267028)) (lf 3514795)) (node (node (lf 11476967587) (lf 1135032458745249820) (lf 11476967587) (lf 11476967587)) (node (lf 34638576082975) (lf 9372081023002843512934) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332690034775) (lf 855768597904474138) (lf 53332690034775) (lf 53332690034775)) (lf 3359035))) (node (node (node (lf 1812045835) (lf 8926396444) (lf 1812045835) (lf 1812045835)) (node (lf 130304007577765) (lf 9371927868729675431980) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512069) (lf 1022420480512458788) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 8117423179721670639676) (lf 1859787) (lf 1859787))) (node (node (lf 29139004465171) (lf 117656804655190) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 927841586313281590) (lf 12282388627) (lf 12282388627)) (node (lf 113813078204559) (lf 828750301762093068) (lf 113813078204559) (lf 113813078204559)) (lf 15638143161)) (node (node (lf 33537051025429) (lf 1135006070465789980) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911276699) (lf 9298140911126400680014) (lf 105015911276699) (lf 105015911276699)) (node (lf 118761685827734) (lf 990879888884596756) (lf 118761685827734) (lf 118761685827734)) (lf 3244303)) (node (node (lf 125906229502117) (lf 783713203023888414) (lf 125906229502117) (lf 125906229502117)) (node (lf 860289795624386718) (lf 1022431474018287628) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825364418639) (lf 846773497706807344) (lf 69825364418639) (lf 69825364418639)) (lf 3293511)))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 9371873817837565493278) (lf 3825541159) (lf 3825541159)) (node (lf 14161600707) (lf 1022401787874983958) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 103364831199292) (lf 1859747) (lf 1859747))) (node (node (lf 81000834017453136196747268) (lf 1035922481221517356) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 91277957943850287122169894) (lf 918829989012013102) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698504387) (lf 124806381682736) (lf 14698504387) (lf 14698504387)) (lf 1957999)) (node (node (lf 118208171532435) (lf 1035953267681312868) (lf 118208171532435) (lf 118208171532435)) (node (lf 846777897163571364) (lf 9371873833230728282170) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 114912791199944) (lf 8117423153333391573004) (lf 114912791199944) (lf 114912791199944)) (lf 139105000063196)) (node (node (lf 52228882882575) (lf 112157702848540) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107757) (lf 9371972927815693402198) (lf 8389107757) (lf 8389107757)) (node (lf 104576584816600607743361050) (lf 990879889018814486) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3490079))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 1144001175227334686) (lf 15637815465) (lf 15637815465)) (node (lf 56630687948871) (lf 1130507970409906202) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071984270166999238) (lf 990906277968969808) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 113811198697611) (lf 98964972765236) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781442908838841073806) (lf 9298194936729743179822) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960662733) (lf 1022431477910601798) (lf 130306960662733) (lf 130306960662733)) (lf 16040714415)) (node (node (lf 10805780631) (lf 86867861291036) (lf 10805780631) (lf 10805780631)) (node (lf 101717107859607) (lf 9372080998813587701818) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832836819) (lf 972865489972428814) (lf 14832836819) (lf 14832836819)) (lf 1040481)) (node (node (lf 720663361889681550) (lf 1144031961552699420) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4228341807) (lf 1144039658134208608) (lf 4228341807) (lf 4228341807)) (node (lf 68725718605853) (lf 990879889287249946) (lf 68725718605853) (lf 68725718605853)) (lf 3457325))) (node (node (node (lf 1253511) (lf 3383707) (lf 1253511) (lf 1253511)) (node (lf 1417261) (lf 7896125292435443646508) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 124807724400708) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 7674692308155511570480) (lf 811051) (lf 811051))) (node (node (lf 1812127763) (lf 112159112429644) (lf 1812127763) (lf 1812127763)) (node (lf 11879694504) (lf 98963563479092) (lf 11879694504) (lf 11879694504)) (node (lf 44535523106831) (lf 138003474006108) (lf 44535523106831) (lf 44535523106831)) (lf 1859795)) (node (node (lf 120407194820755) (lf 927837185984806940) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 1026932872743518284) (lf 1531963) (lf 1531963)) (node (lf 52232775721031) (lf 972855591146553358) (lf 52232775721031) (lf 52232775721031)) (lf 3211529)) (node (node (lf 8338730055520019054755) (lf 138546787516444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216672815) (lf 1022399588180606988) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690001999) (lf 855774099891798052) (lf 53332690001999) (lf 53332690001999)) (lf 3506491))) (node (node (node (lf 11476770955) (lf 927828393717252126) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 1144008871808598060) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399365) (lf 124805576376356) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 8560226102284798001212) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10182836929063844724740) (lf 1144034161046044762) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 8486466144289054965814) (lf 1482805) (lf 1482805)) (node (lf 8781587041621250719886) (lf 936836692819181580) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 15571026104)) (node (node (lf 51131384569883) (lf 981884780365135900) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224218816401005428890) (lf 113257214640206) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1549291054346977352) (lf 6936768486617095995412) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3178773)) (node (node (lf 1368103) (lf 6863008537417445982238) (lf 1368103) (lf 1368103)) (node (lf 1144019320927797406) (lf 1044959917515800588) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105785658228184424395685918) (lf 990888685782925360) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440975))))))
set_option maxRecDepth 524288 in
private def p25157 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7f414544e9891614242744fc18b261bf21abc4151c1d0d561ab83549f230d5c7c887009f7f3f047df4fc78b161bf27e2c5770ae6107c22b4fc38a5a155a7e0c5e50bb62dda7dfcb810be22eaa7dec14d039d3eee0a181410df93ee637c86fb029e0d72742c52f0dc90d561aa80709d0333ec6b881831c55354e6a98e8509be3a027dbc04700920d2a7dacd3119c605d46934fb39b7e367c0c88d409f63005c00c816c82330d5c08c83468faf185c35686f3040218e23adc75b0fad189630a86248f9b1f343dfc8490f7d3ebe6098be31f5b05d461a4fab887e33127d4c03700723b0278dcdb11ad605d467a44e38d5a1bcc10084e29d67092478d482d84923aca3e5c2690cfd189641687cb0c4a0c24324834d0df53e9e29485ed0b35200642488009f4b00ec7114fa399f205d46da4fa19aca349c0cc8d788f7b079c3de48519eb63e7a417c247070e3c6a3dec6eb0c2a1a341638245072e1894132882f10a21ef27cac2c71f293e7e172834f06613e7637185569d971f1c3ee46d79d961b5a7cdc03700723e661758353064531de0f38c76991b086c6464f9780ce0b627cac245053d3e4e2c585709f23050c1a44f8f87b232d23b0c84f0ec201727b8c05d1ee207a27c6c2a904213dde7bb8f890df92046408878990a61e227c5c14100e13e260a580709097216442586d69f0f158c473478190aa1e027c2c0db02213e063868f8116e33e142eb85d90bb62dc27c2cf85170617ac5cd4f858bda17c45b34f818e1e1c347c08bad1f072dcc2fb8b889f031c3c3868f7d1eff2e442ef8b789efb17842f28b649ef7050c09247d190a21f42527c399073a293a7bcc6eb109b214442686d6902b213c40a477390a61dca7b3cf791ece2e3a7bcc5ed0bee2dda3b4c8550ed13dde0a680709eeb1d1448b4f738e8a246a5c5c4850df1275e1c889d6920b176c5c54903920624140384f718f4a1d7a7b7ceb50f9d3db62c3876380ba1d8c40b4f6b86320ed27b4c815109e2012431c04505851e9e42787a69043162c2b941718dda17b4294859b104220ac3ef886306ce196c395416f82e2007c0b74f678be22dba7b2c3670fc216827b1c34b068a03a40a081269ec3088c0f447e18fc21f94411472f8e1a1ad43974f4f8dea3d3a78bc70f1e2d202e428880a9d4314bc7504f5f829e08f40384ed38e12055c2de8ed29ebb1f943f04f5b8fa620d6424883490af3b1442b4f1b8e120ef478d4f598a52175c2cc4f578e1205642ee859c9eab14947a9c06f05c13c7e30b8f1e9ea319dc36f85ae9e9f043419a4637887e18da256c5c30d22025c2564f4d890601c27a5c4950a5e17342d74f498ec601723adc75b0f71210642086629ab710fc6ad4f278e221b8c17c82fb1e4e16c2731c39d1cc53d1e12b867e9e8b03042804f43886e13327a0c6e30aa9217e38883eb0d7a1cca40cc85f10313cfe388825d02d20dfa79ec06d03913cee074812c9e7314c4299802a9e6f1c441f687329e6b1c441f687309e67048c1a54f31893a1264015463b8c2e18ea797c3f10e5d3cb630d861f042120f63ad883d0cc520fe331829f107e21643e14f2b8cc6215c42f883c8eaf1d5c410481b90b2206a794c4a11e4f127c0154493892e124c015486190c2206a792c02702d91086045842101e200aa791c3ad0d360a22779c61d0c3e00aa3fec8490ff91f6634e8ef28f931864349862c8eab030412b83e905811d4e091834689c7185c3ec87dd0ea61d543e1883110820a8c31d84e30cc51d663ac87c89067103c19847c58f8a21444194f2184920a7a78fc43f0c753c760ac8dc09e370ba41b14f1984920ba41b54f178b9e1c7a3e3c8490f8d1d8e42287629e2b106c22b4f13807208bc0ea81fc9e230cf41ae4f0f809208c4154820e814b00d413c80a481cf039c07286e49e1b0bb41bc4f0b85d60d1a784c03705d60bdc0834f078dc615c2782cf051bea08b47014f05845208ac7084f03806e051c0384ee78c7a11f47734f0183aa07ea77fc04b083a124422a4efd8c32187421c4efb9c4a119c7174ef98d2a195a77bcc6108c6318a77ac47708f21332779c71104a219fa6f2c6b7092219fa6eccdd91be6086c6f24dd98442089c6ec4ee780923b9a778c049046601c2777c0e3020d3bb61fb86bd07f53bae0718147020d3ba6126869d092a19fa773c21300521162772c04b08fa01c2721c6c70d96390a771c27905c13b86078852f02d93b7e38686e49dbb09fc76c4edb9db2029c34e82889db300d405247a590aa1e923f7c22f0fdd3b5e0a581cc8fdf01240ea82128f3b214c3f746cf8fb221643ce46598e061f5c3ef875b0eae215c410859b0b3a1b3c32c871a9dab0f5c05881a69da31c2424681571da21d6c3eb88191da70da436a859e9da31e5c0c54ecf8e161a4c3904ecd890e01c2765c84d10a21f6a764c6bf0a093b1e0af816300553b1642f87d690c31d4c43044ad8a12122c2564ea39d4616c2761c44d00553b0617683249d7f070415781be8c5718643154ebd89021be275dc15906d53ae608681a49d6f1c3c29a849b0b513abe3878eae97ab1cfc5ea4eb590b21f62759c2e706c53ac63b9885310053abe24d8ead8a6a16c2755c2f305f2084a754c70702b20d9a42ec85f10b93a9e1ce8ea5812e062a751c53b0a7a00aa750c5cf0b513a7e2ef848b087e139a74ec06b05c1) (q (ReplayFast.packedGroup 6 0x418e34d8720a0c30bcc372505f85d60c82423c6bd108d41761a986fca0b70bac1a9831ea0b309341605057849a19fa82ac745179114e617685391e19414e24786b309d541463a28b96a09f0dcc372504d8eb2198a825c39502ae1962347c68f16b1412603d802a82e3055c0b85047827a0492822c201053d3d6e7ad8330a0870bb41bd504187a62cf2797c6b31e5d40fe05886b3054140f633e828ca0770ba41b246598cb20d9281cc7a1104508561198214a06f10c42a9503582a60d92819c36f02dd0a06140867e83ef07dc818c6970c6140be1d58724a05b0e1c815c24706cd40a635f867ea04f09441bc502585da1b92811c085019540861288f0ca03f096c12e8f38a03b01fc76c501b83e20a2280cc5bd0b39405e3cc818aa02b19547f250139d4219ac78b50118d6a3f7a807c02105f940362da81551d49402e20d8454a01308d4107500781ce0c3c08347ed88561fb402e50058d261c7a7c6c47b08fa1be27b1c25705853c4604180c295ef1bec547c4890df928161d583f68d3f050409244e9960e3e345028f111db63f9c7ef873115ee2a3c332869f077602c43a28b0d0e3e13a47b150038482195a800c23d06b93ffe2b3880b10393ff60a381069ff7020c0654ff981ce041a7fbc1131feb1e243a84f438d2a3d0a7f9c6990e3d3fc604180c49fdf03a40b5483b8b6a123441d4fed8b9a3fae29785a89fd31af43994fe78d7a3f7a7f2c695086e18aa427c509109d3f6e1248fda9e2317a42f38f11161d3f6e1ca871b10ae0d9a7e4c801103d3e9e34c87209f1b1cfc5874f898d32174c38f4f858ce63f7a7b2c6fb160708fc32b4af3891e1662274c81f104620043d084e915e61744581898502aa069a7b1c5b31e2e174c4c28b0315e60554246859c9ec314d42d44f5984920daa3ffc7ff1016159a797c245101113f633984fc9e33106c22c4f1195ee3b6e35d8fde8c4b1bac3124ed18b7a3b42769c7091ec93aee0228fda9d4718647e44e9f891a3b4a742cfb71ec505c6384817090b31c3c7514855806a3b6a31bc6f10c6d214e3848eba909f1aac74f48498e1e3a12423c70d1e5d20b6384882c908b00fc7c2484380923e32420c23d1f111c163828fa690771c1c7ac482b80623d82414c1411e21032602380c8904b0f4478c480780fa3b821b3c70906cd03ee01780fa83d700c40f541ed806207b20f4c03103d110b6019842c885700cc215409d805a027204fc02d013d02660168098813700b404d40a1805a0282089c03f0225044601f8110822b00fc08a410f807e043a07fc02f01fd02ce01e80b2816f00f405b40b5807a02d205dc03d017502e601e80b8840b010410242078082081a101c041040504060178100885f00cc21741ef806207ba104c041041103f601780fc8887010c221444580861112220c0430881111e02184468c73185c31c47bb90b21eea3dac8450f691ea642287a88edb21143b64779908a1de23fac845100d1fce42287f48e9f213c3a747b3909e1eca3c6c84f0f191e0e42787828fcb213c3f947d58fca1f523e0c7e50f811e863f287a08f371f943cd480f9056203a3cfc82b0f3d1e6641587989013212442047fb9092211a3f1c7e310491fb63f187ec8ff31f8c41d47e98fc620223dbc7e30ff11ebe41487b68f5720a43d5474d90aa1d323b2c8550fd11d2e429874a8ebf214c3d746639086198a23ac7fb08e901763b2805c8ebb1d7c02e47518eba0172006c75100191d3e3a7800c8e9b1d3400643638e120d8a1b5c70906d50d96384836486d31c241b4471b8e061c6a395c7050e551676383859c8b431c1c2d045998e0e16622cdc7070b35167e383859e9f9f01147e74f7b808e3dea78ac04b1e293c8e1288f228eab1afc3aa4f3b808e3cea756c70f1d593c363888f0c9e0308bc7804eeb806e3baa773c2351dcd3bbe01b8eee9dbb01f476e420f8092083a108c0490421084e0248212842f012410b44598096116222ec04b08b9115e025845688ab012c22a445b8096116a398c70d0e611cce3868732842b012410a41fb807207ea755c0491d5516b638785ac8b571c3c2d543818e220e022d8c70f0b6116a638785a88b5f1c3c2d74ea18e1e3a82391c70b0e45029e01a80a683bf187c0ef44238c3a108a083c037020d031e02280c68197011406546478c36191a093c047024d04a60238128825b011c096412b808e04aa7f1c0450191030e02280c2818b011406240a9806a02a2055c0350155049602381248c5b186431646458c361912321c61b0c85190630d86408c7f186c31f41f9807207e20fec03903f910e601d843886f31c441bc437b8e220dea1bec71106f90dfe388837e8c5f186431746318c3218c2392c70b0e491c8638587208e3f1c2c38f4fd1808a3f427a5c70f1e953d463878f509e5b01247964efd80763bf2754c5ef02b21964754472d8cd219943964fe18e8a2c1a6adc5f91ab51d2e3a5800c9fbf1c343964fdd900a14627edc0c3010a2a0e043867e94932a0c16582d114912a0e56082c71505107e22c861d083e1b927ecc6e501e63f5229cc67904ba096c37285378a6e14e40154fd79c32184c70d4fd58cf219dc0468ef29fa7381420a8df69fa313bc7e7c08701893f360228049057d099634681e704c93f2e7e585e90bb628ba7e5cbab0bea28da7e2cfc5009615da7e4c61f0cf2) (ReplayFast.packedGroup 6 0x38bc3a785491c52016402b805b0a9e35c4213830503da0404326877f0f0a1d7c3b6820501360a4c03980751a761dbe27980c68c43013c6fc845f007610dc0258071046e377c1188deb03a608f4703841b0e9e152471484390a9e18846b8842721791d3e2a4854b1c5118a62098e12884f35c471590c502f236da027c5491c52013c67d90af013b117c62d8c5d1c5e3bec238846d1c4e388c25e841b0872147427884ed217202aa028c0ef0dc9013e028804f1bbe023c2a48e2908be02747178efb08e211b47138e230a963a04314822f0e9e38bc2368e231df601446b8845f084e3c6480586b70c811d2e06d80fc8c533bec0258039086e117c03844278a9238a402c855d0ada38b46ca80db033e03f43c08844813b013c6ef823b0a9238a462d8c5d013a38942308e230a8218a437281d903fa0c441868e13081e381a18ac1d903f902760278ddf047610dc01c8ee480a3013c6ef85491c5210dc62d8c5d0a86039c3728315020d013e2a48e2918b6317404e8d71009e01442a685431c56061c8638e1280a3152471484371dde15346db817d1c55013e7d28e230ede098404e8d710f0e08d46f581d30a9238a402b805b0a9a38ac25580a10ed61d9c3d3882b03d60bfc213843700a2013c0838eef01b21d2c03b8db69f4b02746b885490a9e38a23c3c0370a9238a421b8ee51c4a11842a78e22813b023c2a48e2901ea1e1c740809d0a96388a04ec45f08c211a47128e27013a1d3e69d84f30a4502763b78787011e03d47408fa51bd6074c130805700a2013c02d8075052e42cc41581eb01ee109c214874f0ed602727d2c5491c5210dc22f8049046a01c400a8fa508c211a47128e271c5a18f422c84570aba15b426c84f31b2a42c469d47878ede098421b87872102430471284611c463d3402380451b2a34ec06d80752159420602c8057000a002484050c18ede10dc02582610f0e3d3471185491c52016486487852181432602b805b0eda1ea4050842903d51e1e02c805b046a09046f58e0703a60c14080878703d11dbe130808f0a9238a402c805700b6117c7178efb08da388c20d854f0a9635c4740876f0ed602640508003000a128c07e84390f0a18843d481ea8edf023c2a48e2908da388c2a5854f1d0235c401d843700b2016c22f87830f6603f408080d90006002406d83050ede3654703864d0ada3bc40948deb0652081a859c4691c4e015c22f87a30ee642cc26c8522a18f0c4c37250c182020c1437b8e0686730ce4372476f811e1524714805700b6153c2a590ad1d02002404c81eb0f561dba856c08f0a9238a402c80570a9e152c6b88e812103026484080fc8a93119471284731c5e11ac711804b086e42b47a6443788be164c714846f08d6389c71185490a4a12e421b813d0aa910de22f85931c5211ac71184651c4a11bc71384370a4a12e471585231b2a13cc2298e2d1a760714300819f0ac2288a85ec30503d910de2c98e2908d6388c22f84731c5e01ac85e84370cad42f62c98e2908de15be713845f0a4915262c98e2908de389c22f85250b2638a42358e230a92164c714846b1c4611bc71384b90ade36542328e2508be35c406d90b71a7613cc860456f8dc6164c714846b1c461194712846f1c4e11cc717805708be050409e856f01da3c64805863d09b213cc1a28d3b025a063c85e8524a18b3a0425e90c380fa029a860c41b08aa14b42aa84b90a3d42fe044816c83db016402d81ed02021e1e3d58786a17b128c25e84b919f63a0485dc075016a026c3bac7690ee942e634b867f04de18b285bcd7100b2015c25184bd19f63a0403a80fd2102026a85ac0fb0f020442859c075016d42c602c8057033e21143c78779016a01cc03a8cfb014e13042638e2708d2388a773c49109b238b462d8c5d098212e425f8cfb1c46118471284f309e234ec33f80752162050c0a781491b2a381c6b8858f1dcd42c669d80751c5a316c62e90b10dee17342a6853f0dca381c6b88ee71b2a03ac094812705e6070c04481729dcf016402b819f01b602d43bb878d021e0ca41968ee71bd542c603a805900ae15742b68d95033e02d43bb878d108a15346b850af8dee105470350ad848208fc3cace07082a37e20adc0df02b604443c68794a15701ec06250a98dc20d22853c49b0b6114de29b90950ae2047c76150a5846e07f2851cf31211516ee2dd85bf13353d3601d8f4ca143295c1cf8b32a13f3ce42ab509d8bc217b45d2509b80f202d284cc33d0255425e66885611855425629b8572a12703cc01542a184920a8278cc4771e3142460e981e89dab09d40fd4b93870a0e5c1cc894c920b2e7c4828b928d9f0f5c1248ed50d9e0d9a847c73f13c141863889060a11b09441be418d812e06321f1c2f307c51e2e07d87818f021e2a845c6b70cfd422603e816ca10f0eac17687210cda0dfa842c745175141a639f8bb6a0cf0bcc1f3906720d1420e39f8b3ca1031db43c2507f85ce0e141b2507d87120e7452c502d932240b44ab43e387c6095c1c044af891a12ba2c2cf490b0941ee40c87968b0b205c2c250798d360eb43905077841a0d2a32cc1590cb141d60748126a0d741ac5ec50738e724152838c34f05ca0cca837c16f1b6d41b61a9905ea0d71ce439f8bc68cb30e2c1e08658962b2c6c2848b14a0d30f9c39950678cea0e02832c7451661))) (q (q (ReplayFast.packedGroup 6 0xa32881c6e1036606bc1a54c8da2063234640510f860e4242886cf490f0a03f2885c07b0185442603b8098a14b186430f90a4a20f05140e751058982029a881c227044231ca7b8c1d31ee1440600b80a6a1ff0c6c3124c07808200f460350fd80f6031a87dc78f022130c609f81b1038d307e33786770a0e13ec36f85a91862309c26e855f16ca307c2cb8c2e902304444088580a1f304f407081068c4b186430f8624a1ef007c05350f58c46317a7d5c6df0ae53e46330859e9f1b186430f8f83847607f277ec23b051521ae7c48efc81231a6c1d78091122a209c4358bcd17161224642cc630c26319a5e6c6190c36400c581843c90d7209c43549738e8e423a435c6f90df619e43a3873f12e6314c2068c5b179a01bc03080670a563be44354bcd98e21bec37c814f0cf2186430d861f03fa3ee4627828b067600d46288bcd00e2012c494863518c12f3630c861b1f1a12046308c5f0c6a188c5e6497398e21bec37c814f0c3209cc11e8c4f05be3ee4423893317a224d431180710902317a435cc630c1631b2428c6f3078a1f5c100885090d321a44358070923312e423f8438922b1a6c38f4909865a308208cc0370231219630c861b12ea25cc325897083cb11fc25e85248123079404846a998d22f8c0be8183186a438460945138e7a273a0f2c1e50a26209c354452b829e01c411e852a9053080464248279c4a1d767de86fc8d530f0c62d452b84720a2a289c3af0cde19dc295851300d201b40378af7039e20a43ae8f8d171613ec354475d8dbe16342b946a998da14ac33b86df0c9e16c4354815f14461d262fb8a1a82bf058c0af8ef28d5317ec345c5fd16cd14ae33786770dbe186c0238045009624242bc850511ee3eac47545138e4e0eb430c861b0a560fec28983550bff1cf4486452b875e186430f852b0bfe189611c81fc8bff17fc295869b0e3e19e41458ef90c36186434d90030df21c7c3128c97194231d43628bbb0c46152c64946258c36186434d90030df2389438f8c4f18e2390c30c8bbb0c46152c62f45ff8a560eec0f2869b075a0ebc1c186e10c36187c162823d108620a42ff8fb91f220fbc0e786248c9f1c9c5b88f828c4b186c1aa800f0022241c45f88af0d5220b43ee87c7054202b40df8f1702e517fe30c861b200514ae30c861b0a271bec32b86fd0df608fc7de843c88eb31546278305182510f662a841518a510a66628cd90ac630c20f2c3ad03c31cf45984091875a19bc0488fdf1669024633780911fbe274a048c09102a2055c33b86df21ea16c45d640918cde3f7c048418984820d72048c69b01221c7a08cc0e300fa3bca07bc6190c3601b4035865681230ebc57182e721ee063c1c1869b0b6603dc61a809120fe0eec08c40f78b660ebc57182e721ee063c1c1869b01ee06b408c809120fd046637083bd161604640e740f78b660ebc57182e70c322efc30d8bc5123643dc0c783830dbe1b8434d809120fe0eec1de83bf081a102c5858abb18a6315408c82d71dd62f243258c710dee3d342ab40918c322efc30d8bc51232245438987df1d8a3ad43ab87990312062c07b80f91e2e3e245d68b5d0d16123404880950c4a16742cf81e503c214ac294874d10ca204c413875d0e92160c2ff864f087a10a42898474a1ef0eb434d81cb186a3c5c0b750f58cde3f7a879c8231eba0d92878c48f0b393eae2fb8faaa1df01ec05350ed890e148a875c6bb0e6543a62f685db16452c8659085e1164d1d8e3b18580a1cf1a5c31550e58466084a871c1d503f1402617c825b06f118fe32390090c7d2a6e28a850f153543860a48eeea1bf350c6d0819d1c593c9e3718f26a1bb19f412d825d10b143468688968a1b7155c2638554a1b30eac39050d78a5a1b9231bc6170c6d435609f8126a1a71aec79b412b828204aa868c74712c93c9e2d884a11e4d433e29a85709bcb186c6f250cd85e60de2865c83d0f7143267fe86fca18f14c437c90c5890610e2860c70d0f3f0bac37241a58f3e069285ec14d039942e6148828d03e2094c01550b786a63c2a29cc7110a7142ce5ea8bc0a16342040a181271ef615ac857c3410dc9422e09383f30251045e012801f022e42520f4c30503d13bfe22c84551dfe422a856c129210303b407586e4a01701ec76c80a72156030c26bc4910d7e18f2267c4d70cd6133a7f6c7ab0fd51e2631a82048c5b1a5c316475f8f121d7c0878203031e0a4c0614fa5890e1492281c7b70f2513f627e85029df70f341df83c515e12e2e2438b8a9df313042924ee780d60b7a717c10f0012080a712c14b039d388e16f823d047e1c023c3c23d05bd1e0623e845a8ed312547f6474f8d7a0fd4399464d8cca19cc269463d8d3a415a310c769013d15be03785228a930b7c278c06b039d13b6291843780de0b7a213c2eb068907b634d8724813b12cc261867e80b71504372404f809e37e42a48e29086e117c02d8e2308da11842348e2f1c4a389c11f8ee5006a027429184f109e613b477384d50cda3be434e863d05860b6a04ec05b1c4611a42b7405b809e37e421b803b00b6389c23184711c4a38bc11f8ee480b700ec0278df90a9238a421b845f0e9e016c11f8071008e01146ca8d3b0a9e35c406d90b70a49016e77d86210946013c6fc845f007610dc0258071046e377c1188deb03a608f4703809d19f6) (ReplayFast.packedGroup 6 0x54c6da478b81b604c43c55227a2e2213231fc18119e11146228863ea0430fb48105027875a409a912c2512319415e34d809120ad488e3498630a44300ec01c863093f70efc4fd521f892a134a90ec6170d56123c40451ab85e60f948d581611f6e0574779521b848a0b1c133521980fe02a290bcf29242b19dc372521384a20ee2794c2ef1e5148468b786e4a36305640a989c883bf15a431d810903fe0d2a0ebc02105ea077c10581d70ce6126c8d8437d87020df417683b8885b188c216520da41a38aa907c1751a0548361b78e1ca417095c1f4837ca4131acc40452078092012c32347b58cfa0a2a101c2030f6a1e3a902c9f3058e27e2901c24504cd1e2e3c5810e8c5f1a54317520185ea077a8ffc7e120fd47f60ab91faa0ef0fbc83b51fb877e09241b351f9906a18da752c3891d4947de1de903aa3eb185c3558808a3e714d437251f185ee00aa8f7c6bf093619fa8f6c07d02e547ae1068348a3d306b40e3484d80a205ca2cfc7db0b3e197442651e782ae28c23e2c29f0f8a18e28f2c1ff231d4136177904ca3c71ad4320465f8e122074411884d1eba197c1b551e19c9635140cf8da2a09b093c82651df807200d414351dd87120e1c4ac51db8bf21b3a8ecc023004e05aa133c0970d22099a0d3c0b10be6069a8ebce011b6206546c751d59a72364c0cf8e1ea3a703a48ad51d18302060c70e51cf9a82367c0cf8e48a39b3414671819f19dd472e12882ed07520dfa8e4c3a92041471e24785a0a1bb4374793837e89930e0433a8732896f12dc264867ea38b02c46a651c3891a167a88ad11500fa0a3a8e0c6650ce613328b0d16106fd37366e68dfe9e4b008c792519f87d2467a8dbcdb102f633d26e6cd6b02f236c2525d1b714962a126c1cd831b9a05d468a445180961144015515d872e45728dfc233042146f633985b0a37708dc17041278286049a8dcce9d038d46de16882c7158546d6028816ca367011c02281c494970b2c52551b1818a0b0a783cf071ef615e28d7c68704cd46b641a863aa3570bcc1f283809e8b1afc7a251a984ae0fa41c04663891a198c4048f5d103e3a7a8d3c07d01514696198829f23471f1c3e9501b849e406a8d0c141024d467e12b8f0ca33b0384093503f8d660b1c122903e83bf095410581dea33712542d64f298dc60bc479485b09e7f0bb479f81670a6a3bcc81251998b5616b429e9197894200aa8cac53b093e16a2826c1f103bd40fe247904d207d460e1cb82c7048a0992866c2512199115623e8454a1970b2412290cb04cd431e30d86e4a147186c85147ed88c21fb2000c043000115062a090c6883f012c20f518188de460a874c473230108261108208964343a4590411780ca045a825c5bf20953a8e3338ea2a31304d48c4458788e6161a8bdc13722f545ae023916aa2c717448b1515f8982457a8a6c0d1229944be068912ea25b11b4896511f826a447a887c21b221d42ee06690ba8f1308843c441e9844a07a22ddc5b70b7541ce3a190729d2b125c74a509f8206427a848c21b2121429633390a4884f0d4c21346378d5618da76ac2371da942660a09098908b04c442248438462210a412c70910493b8e11e8ee2a32701ec76c519187e643aa78ac4771e293c0601c8f00a31f1afc06082c2a31b0f9c866516f85e245ba8c5c5291da53fb63f083688b072184395457f961a2cec1e88ac080b315fc02c8582885f11b431180a71db2128c12f842f1fda07aa8c4c56301be044a88bc03f026a1d820f5c2210c46074c0f54a83818e445c541518789c2067c05c51858cd614028c1c60709c2145a8c0c22d22ff04ec3b045878276161a8beceb10a2d45ee1828100a2f313048615177856a19fa8bac6650cea0a228b9c23f05c13b3611f8ecca2e3022c044867ea2df0bbc015516d90b2059c015516b827e01c2812c711204945a630e861b0dbe15c48b3c47908ad1b4e0a281c68da31b4c3688662a2cb185c350883ca2c71a6439251618cda1c928afc70f098601f47a8807e9d3301f476c4e958146094c0464d5f9abe3a6426f8e94a2bb079c726474b82621d2a8adc141067a04928acc4bd0151455e03a915684130a741045157819a026a8aac26f0cfd002e00581eaa2a702740535151803200440a4914f890a01c28a6c079225d452e0c781c8841318d4104429188f601c2143c2870cda0a42028c0f100a1397e2538e5ea13f007c00c8011004a427a8a4c1130a0611128a3c47d08b1451629986e4a1cf07e487381fca287131c0535141848201c283ac1a920e944fe8408126a27b12f4053513b866e1b9289cc52f0b5544de008801900e107660ec82fca26b003c00b8070861b0c34372513388c6137428b47ed808610643f651319d3a093477350e386323baa03fc07f010219fa2e5c7190b9508be11790e2a25f137c05a4f0f86863c3a886c1912135275e017910c931f00bc09c846f221925c64c789d712e144b620c8635088544ae0dc8f10a253050c83a5127927624f42f88944a24b00d4038512389de13d433f482d870a0efc41644f9875e07b227bc4f709f219fa890c2a7056619fa88fc5630221081e3d78206a23b117488dc023018d4466296858b0aad00063f98f490002110288bc085054e031a048c69b01221c8288ac0a7051d444e0418ef2a14b19e4852511186a61892852c28f214a)) (q (ReplayFast.packedGroup 6 0x17b45d44b1b972e176c5c646d78dde0f247cf41678dae2c6c79081671d42404c5d085e1178d3a860b38bd917463b0c79f8a3e82cf3a845ec81671d87059493a4167926624d429a816705e63c1a0b3ca3f126624d429a870f1792179c5c38eaf02ce05a47798ec30dc93a8629a8ea102ca429c93a8bc70bca2e12750d08309363a8451e85e9178d420e8418a350bca2872841c5e90bfa2dfa823c047009615e27c2c8f111de00aa783d26324721902761c2f91d863c1a79fc5e317913c8636b907296372cc484186d78e621b5c1f68b1b16763ab67c28ea096371cc436b83ed20c91b5e36b8a0d1662179c76d8b1a8daf3b6c36b4b478e8a28f236bc7310dae3ab45a392551e4228d25a3c377111605a44448167168d3ab639886d70bf2179c7ef86730cde3cfc7568b969e7f0ddc42446d78dae26ba5a3cef310911b5e1dd86d7170a1d145bf46d791de23c450e8b7f0396178c5b686d7168e170c82383ab1e7e1672823c5e316da14d456b83990b9e48342d54f218bce177c51244c982ca132437191bc90670384823429180960a423eac6b305d20ef437a82011e3e20c441c8eb50eb21f5475988331e41468e7a791a3054540ae1c9902a8eb720b43ad9182a033123480c52d78d5a3b2a96ac345036e0d2290bc8351e3d4856247929d1f9213aa8e3c529238d484623c845890af0b9c37488568e571bb42fd872a9e3f1bc478f46c78e1e19dc25092108c831c3c90a85b08b3b1c3c29a921686631bcc19844558be6167214fc6a70fae0804363829e883b191c320841d08a93b2e1e88eb304023b2c14f52d3847607ea12dc2f904b60e02968c48d25a120fe12282c7107d4b462de859d1d4f41ec7534f1f8d563c7a967c49f08454b3603e802aa5971ac41e6872aa3e71c3c8f952c983822cfe04181c493c7278c4ca83a1167d4b1e01c803706453dfe5b88f7e93cb0b444f2522da45a19bc86052c58bae177c5bb52c38082086a81fc3cb207d46f68de8732a58314a40ac85a0a57f11f422b4f2f8c2a3cba95ec1ab1fe14aee2f38b789e5f1a3479741df8d5610fc37881dea413092490451f98bba3702406c80d0ad11c168fc881e8b0717b42c18704834f0f2c0d34fef81063fba95cc4fb256f11ec22c52b5810605aa8a0c48722812ce623f8524904314b44104b2f965e1d1c59c52b3804200940b952b1900213aa7b8c3cf1329086e10d8f709c5f1e343d98e2ea55f01d405952ad8dca01442d28172845f09cc11752ab8e7a274a954d08102494a9e240803b008a3d7a952c2791d314a8e1d681eca54333dc0c18d6ca53f0eac391425d8152469c12e837ea053095c814529d8a5217ac579529b80da073a878c1570b72176487844af8b7a12ba94cc389070e256a94bc0db13ad47be385879ea3bb0e7490d442d88da10b28d5c38b23b9461e38791eea30303448c0505781a2461a08bc05f022d2afe3859056955f19e48d54aa9955e2afc21f8aa8a52b39246bc81831a090cc617483311d654a4e396871e8d271a4c9104ec981823b2281ac2e907a640d21b5c3d306d542d606d90b486c709241b15291a52229d24f1c3890716278a948d25715b949de33e9276a4f30e2493c528f87120e144bb528d883610e2945c52f214d4a262878b60902304d440845118a22139a93ec5530aaa10d493e528788721562942c67309a94a0e0a98a2ca50338ac0c38cfa968b143c28a8b4495a31454568527f8b9e1c8a924c70b2491218624085588d5f1abc2f88860a4fb041403852778d7e49da82cc6bf20b149ee78a8556a4f3055c81d527781820afa93ac5cf227149ce53a815712ad49c60ab91c38b7a470a229c4530af11abe35785f10e5549be0db8578a4db093415f5017a02e1f7a935c13d02510e8e1d182450592099a92ad2551fbd46be1248393012e0b241b1875b235d492635f90568b3f055c514436b85d21c1c0ac865f0b3e0daa42bc36310ae1c6a3edc6650c9a135423f85228d471a8c3578b7e866308043ed87d1066146b6012816a9f234204096480da35a2032429c14102510dae7c8836a8daf1254924465d8cc2197436b88528cbf0f4c17481590cbd3c361d58f0d0cda436229cc3ab0a7149a68b88172a4cf3c041a4526587623b3a931c53520c1498631b8bc2a4bf1acc245883ca413123c904525d8cea0a328cbd195232e16a292dc5ed1445496624a8f6095ab2d6c5c0850b178d2b4e56a8ad2a3e30bd48f852578d360ebc39052558ce63ab256acadf0a162b528edc15323b5494e3988eed1fbd3cae30b86ab1e55494618886e4a08b0914163904490bb21743dc524f8a6a1c3c2b981b7242f485c756524d807200dc192519d827a4672925d24b073e0e744e8483f8c2e1ab4100883ea49729f41d08952a48b17ec5c4523da45629ec1638ab695974914565839b166542861d0838916651d2691e90a08c77080431d468b8d1617ec3a4468b8d16288a924c5d11ec121864308af2a487490c923d2470bfa17d45b95247975a17cc5c1524587160e145705243947228a42f88a1aa48311f42bb523fa1fa06fa91ec38b24770e1c53e4f478e1a1af47a3523982d2059c7794ee98e1a1af4774523787e61cc291ac3e70e6148ce34c90d8a4630e141c4896e8d9f054c3675213a4260e02264c3ed02ca1322917c49109a148b61f98732a4570b441658a44a453) (ReplayFast.packedGroup 6 0x189662f85510c4a441c634462581c6317c33786770dbe16cc2d48625023201f40258fb1208e44f40b984fb0eea3cdc47388e90bda03da312cc5f2092153c30d86251e2a4b94272910718c1189623f854f007a02b401d866f0cee1b7c33c86670c3614140258f190aba15cc09e90f900e208647ed8c6717c6180401680cd030e315c871831d18aa04ec3b1847318e23b343128c53051648e415f8c51052e2912972c6770dbe16cc2d4916925ca4b9e337861b0c3e2d9c3278b7d16e617bc07b8a1b0e661d3c1f981ad1546085c57a820118a14b96300910718cd412633b86df0b6616a462f854f015a19bc333861b0a02134c78a87751de618043018cc89de72d0c2de8b728eeb13842728cbe81331dd404c49c7808a41224d0c0e11de516ee2dd89a10b7216f45ad49a18b7627442da89a09333130405545c1938e17044cc4b538b8617145a94b8f971226d42e28b8ea5c71b7c2a952dd89824b3605580910ba9465e0229196a423186c30e92109eef29bc04b8b4a9947187c30e80352599324e11882ab1e59317e62f92dd19463ddc64992dd082a328a970c28b07614b7e157912aa5bb389462f52db8e6603da7bbc34d1eee1bea8f3c73f01ed3dde11f81cf00da019402f8f76a36309e416e509384fe464a75ec07b01491ca6399872901ed2a261e48a888c4b19bc33c8ebd0c4a32b27e6c04500920b0a3aec3c7077a284207bc0f71f9a1d7421e4fcd81ee2eca5e5c61b0c3e08c4109486397960124337867907d2218c5e5c6e117951fbe6108191180502f633c866f1f9a1b7c370861b0c3e18743f7831d057e0af41fd80bd037606e48495197806e187c30e808301c600aa8c2c36f076944468d891e712893e560d981ca9d7b186c30f8c33846a084a611c2350df518d66118c330c6a309a484cc5512123142435c54d0df92146036806f06b903de655885110d6214407b8ebc9e0f3c1c63049198c32187448c4f0798a218d46384ca1828e3c1a641c61b0c3e43925e5c1612351214630c861f179608e442881fa97a308f41704bcb979618645e880f719412f2e5e5823d0e86461404882e09797214407b8bcb0c32320c5e88ca19c4a1f5a641c74705a229fa5e5c619194244448cb4851812232aa3ebc34518e11d662098c5282c305740b08ef281ef186c3eb824117922f2c07b87590c3e084c337867910a229fc17082d1057e20e462948518fae21425e5c0f70fae1d6430d861f0482084c3378679057a0b84428c091105341cc5e547d78eb21bdc30d80f70c3e0904109861910521f5c76b92dc8faf19bc33c82c30dbe1b848c78bcd21da32140d586410ae21f5a41cc1b31dad20a63ac86f70c3619dc36f86e10c32400c5c58c851dae3d1496d81ad0c821f5e7bf8ccf0c2633623acc7590c3603dc30f824104261f5c41447598c3603dc30f8241042619241dd83f90eb21f5e71286f70c32186c96e475981ee199c30d8bc515762c2c42886ad0fae080486c88391796274c3ac83a11f2a320c1d48a7ea5b71bdc30c861b25b64b76642848720054b6e36f81b10ae520a65e28abb16160f1441452d98e8a24e2655d073230931ee1208f7690a32b8c5e28abb10a22c2a63ccc7b17ca129c63c4ca9a1b610e25f8cbf11952129c65552bf8dbe155a91ccbe318a609846275213989e31541808c569f5b3eb4609519984623cb27edc1a9038d1b9e3738fda98eb08941148c7488ab123c22a511198ea188c64950f5897a10e2852c61b0c3a15b422c4c81827e071a244c6e10c36187c1a3884321510d1687a8c4e81ef12243a380f70c320d148888353048212245df8ae30e864614048919905c20b440f38c74868b03dc24486190c360d145df8bc50c961d0c8c2809106a644448cc8ae303ce32021a2c747091103de37086fb01ee0d1437e4cad846a3cb263bc6df0dc21b640d881ad1fb12f3630d861d257d2ece30d861924261bea42dc5d717651f3662b8c55081e314a3ccc23703f518961a182c0891312243e689330f322cf455782ff0912189442d809120e62f6242dc61917a22a140f381cb189d12264998799167a2abc37d80f70dfa12240e38bcc8f331e6437d87990dc203dc42d834589122f3454781c7068a06c41a4485b8dfa1e663cc87cd86a62b9a3ccc7cd18ee0b141a692390c322f441848a8501222f644f08799195a17145e4479993c218645e8809117b21a2417f90a5011e1bac91c85b30e36216c3cc92d902a2062a96cc9e1247219dc36f8c3d02ae16c45db47cd98ee0b141a6923906be18645e8835315ce4b64184c2e70dd6091c0f382650f9a0c22931c4810aa931de63b835f06a60ec41af9262a5b32a14931c091076931de1a98c76a4730e1c1c5923898ef18645e886790cce18945738289070a31dc5425239950a02445ec52138dfa1224581511381d2444a547c6190c3608d45478656a37b121429151998e8e29fa3e1ce450c2638fa3ddc7bb0f85465e5e88747177d46165e5874717b10dee909837aa14f19948c2508387ca1cc27cfc52d20c13cfe16382d111693c862c586f89e0f0c641ae4e9782de05ac2978021232d358674d8d6109be3a5a763c535208d3a8635d84910a092afe35a9206906f3d149088ec89063392c31a8e3a883b1ae4106841d157d206e8ca8ec72331203e2948831106e206c407929d0c1e159a58dcb1b0bc2)))) (q (q (ReplayFast.packedGroup 6 0x78c633854f18261d2c610820918aa04dc11687608413082419f8c82841331c4233843b1e0e3144223829d0aba426462d41e388ce1ecc01e86df0af643a42aa8c5521fe313c113911718420384419915b06520cfc62d820918a1017602c85070cee10ec33780ad09fe01740f18c5f18d2152c64289a883c7017433b843b0cde02b428384ff00b2317c0f1853700d610ec33786770dbe16a466e89a70f4e26942bc89a90392176c0d892da8f4f19dc36f85a9134e33743378b6f0bda17bc07b893b03621cca0f1cc5f00b2017433b843b0cde02b428384ff03c61fa42a586df0ae241d43d347e98c3626b430c89ab0cee199c30e84d30872120c3be8ce083c719dc21d866f015a141c27f8c5f10e200ec3338fd50fd2078c269880283c7317c21d86770cde02b428384ff10e200ec7ea87e90dbe1b8440a80d901a200f42a581e3188e19042b88cd9134e26940cc85ed127603dc63b873283c7317c2a5894f0c3226ac21d86df0c3e15c44d2855f183a263c10c81e303f631fa3f4c43b0dbe153c07087e8902b19dc33784ff012226c433787391541017602c805c90071b7c30c861d24c610e202ec5b30cee10ec33780ad0a0e13fc62f86190cce186c30e89ab135a01742698439132e120c2548bff0efb192c4d7405d8b6619dc21d866f015a141c27f86df0efa16bc4d389a90b6616dc02e477d8cee10ec33780ad09fe3a64048877d13611fa62ba87a7885226923bec5b30cee1b7c2d489a70b6e26a214cc71918ad03e611a82be80e701ac0e3405d8cce1c7c4d8405998be19dc36f829900b230d4039862518c614dc63485af02f2304c2a7805d0946180c63080f918d9180e056860c80bb189463180ad0cde19dc30c861d087211dc05584ff18c2024402e45378a96154447486f880e730d45f18fad02fa154463440598532317c02c80730aa2317c05680730efa14dc3f48677123219bc27f87a718be24642a5880302ea2fe45fb860317f9200e62f89190a96305c60e8c190c07137c30147e98efa152c36f85708f4f2fd40ba8c148efb2464306c66f0cee186c21a453798be01cc48c8c43015a310426f85368c07157c3038b668a6f310433b8c5f123219bc27f8c430a96311c36f85370ae24b9462645378c0e313202ec4df00b901ce7de86df220e1552035c03b0dbe186430e806d00d6017c0a680730871047e2dc8b8e822f19e433b808d00761b7c37086d90c36187c0258f191faa045c0e4811f0a6e153c7ec4117829a045a02cc0ad18be19bc33b861b0c4a016421ac5011e29016614c805880e749f436f84350aaa051489b810680bb01745a485bf168101762de85c716ed016633b8c5f0c4a19bc05684ff15521b7c37086410c1a01742a785510ae201cc3d384a30fd21df40cc914d0eee205402c8cd70b2e180c5b940598abe181c02c47e9997e330466186071de51e9e36f85710dc2190433b866f015a13fc3d38cbf1982307c75891808f4f03e43beccc9199a157c2cb8b6481f30664068914d0efa1fa48c091330c06335a039c6df0ae219dc33780ad09fe311c6208c431892157c3018b6680bb317c30686770c4a19bc05684ff155200f430c861d162e306c240814d0872128c6138c411886304462480d10c06118c0c28517187a201440187e90f4e1dcc02e914b225d01760178073000a3b64052825f04fe30ec61c8223105603e402e4c278332309c6618ccd01a245343be87e90c1644ca613c19902f2305c60a80d10c06118c8be914c98371b7c2aa4b178dc21b7c3208c5f0cde152c2638571015602447ef8c1b01ed183637086df0c8231343068c1d02f2337426392cc8c1b31346628625199e118c06886e10dbe190433b866f015a13fc554854f0aa215c466c8cdd0c1a307c3be87e90a2e128c58b4c1f81a2426c886818f233a307a58bccdd199e33643068ef29553189430d84d91e2a1dd2312c6190c3a11fc87a4299815a317c33786770c3618948248c2700fa44f42808f150eea309c79b86df0c36317c3378677015a01f489e85011e2a15e48a185a91d32024401d8b17085205345b78299185a2a867ef80f685333cdc36f85791d32024460e8cc5030a32c495291e9193e02b433786790c3632ec1608299155216fc5504c2d8c36317c78a86df0af219dc2d48c1b8e723d9a5b7ccdd198615946174b178cde19dc05685010dbe16a44738b6516de16fc60d8cdd199a30bc0cf8845142e1e3c0d681610ef21ccc65b8b1720ae0f6407b4c27815a317c33786770dbe186c61385a90aaa05340e48fdb035a1ccc61692e70a0a162c78c52e781ee1b7c30d8f150af22dc47becf7d0c9d30b660e8cdd03062ff2613c0ad18be19bc33b861b1232140478a8c270eeb1dd466784df1989309e62f854b0c363c5436f857120ea10a45b3866f1fbe03dc39d8b6c885310a4616855f0ac2309a616ccc10aca30b283ac13f20e9412631280ad18be19bc33b86df0c3631b460984bd0a02318c78a84e118c241242a58c67190a15c4972c55f16cd450e03e9142a093186c78a8c13097a318c63686770dbe16a463481830c0641245f14f37808e3cda824c6df25ce23ac2bc8f3781d2328a25ec6190c3a11fc48c843918d212f40c18be29953017c0e340ff805e186430f87830ec203fc10c822305fe07f462748e98dbe186430e848319511896312910718d9) (q (ReplayFast.packedGroup 6 0x10ec5f1866f0dbe1b840c780fb00d62f6c0d981ab00e71ccc320807301ed07a602c8425257d078e5ef81e300b210645ef81e917ee03445ed919717c2037c5fe84dd032a03ea0f4c1e917b6033c5f58bfd021e2ffc5ed843b0cde19dc36f86190c3613942bc850516d22dac3258b6c83d32f8c0a28059083210ec5ef866f0dbe1b848cb8be101be07a407d8bfd0af2190403981c901ee06cc39941e9a32e2f840ca8bfc83c715945fe40a1847e00d436f861b0c3a0abc05091471dca05242b941a980a60154197875e81f7014c02b80fa822313cc088415b8dbe1562088c61b0c3a459a087c487041103ee07d811081ff106422040fd8406043a07dc78f0fe6110206cc047134102e623785171ed21602050c66f0cee13ec87e409f8dc2186c30f821104260adc1a3407781be204202ecc5b189e324c62881d301b201ec60986df0cf21b8461080f306960cbc952875f18ae0c941bc877f0f460c1c88780fb07262b1202cc05918be1b7c30c861d104e300c022805d08fe2464312843918d22f8c25180b918e2027c050825f01fe319c2aa860f232e43fc61a8c5502fa01dc07e858681ff028401d86790cce14ac37d40a18c32187c0fd82390df5027e02e80b908fe1894627815b0a9e304c25e809f01fe48e204fc54f1826186430e843909462f8c01d81a90f0a1db43d480a1013e034c0028c5303d24a9c62a41a99826011433c86670c361d2c8bd8c2118aa42940a1852b1de23c1c4aa415b80ba02e437c40fd8c42204a05cc62517c6186430e847f0872128c48c8c690dbe082462980d3017203f463385550c1e465c61a817d22121dc43f185c9022f165c636410184823c0a07ec62508fe082405c8be318a6034c30c861d0872128c2a786f71826315425e813701421dac3c1810105fe3e3423a40b98c32187c12f92d324710176022803b0cee1864333861b0c3e187463180b901fa120c02e84390b16164c37b854f0a963c6462a8c1309a6318477b813700f6010c038802b1606086406c8c5301ae275a07ec0b918c6011401d86770cce187c30e8c710df21b142a784810a96304c4018c6909a6184403d802b01b203f462980ffa54e1bea07ec4a318c631c4238861b01ae1464402878301fa1d2c0978137184201c462a90a504663c1c4ed40b998c6011401d86770cce187c30e80b918e21be423886c50a9e152c609880318d2134c0bc81850946184403d8c3518ae00ac88992a501b23084629813101ae00fc07f8fdc8173318c33b86190cce186c30e8483087201742a7854b0b161bdc6098c6909a63c6462a802f02f206148c98c611dee04dc61a8c5704be010c76e92a5151e313c23a8c5318a2035c10d405d8c32120c30d90030df9016662f805900ba186c62f84d91e2a1dd462f9107123202e207cc131216902e636f8fbd0aa902de26c85e5248501ce26c85e50c9d01ae5fa84e517f9017630d84d91e2a31842728c6c80b3016462f805d00d631840398602813719bc33b850080e7186430e8c6108ee10e4251804b007624643128c6917c631b48ab90bb0332067c0d18771031e30d46108c5b0fc603a474b90a506de319c62b86010b9501ae62f86190c3a01ac23f89190c4a10e4251807301722fd2039c61b1e2a3c643128919015a01cc08b81a90b163eaa035c0ad18be19bc33b861b086a19dc33780ad09fe317c0358483007621c404d8c7b1f82317c4388f4c813702b43378679047e08d464a8c87057e0a5c4af406b815a19bc33b860d09fe331c30c861b01f1017602c80ad18be19bc33b86190c3610ec02e809b00d602dc27f8cd301f326b43be89aa816f186430e847f123210e425180b7017314dc85d40b78c4a00f40568bff08ce02e45f580cf045602dc07c813f1fb503e63128bdf01f22f74098929681f318945ef843b0cde19dc2a78bf91f56158c28289a4816f033c23f862500762f8405b8bdf032244343bb87830f1a0cfa05bcbe100f208ac0678467007a02b4023916b027e3f5406c80e117ba275c09b8bef1de208e45f38be5052e074c05b87890f5e1dea05cc62508fe02b401d80b917c201e407c815b00a602d43bb87830f1a0cfc5ef80471faa21040708bef026e2f720adc62512322fec0f1829323322f9c14e8bf318622f8407c807917be2ff42cb856502b502e6312843b0cde19dc36f80b903522f7c2bc850517fa15944d241e38c4a02b401d8be101f201e405d87770f061e3419f8bdf008e3f5406c80e101fa2f7207cc19917f902e648c807280d710ec24180b9019a033c035862504122faa05cc6190c3a120c21c84a3087603e43b5877722ae01ac48c862504122fac0f180b90a6f063c03941e385260a5c6568be680d7186430e8483087202b4337867700d503e630c861d090610e4251843b007a02b433786770a6e063c85d81e300d713fc5fb84c700d621c4892823f046a03e464b82971911078e31281e2867f1d2c06f8bdd223e0cfa29bced71f8207320f1c7830c32120c30d86572006086411d8bef17ca00c48bd81e317ba0cfe2a78bf881f3186430e8483087219bc33b867909fe2fdc263887100d6257c07c91248413186430d8b0283c711948bf409b8c32186c30e8c6308fe2464312843917c6128c0168075019a026c85d876b0ece063c3b980b70526078c6568c51052e2c0c62941e38f061f9401e8c7108ce) (ReplayFast.packedGroup 6 0x243219fc699006a00ec24a85d109a90bee01f8ff684cb14bc01b803b04c90b667f3829d922e1d1c49942998c2a3de2132c5cf0ab108d634086890d064884490422b9aea34040ba8dbc843706640c88da08433350c0ca8d2c8427376c1838e0484131b8c2ac420787164a3a102d0f30b35080e6bb920f1b7d06f634e828a83530eac7d4409985d64b1a03ac075019a0264957415d8c2a20f43dc826482b71a54910411785d647ca088c049008a19f433982c28017188c005842c81f711dc94640bb80de112c10840af82ba0bec8d440a188f213cc88d845680f30f3c1e08a9880e73bb47ef83fa80bb150c372405380a63a3c26f8e8c80a713942708e8a801300244138c20809b016421292e2801b03ec02c4009801a002402c84250dbe3ef42ab400da20e00260048059084a19dc36f86790dc21864333861f0176017461a80df001a318c06880d71806314c022807b192601ac87791931daa3af462880f3099a097c6278c5706fe01cc2a68c67009a08f4781842f18e2028423e8c5b069631842ba8361065e158c574404d98ae12249098909158a0e544b5400d80ba30d406f80bb00121b7c370800d0032007c0798ed9015e01e42438101001202ec02e8c3501be003436f86e101e6007c76c8713009a314c0678c03015e313c00c8079022e31440e980590222318420c80a70946014c02b805512121d7c3f3842a80f3016421287d700f1045e24382351e06027a057c01f220a31a413f829880f3002436f8677003e44142d78c69186a186403c85c50b7e2e9203ccc690c32045c4e1404d803e44146348c3500b2109433c86e10c32187c76a810f014a1f5c62b837f02fe040c4b8400d986a002401a8059084a186430f806b18061fbc067807918a63b540878c4f0fae0134006804b242211e47d581bf1ebe12244848a02809b187c30c8ed500b2109408787d7186a01ac3f780350cde186c30e804917964664421802b07c606f45058941072a055c62b8a2b04f2457c055400d80b2318420c8c71009a01540198c511e0e074c006874d0f6e1ec489680af040901760048059084a186430d861f00ba318c0ad8ca300d601240258c03019e314c76a810f0fae3c1c48f415b80b2002402e8c6322f2038c07d411380b245e407dc42502b50176004805300aa186430f805c8177002402980550c32187c05d80fb18c6017606880d71806314c03591971daa4b7c02e40fb801202ec74c809100b2109436f917901f6038c2ac40fb8c36328c03580630092012c4968c031e0e033c1048c528177002402c84250c32199c30f80bb01f601ac60180cf18a63b5408787d70226024405584c10e3d044e61a87ef0c3206fc51d40fb8dbe19dc00480bb003e1b8407991050b5e31a476c8091003230d402c84250c32154c0819151022603ec13f90ff1e26315c1a4890902fe261a07dc009014e128c76c80df00a6015c02a8059084a313c07d827918a6033c601811118c2106421587e70fae1bdc11a890918a2074c3af41138c32045c5d840fb890a00d433c885518ae043c7af817f18e2484c43240bb986a002402c86df0cf21b8430c861f18c6034406b8c0318a601ec649806b23263b5475e8c5101e602446278c5706fe10bc63880a118b60d2c197836115dd01ce6278c9318a2074c37082ff063e424411e87a30352316c15782de80d700d430f861d138d002603580d30176044c7d592110012325461280d31932158c02c8419019a3024629866f0dbe1b840f49197028a30ec0e480df031e06cc07d8073193d002608980bb1f56484403580cd00b2109430c861b021e080c0048329179638946108c0318ce31c46288f0718c20cbc2b18c5b173a0abc1a2912b21fe3eb44dc4009840601ac06680091926389460140098406044c08780bb1f564844029805700aa01641098e2518ce31447838c610832158c22291490fee002410342138406044c08780bb1f56484403580cd0dc2186c6108c010c6a20e41a5842915fd080e08980bb021e1bfa089c0bb00d6034c06680d500b2109436f8c631852302c64b8c931912080c6528489065a044c0a2855682273324614866f0dbe19e437081cd036606ac66785730e66044c6594203992632246648c290cde1b7c33c86e1029620e40e68cb3069606ac1978ccf0ae61ccc089c3810ac22ba41e180f6817702ec03580d51f7a318a05dcfbd090a01ac06980cd00b2109430c861b1806314c0228111021e324c78386fb1ebe00e43eb891c80d7044c0c7806b17ea012c5ef8be300b219bc33b86df0c36187c30e82130aba15cc101847b17ba115c42284d90f221e3c3d5877904362f6c28080cf17d6043c5ff821918ee06b4421806700722f845f38be500f207ac05d825f05260b6210ccbfd0cde086210dcbfd17c619bc0d982198e522fca109cbfd0cde19dc37086d90c361874908845d083e2fdc2808f4500de11ec0d98f2d17f22fcc5f391030ac2181c1978afc8407441c5f1411380d62fd45f186df0226078e85e857282271b8436c861b1e7a107a035cbdf00b21b7c21d841903c62f7406d8bfd0aca15e4035820302262f6c0cf84e501f5044e2b2805908322f8c02980571e223fc426c80fb088206843db8bf30f260adc0898be7065a3b5c5f7420380d6159402c84190dbe1b845f08641032a03ec51185d9144101ae2b280590832))) (q (q (ReplayFast.packedGroup 6 0x1c87d40b5874202d221ac395206910be0ff80c2857f011402584fd057d107e39f891087533c2402e433f8a5a162c2aa42bf80c20ea448d888f11ea0cfc4728509083e24e449a871f0d360b8402480450cca19b434d82bf114e22f416491c4883f0ea47b9433f8752246c19f84950b5a4b6400c80170d32458c20f921e87531cfc1d4442b9a0638fc2538e34883f4a9476e816b1e463b621d4c8eb110e17f402f81c906890e962b18d5e86f336ac26f8dac868b012c0228e411a86137c71d433f80be072419f873f0e7a244219fc91b120223d42ec833f0c22390219fc04b008a358216cc83b1f92213a14ec2eb21ad099626c80b7248617645184235801e450205ac39b073e2522003c7790fe602d40038440839b13cc06241a98156029c13e807e82b714b47c940c381821afc1f48f62817f17dc2fe8a208133122c35284e680d3147c23f855a80cf08348c7841c804f008c013817280cb11ac21540538d3a094c051828a807728e450083d5141100e60db91d2806f096405f808c806b14542858b18802b003c0388f5f047e1bea009d2790fc2470a008c00f008e3e2a007c2d9074a014c7cd803504ca3b6c808803b046a00dc3818011001e004c00a824907160efc01c82cb11963e1449384e31d6500e601d838b04ca0a7429b403784ca00ec029839f058e1d0c01a8f9b11961334225403580761d0c46b803b068a3dd4029803700723b041d4803505b2019479f889080cb00d4029803700723b041d482cb058e228201acf351db6014c032803700723b040e382d907523e5c01a8011001e02640328053006e00e476081c7001e0b6406183a91f2e019c034886910ce21bc0588d36813333d46b58c530a2e060c812816d0b4a37fa01dc05301320d1416c8037006a00e449b88b902b6238401d81a91d820ea4451887b0d220914163809723ba2fa45f687b924be23cc869809902b6238402981a9006e00e476083a9114621ec04b82d911720b1c01d8065006a071c67a41a98132236401d8035007206a41c18387050e228a0d4c099068a24dc46c81cd119e0cfc16c88b9099a06a219fc09905b222e4165892e839b3e6c029403b80a60cfc04c803b03ee073219fc2d91f2d056e04c815b039b24bc04c82d911720b2c16c806705be02640298f9b068a24dc491806700d2073432b86b501320d147ef8936839b0264467806705b2004c10788b9068a24dc8f1892b0c960804728405381320b6400780130072019c19f81cd018e099402982df06f2192420f88b9125e23cc4708435085e0b2c49188a30c96079c3ad892b1a8e23648f180b1041e420c446441f80a6107c3a188de883f10bc20f87431141107e3a1842f06f2192421a82d900ce0b7c19f80990072248479f83b922b90de6029833f083e15d446f842f11421ef41bc4575883e014c19f80990e86238421788a30f7a056c491442f85b2019c16f8099085e0ed48ef44ff8cca1cca25ec5eb2095014e0e6805311de02643a188f280a7014c20fc2d9074b22d404c82d90e8622e2029c099083e014c45087431145014e16c8067083e0b6c03481cd0946147c132800f018e005401d82452022115c02983a5097a0b1c73684e51cd512f601a803919ce35241308d4c874b1a44245833f0132142c252892f124e1c0c37483a51e561c6a20fc265053b3f7c332841e84cb0d1414e41cd868a3b6c14e41a9a02224aa04cc2d900ce0b7c04c82d9006a00e401d8069039a3cfc25e915d04ca0cfc0d4872111ae1a641c3852511be343472f8e5c84cb00e404c81cd05b23cfc25e915d04ca1d1c45787210cca1a6439988dd077622fc92681a905c623548d78872897b1a4c032806700d2240c3a38920867f22fc3a388c0839b026401a8039050e228404c803500720a1c3a3889c8133026403281cd039e0b641d78f97075600d4008800f1152225c43682c70a2e33d40b98097067e234204cc26520220264349806700d2195a04cc1cd05b20e0c13280991f361bec1a684bd119622d44938331877a0cc225ec1cd04ca0b641d78f97013201940e7869309fe12f445888b30c96380a25ec1cd04ca026425e8747120d12f60e683af097a0e0c7cd86a709fe3b2c3a388c88a6f0b644488895099a227a27fc2d91e7e0b2c448409985b2004c033872f23c6083c19d8098883f0b6401a803900ce19d420f44dd8e3e1a6c1d844cd84924b5a0e6c26520220734132869300ce01a426683e70cae3ee2266c73104c9073613282d9006a00e403384cd039a0fcc26e41cd80ca073400782d9018600440b584ff0a6e21cc3a388768a6f0b6429b88af05b214dc3a388b48a6f0b6403382df0a2e00dc01a8fb504ca02c41658edb11dd145e01b80351e3513fe44287471111137639982df0cca19d497044cd80ce3ee434980690cae404413244bd85b20924123889084cb0d1448b82d9117600dc01d82651f12446447f88e311fa20ec40f87bf097a230c92b81a9114a236c43e9299243512f61a2826511fe3e244718917007600dc88c88fd1076208c7ae881f0f7e1a4c49282d9117620b48c188db20f22292029c0531aae356426e8d5489130c2c7dc44758e0e198a225d011124d0576346815c888b169c0b94435807200ec317442f85b200d401c80670d3a094420fc2df05150de6490815b11bd0d1639f85fe85b30b6439e82d90e7e) (ReplayFast.packedGroup 6 0xf7c54943d987aa0f6454548bf99a219ec3388501024b04942ec85e50f0b1c34385870f0f090496668870f0e16049445ec7371f7d0496062870f0e1a1c445bc8b1f024a1dac62241258e1a2bec3888b1f035a0ef465a40c599a21c3c38686db101e078c668870f0e1a203c33d8671027e049400f80e9188a22f406284fb0adb15b43048cca917b3344387870d0cf619c42808c0d016e066445dc265143d22e6632860b18dd22d6189805c916734040bd8dbc808334146e0817b1c3d00f6020803d1a6908b6110822d1bcd22c66f9821f1c21214e19e88528a07383c10f8df0836306c486a44478ac6447c2818446841f0aac118820e915f059c58d48a99a7236d40c88d92914f2e4c4b68387129121de0bb817b19d10a5e7d18d6e80070a5c001421b90ee370210cc8a704360862453cd311b1a067c6e048a396fa2c64551833115e922864b287d51301204e6728d2902ea34ca3f6c353140900be01780d102ea37246e28dcb094e087c3f648059a1635f40ba8dc6800f139400347718e9e25444028955129625343ea89468e9b225c3a688151026206c124899f133a0b2c96b430da4ae273c80988a3061a22841758770914b1cfc4e447718e1226144ab8943138a20bc12383870fba1cfc4f08edb0e9e26bc4b4848f058e3cbc96b89d50ee2276a451c2eb05da063c39f925313c1201676d894e8623176c4da430d8dba1b84371830d0622495c767880491430bb44c6889f8e8e264244ec4310055198610085f9087e19823a6c97b130226144be897f1306143c3a6489792c625944ae895f12c20b644b3489582e64b3c0154891861e3baa3ecc5291ffe4a723e9c4930fb11a5e30c86970cfd198605886b31e9e468c3e986612561138e02284e2800f0334003407788de01da447c139027635b2446c08301120b0228cd19d0a3220ca444c045029e08d2443c0e9234122161e08f5702b247fa17ec02105f921f6528810d14dd21ee71884ab19fd21de3058dba90e7055c5064871a2222842422c72710d22114539486f936e17b44e0486d955a17b4558486990d2176c2f08a6c90d329dc2eb8a7087b714541ed4867964a175c596486582ea35c2427c051109d167e431893f0b3e2822431c863131a0554593486382a605644e04841901e210451c8b9b0bde2eb2430cced1a2e0c1468442fd803e0bf242cc54d2191215e02886e5109f403c0b946a58d4e1a943508aa4909706046bc48458bda29ba421d11901f6056a420c841248a28a2420c5f524b520f689385f50bfa269a41cccfb1c2606046b8482b956e142c551481b8a2a14244d74815939e266c28589a8900b0bbc96986fa87b7142c534403b80760f6c40247a984c6188c3d44813806a2c545984035806a2c4c2878b10902327ac52a8155129920164028b0a901f203c2f485e30bba2e42407c80f1462175c513480f8bc2176c510480587a62cd2401d2410df11ffe33686651f991fde3fb8b3516160f4455d47f78fee2a541ef8aec8fef0f641ea8a8c8fe738643058e1e8fdf14a410247e9891a462a3f3ca5d14c618dc52f468b8d1617a42f285e1142d1f8e5b887e2816f02dc2ed85e914311f9689a913702e51f8e7be8f7f17591f6e15a8fd10cfd1f2617683ab22c11f062138f011f311ede29a8ede8f671bd4100843f101e3c7a3d8c3530df51ea63d48a788d8f127c36347a98e8e2a022a9c6e50aa6109402c47a7878e0b943838529021a212c3e790708c771ab431d479391ca24d428a891a8f23060467b478d841e08cc611478b80da149211dc23b04820c8a3c2c74517711e0e2ff820b231d0476106811c8eff21842aa41f9862e07e23bec31921f11dee002831f05de083a3bcc26f00fe454a368c02d01a63d22323c03f231211947fa4519853a43e2227c6cb01ae1462161c2d1058e2a7a07ec245091a477434887c10da10016175831e8007087471787770166000c00280fc823b1adc323844f01820fbc161825904aa1a4c015811d20ed1dce24685bd0b311dc632a87c88edb055c815476b82ae26ca3b3c74717451d8641d81571fd91d7e71c817f1c2d1d762fb84228d5f01f40b543c987921aba3adc32d0f151d36378843f0d5617ac24785290ffe139a05ec5bb0a2e2eaa007c00f0179036600780d88e97003c4314161801e05822cec00f0b391b1e00786c68523003c1484729801e3a5a38dc00f10351c4e007927c88a3003c22846e9801e4372349c00f23e114e600785388d1b003c9274689801e2aba340c00f1e5119f6007916e8cc7003c8b6464f801e3b320afc00f02bd14ae007852a8c6b003c85c462f801e407a312c00f1e4d188600790a28c1b003c84a4603801e3a8a210c00f08410d5600783548bff003c7984493801e124a2fbc00f1e71174600788588b97003c77845c9801e3b92015c00f005501c600780708b5f1c44387816e8b531ac42ba45978dbe1b6c7c844e3801e453a113c6a709c5002e113800a8b0f17ac90a43918722215a2c1c031258515d637685828a6f1c1c90440998a1602621c6c71120510c261c683088a2f16e45a940b78e4e02da230c3c90eb903fe23080fe806f127401b44c987da1322288c52d208d138e34390ca89bf19cc3ed448b8e0e40fa23fc6a50a21069e0aa81a6889700cc3f64441877a49e2117c31d045d036e13a8e98800f067c09880db0aca)) (q (ReplayFast.packedGroup 6 0xbc05682a10a2d0cb64a5870d1fbe19bc409853f0dca19cc2d8854b0b22199439890110baa1c841b683b124a60cdc37d832d04e618c4581432d9fbe19bc41388771db61484229832d0d96475a4a5c73107da1c347ef866f102614fc372923705fa164c8568edb104e0852409cfdf0cca44e438f8fbd102623924a3c7311fbe19944a349499dfa01c24a3c3ed0e3e0ed47de892a928340940b7493986ee05ba49bc4a9094a33f2499c03504920a42192c67d064924be1bb86ae91df19d4332828b11de076217cc2f9005519861ee8660925b0244028492b91aa23920c8c6c50321249e0c281791b690e7e8d5894d073e264a492c7431571248e34e82710cfd248634e828c923f1994942491d97260e7452648e58e8e23920c8cd451b8606446d14919882237d2486c01500c20b7a47fc8ff1219230601a88bd0d960e3c4604917855e3f8a486c8e319fe061c70c48ff8d96241a471c8e31c39225e29088fe83c7086433840bd817a078a409c0bd0405201618c86fa88a7172c6fd86f708a51f9e13c80aa89131b9424486fa8ea708641964453882a3822184c291006a22f446f82cb0612114a3a6c74d0ea50a863528291006a0d8c3ee87c70d960a821edc3db0fcd1e166cd8d3d032236ea3a6c0bd0e9a149471f47718e8e24fa3a9c67103c63eca3a6c6cb1b9900be3c285210e9e00bc28bc5170ea500be14082dd0af61d3414882cb1026201467a802f1ad51d4e3a782dd0a42063c44b875305921dc22e5ce430b9524266cf819d1a81241e6fb8cf5030e37fa481cdf719ea06046b540038266000a480c1b72251085610a81be91ff116c41548fd892e023244ec2ed04b91dae0bf818719e117067e785b08b770e841ce8a5a8a2f36ec67f81750ed511c605a8959072e25da233c493113a11c2211c36f076d078e2dd85c11381001e16e8423000e119c52481e30cfa02d205ec517017a171c2df8b4e917f05dc6df467b81c249aa193c321064e1b84141432d8cf622fc2858a1a80070cb400148db9bfe38742078e0c85530aa416f4043808600fc6cc4129828604a23e5c27b0f9521de0a188da8c7f35cc0c08cfe852f0a5c43b863f1ac923d61c483a1141d23ce1cd899291df199433a866f24a20a2a474c05d0626233a472c74313a1238e681817b1b7d232e6348c5702fe30d2181cdff119635aa003c3031cda36046a68d111cd6001c6d2428f8cce19e414748e18a5e46543b49286916b22d47fc48df968a2dec5a2850b16ad237600b816a91b71c3489f48d98cd640f246bc66524b9235646a88d719d2061c6bb48d7830a474468148d599f247446b7447b9c4235ec0c08d0688b7205440d850f132d0a0623d845a84db09b414048d182ea33fa467c1491ff1232e0c18cf4919338042048e2c918711844ff83c3140d23067268e57060a35fa3dacb090a1e2be2141c28322a91d7633587b488cf361473c8e7f1b4e39f46a88d1908ce001a238c75d005507760ee82168427084c6b48d6d060235ba18ad0e7062a11c23c2c7851ac604cc6b648bf8cf6285245ecad30a1e2b4245dc56f05c122e66fc8e010342363a32ac6551a7922c642388932322442a449c07b042a42aa433c2cb13c920ae6fd8e09081e386222cc4fd093211623b5cd730a9a38fa181c3030ed511c630f86e4860711a42388e688427084c18183051bb90dae294836a81f3158c07c4785826e04c46c8422d845a22c23a9c7531b011dae737846d1ccd1d6e776917707ed1d4e72c8da50eb6393a11bc237047a0c9a39bcd37019a33d233dc5150a1e284a338c7470cd31d0c51b46559b36067c720462b808a01c22e5cdfb0d8a380a2e4c237047a0c8a2bcc747166515b63a387431225120e16882cb1485115e241841b01f6195422b447785962902229c3db14c2143c52e444988263f4a1efc73d19550f66524874124550a4654d882b1539079602481e48467033c0698ce2842b1d3c06341e58cfa00ac0ea8324827304e40988d9c83c70b441658892825303a4094413f9df207942428556817702ec45c41258bc2175c4e440bb8176182c05d86131f7a336a062c6db027e05342b940bb8e1e1c2c66880c5017617842ed8215024a048c0f1421599a21c3c386867b0ce21c4442087e316423d142808aab03663e3a092ccd10176031438786db0cf619c438585790ae6049428088bc824b11ec0a6870f0dba1c2c09281e38e6e3f2a092c1b30ea6172c79940bb818a3344387870d0dba19ec33887110176219c59685dd0bb2284458f812309f6049422483d88177334438680bb196a04940f18215035a31143c285d90ed5078e387870d06550496668870f0e1a19ec33884fb0a0206cc407856d0db6078a05dc0c50e1a1b7433d86710cd20eec09284fb0a020f7c7a281af068e0d2c0a582330b960a442e480bb08ee11246658cd503aa32f4315909718fa188c5cf43df99a219ec338812509f60eec062870f0e1a1b74407844919020f661a3834b0296172a092ccd10e1e1c3409282150657177495d42158e1e1c3445d412599a23e0406286dd07761b6c3a981231e66052c2bc857304660a42062ccd1024a031445f81ab188a06bc0d98cb519a21c3c386867b1e8a0f6410a83bd160a055c4c4421599a20f64615870f0e1a1b6c3888af110ce0cbc19584531916085465343d98e1e1c442ed83d915d6) (ReplayFast.packedGroup 6 0x28c233491f9b1637540ba8d1e8b8b17142dc8bb49037206c4cf491996ba16f45d6490d96ba025c53f49079af234140ba8dc0920b16e42e18b509203008490080c691ff2cc41e18bc891df011402584fc8a0317fc28048df8bba2eda46ec8dd0bba179c5ba48dd945a176450e435786ae3802377c3c3079a27d21e4c6ef079123460e2836f037d0d8e1df836291930d6403848c1a0e641aa45fc02123591ae635c9226917b3f3c8904497892e031a152c2a5056219fa45ac2ab05bd225e0cc8d3a8a171cf43a3850a912b1d1c955487b98de30dc0cc8c0490ef31bc61b819b18b921be16584cc8bb709942ed4869927626cc2f489a890b7216c4d485f31381216e2ee85e7134d099613289d30bea2702132c5dd0bd2272205bc265248602dc50f42a984620aa22f8c707243911160458444817f17c405f41f9847207e22cecec70b3920fe1e2883e8a172e0c2858b5c8bb724f44a285db127d21363a6816e908b1d1c39e8a388657490c05b832a905741849544079879601e2362c07f0d89204e1e08f70901307148d980e900551ed67c490ee8f1b464c13891228f0b292c39d922a8ea71c2c1d6892d02e51d36388904e8e6f33bc0c18d628e531c441b981610dc91c2667181831a4d0a4616582908d8b248c76c46c3908a21a453f44a5894a3a6c69284a71d211a96707840f1c3d19364648e0e8c63241484e885b177d172e855910b21de464c2489248896f109402c82bb056a12da28bc61d0c3619dc33792b889572d745a785ed169510ae28b842a895331b426d8c6f201512962548d21094a348a254c4a909563a3a28bc93710f5137670080d71c81136e7248dc102fa3412229c2d700e10c4639e8bac824b0c444e98125137d0c4643781250621112670f8dc102fe392221bc437089235dc0bf8d64889310dc49388be886f35bc4938e1c876739246e081791af1080e10183b319e2060c6b243b382fa05e467441db8042076c42a43659b7e367c0ca8e48865b33c467781951a090c260a981551655001e76d800683c71d3c91f405b91ba1ca2003c0071fce0c24003854d000e016c0f1919d1fbe1994386866f11d21c8419688930ce63fac073867121120862196c1490391016e003854d000e078c02d8fdf0cde19cc0a4836480b73f7c19680070cde1c342a7891f0a42172c02d86f71fbe19bc00381490e1a22d444b43659dde150c7f58940865b42f40f1c00703c63f9c184c437029224320f1c0070a9a001c91b867b0e620fb47ef867303c6224c7de81bf00fa038c18441e3800e3f7c0f1854f123d078e2908fbd1fbe199438f873107da48dc3378fe7000e1c3432685cb0dee039c2a186e503c6235c1ec8907112d078e18988ef0765016e0a488b511fd001e00381430e1a1cc47ef908b0cde4202003c453000e078c02d84491fce1304196910b06ca0b7c11f91e10d8a1952229c00700b6112426581e31fce46c4390832d0ce111267ef86730cca001c02d81e321861f9c390836d8baa064629785b080b7016c2428edb0a45016e7ef866f0ce63b6c00388930e62078c1b2832d20221c3422491c109020db40c887691272016a0c8c78503221bdc229436d865a0db2229cf431ec9112676d800711260d94196836d218608621b6cfdf0cca1c7c33841e38e1a001c19687311fbe19bc0f18edb07b60db429f8051125e1b921edc4c10a410db676d800711260d9410c832d0ce23e243a9845283c70db47ef86650e3e19bc76d800711260d94196870d03c601f43b491b486db3f7c332871f0cde19cc76d800711260d94196870d0b223fac3a6807d23690d960a6832d038d0cde1db83b504fe0c8a196cfbd0e9e001c76d90fd037e3f7c337873107da0cb4386807d0ed221320ecc44903b10cb60038edb11263ef486181be86133fac0b942fd922e3fa47f142a189ba0ed214fc2cb21a108ce119873683b324647e94035805e1b2c78d402f9b7623446b94007800e3f7c33986651db6137c2a591bd09a1001e7ef866f0e623f9c0178007006a076429f90c1204a0fda01ac0071fbe19bc386802f00a23b6c339866520220a0439883ed035a00d4390829f0a5e058c4248feb05de152c2b68894853f175449540358e620fb491b80071fbe19bc386802f00a216443399011006a14bc80988491fd6108c477830b0a9607dc7b24035870600bc39881ad07da48dc0038fdf0cde1c340a88edb0a4219941dd8fe720220a7c29f854b0baa1b94928863124ae0b8c18582dd0df61924229873107da3b6c8088fe70d4a0eec01a845b052224cc36182a111be1c241b286150fba202441a84db07b646bc3a38b42853f148438f80bd11ca4a5471f8035052224cc30583670fba1d0c3e388350f6a0a7c5e140078e6200bc48080071fce3b6c7fd8fdf0cde1c3439881d90a7e1b941bb816f2026461447281cb0a4219c432a8671039600d445e838f23a907667ef86730cca1cc47f5871f02de072c1b7892a800f00bc39881ad03720fb491b8fdf0cde1c3402889011db6148433986750cca40441408fe7128e14fc2a586e503b20bf442786312026461488a82dd065a0d3437b8309000d0cb61f685211056230422d402f9db614842c98fdf0cde19cc332873107763f9c808870d102616cc29f854b0b621b94171832d05fe430481282ef0baa42b43c688270e42495c92983830616))))) (q (q (q (ReplayFast.packedGroup 6 0x48642cc86b70fc518e653f8b5d02ca2eb448c81511d4e470a12ec2ed0756467c12e86388cb72f2453f82d124162aec16e8c91044d05960b2896a8c730b7468645c79c021034716450b97322eac8e38b80885f14c481b43c980ce0d7c46083c90756467c39e88af24ae29ec16e923d1cc50f26460806706be1cf45cb88af1d862ea42948ba915be3e2483c896516b229ec3b9881f103a1efc3e891dd156e142c58383c90dae10bc5bf450ba0f23e241f2815112f50d2e8df834a87cb0f9417986891f6e25621b4c85d23050d9e250849f022200aa14cc81f103a20d414c8bbd1fca4054324926083c347743dd904480cf019c0f08b3482e3055c8e34067871223040338f8902e22e6c5858b5d077a404c4b385c7175905c64608f89202605c2121c2a10e45019e46080151f12417437c86fd0c921a8c0b88967175a24645cd8bc916ba2b8c294868505ce49c440f8823106a1fec3cd8f5d06ce47ec83f836914fe2aec1dd840d0486196c03386cd178a142c37891e50c711b9e1f7824d0f064922351d2750b9e3bac49e468386621054266463187da1cba2e3c529002516a65d585eb170115ee59385eb1631152e175834a89572c245e184cd157112960718e8088eb1f8c3da445984920efc7694433a3f647dc546439196022ac45d387d516e50d8e171836286cf2cd44b38ea482e31cf40b8431196462c4c49d8b2682e32e5c5d48b3112ca23fc0b841f7a59621748ee4015802a001c0f6cb970e9e2adc76d8731202248dc5bf83ed17822c1c3ea8b30823b0e840a8874f156e2444264815f02c61da4598884916b21a0c1df824906ce171c1c886e70fba2b7c5dd87bf0cfa477421981f714f5005600a893281130dbc1fc4015918202247de84a5023a00547c485910b26262448a82dd015607b42a1820283db1c2c0608948823b12942c888c112e202247de898f023a005494a90e101c613e416e80c10d7e3e2438585251312429c8179268802b230425285910ba6149447785910b260054044411d91823e2418884a50b2223040448525023a07b423a8724823b12942c880890a4a23bc4c4831112e223043858fbd09560b747a280c10d7e19ac22c811d0e52489a255d2a3075e0a82188c4a50b22230404485d30a4a0c44831872108eb0b743358f44862312942c880891182174c29288ef12e212ac4c4854b0a7e25042c9870b1f7a1c7418882dd01821afc468922686230e0c34283ad08a609cc493886d2062092435386310c2a11d41884575879a16a2252c5910b2623044b880891f7a1f8c25289870aea11247c487e68aeb1c2c2e9853f015643bc0488948894b1f8c291898f0aea4a542a784cf094a2d7439e8b588aeb05443f1870b0af616cc2e9854d0a7e1ed4720850b172e2f245d48b7f0d461bb43ec843f0aea2f0447f8373218d263e9528fa72185261e26d854d120d21966db886519f525fe1da83b705de07c4191415f8dbe057a429cd6d19ee05d46d9484b86de19323dac84b1c3d022649988c10e1602247de87b5130623047c480890e16164c7de853f0a9a241c87781c3037e0d5c4298949003e024405447b591823e2404492750e1616443f189890f6a153447487228f6b0224460927512823e2438585931f7a1ed44c385910b2614fc3f1898912911ed63f187b5018225fc78d49838892260c1d949898a4a145a4c3c00d1b9a080c16590ef10da070c0df83ef2159260e63688e89293070c0df90af21590226044893291a34184394c12911a102267de88c120263e24044872320c615348d389031306104c70f408991823e248098fbd0112469c4a483ab21c21ca429f89868e530dbc8d9872892933e2480991a7076216442c9894906ae0d643f2494993061b0c255809719e90226460901313121d4c00b80890d3616442c989490a561bea4c4d01300fa1d4a244c7b10df60d64244498786064a544c1c6c305a225024bfc2cb10d9212e4258d048dcf1a0c37340818ed2430c053808103212556371895482bf1b840af86408007033c001497d8cde4844282497792ee39cc20a8e6492f7273c5d48b5925a229ea4bbc40d0816396a4b8d013118125ae93a88c092cf2eb40ab8b3492cb2ea42de8b58832b36d40ca8d928327064c716455f8ac2157c6cc494d929a36dc0d08d8c92c734e40cc8db492c304e46ba495f8f962f424aec79f1f21256683082f312ab18bc1c045538dc21b7c2a9495190a214924a7c06d0a4523f64a78e470c1638f2347c25911f91a0e341868e929f184c3048e40929b06540cd8d94929718246e049478c2636ea4a2c0eb068204b24a0cb1b179121b64368aba80b7038c02d493b8a521dca484c9091c550f8667c817d1b6900ee01d8b3514120f84576413b826a04ea40dc81b015504ee09d8d90927324e46fe8d3f1c1636740018dec9037407404e41939b82064c6d046dd8dba0d1a22dc45b10350f561ea893a871f0e3c58e493d8a5e155249dc4e9208228fa1eac4e907aa0f8450649399bfa033c69f493782663672499c51313a5158e6cf8e390ac63912496c3c115e124ae4958e1c8f871c8c460460f8c1e1f0a464c92d126516ee1ad88c8873f0e7c8d585ba8d4b1a9470049339c9218247224611849e00aa307c6110c1e38f2497c3390dfd24b6302892c91830f7c460492d8c1e391a495c60f1c35249e5908b349247) (q (ReplayFast.packedGroup 6 0x3812085c10b071e0cc2142c271050a19fa0c1c577009618320bccd83030605f40bc8cea830733cc0c18d6686bb048c08d835c87b3238c3b583e087a31a6c34c91a6800736847008e0f1be2000c6a141398272258409a8d6287930e4470c43c5878a38f42358e30878b11bc2348e32874f223c1d343c39e2a48bc24b84d0844313cc11043a79c1604dc6ba43a3858e29d216cc58f0b1a01c20edc61b0d7105d60ed82d90c0e374468d81751b0d02d605a8a4e87331e446b641db9b9e36140ba8d1883ab07540ed4251812209420b8c3c302e10e466dd81771ae506361cc818c86e314b493d8570869b0e2448e433182162b62110c4790a45076688c8f1502b502be05782210992019c3a3874f202248dc0ec8acd150e2b6c5638ae50faa0cc2110c01503b202bc3a3874f202248dc543822115b62b1c5728add0f660cc676d8ad684a3094434d88d711b219fa16ccdd31b1205d468e422195ba175c56d41e38aaa12d42ab41d9904e02bc76d873107da019c91b874f0732078c1da87f30ade13b44a7835d03b1078e7c481e284130b6443241e3802a02bc0f1820909920e720f1c209073202bc41381e304410b662068f1a84b7105442941e3815e3b6c38692370e623f7c29083ed0cde1fcc47e88e90b2614fc856885703c6089e4c3860b005d0886121871f07da13fa104c399015e019c3a387450412132491b90110e9e2cec5868bd30d062b02104c0670e8a1d1c0578edb17422e149628370815f08240578caa84131cfc033418d87120e8456740af815e019a061c6f30d5a089a057c73f07461cfc19882d90e160e643a38ba3126a2edc2eb85b91f122d8c41d881f10461ff43df879b20f22a14110834d0d22025c968818d015e0fa412b8b87095e054407a8755018610948d4920b04b608c475582090e3a1882198cec305b30b6439f876685b31cfc1d1873f073a3e2419883990e8e2cf45b18935176e0b9c2eb852902ae0cd43b08205150a09241de8ac3161e0e4420e8b8705b22f521d1c74715cd0e762e782428723492424e849901221c2c373869322890df63f090f086e30dc4284928886e314842ea80bd1d350d3654284ad16c50cd61c98247012e3b42198c5c30b722d52188c6990e16186c35b92071bca0dc431786e4860736c46ff817d19e90a6e706829b1b650b969508e0c853705f467b429985862992133c303081a092a12ec4831565092e101836f1d01089e10083c505ca0d3c8d2422194962b0c5b192031509083612382670f7220647628e9e8027055c00941ed9dce193a009c3bd002507860a090ac83bf0ba481d8f6f066905c61e68a8882cb16ec37e411d871247f2059c43f0d561bc430b85290bd6123c08e881f103a200441a880b09d6139c23f86370ace15a4360850d0ca2445c29b85f10eee092c059411d8bd605c2085c3a7072a2b22033c0671db6019c79a8015131a26a44db806703be273439883f307ea228204cc3c503c100560338f3500ce3b6c0ef8067002a0f6404c8afd16461bf43a78389069a047204cc3d903be0264033801503da08340858b2f16320e8c0b2410b80ce02640ef83d903da083400a85290dfa1d3c1a68389021617ac451420d964e1d3c1c841eda02602620b2c48f0a521be40b286490e09077e808806682cb0c440b2859882170e240ab810b0fbe1d5c2d0859b091e16cc7f98ef2823b2c8c5ca83311559042e1e881570865026608e806721a613241f68099121e242c5cb8bc717522dfc29485bf0bd6123c94e881f103a200441a880b03be2c1c37a872f17821aac21f8f1f0c6e1f642c384e70ad2088423980d102163db20efc4c91752434c5bf85eb0a520fb4179872f03be2f0204cc11d00ce434c26483ed03da1d0c5d58b0917021c1c247820d1786026457091c914fa1a1c41f885f1571026603390d317022e6421f86f509922eac38385290792244c1f682e5069e097455c86bd0e96095c0578227103e0a64400809916b5097637a8201078a3d6c78f422788b22bcc0a880bd04b61f4c1be420d8c62019a0f6c11d00ce434c26483ed07ca0544423872f04ba1d0c5e18b9917562ae41e48b8108b210fc383848f103e200441a905309ce18dc78f829b0d8247d208ec227023a07b45998bab02ae019c850820d161211043ef8757097908365998bab02ae2e641f99191084e2e0422c839d03fe083440f9217178503ce08180f283db019c3a181ec823b089c033852f245a04745e38b330e9e428455c82cb202212aa08ec0671fbe19cc0c88743023912f676d84598792142a1e8cab11d662c02113c22700ce3b6c3a783d908b22e5c5988bc7156e2c1c5bf8ba905d20f4425e445980ce1d3c76d8acb0e860e761e4839c87b348dc03343c98b522e621d1c57b16450e765cc8b3317562ae45c081570a52123c22c422780ce0054113425d8d4e1a8455a42278ed21d3c1da86fd246e3f7c37c81890ce6051c0a58ee70322430c481811d11ae0f6208ec11d178d019e033893282cb16cc7f9406780ce3e241e4882880cf0f245ae8b9b00ce1c4400a8bc902ca2eb43838529091a230483c8a7f121a0e74168825d15c618e432d8227015e0f8c37e86f91ffa062474e814b01563c6a113cbc914fe0b441ce890d16ba2eb42468b9b0a521c1c48c868501ee2aec16e83a3048a089c3dc916519362fa440c8bc50e3a) (ReplayFast.packedGroup 6 0x13da253c0092275127e00490d688ff0024805447b80123bfa23cc0090c7911be00490c088d700248404455801242c204ec0090139111e0048eba887b002442440e78012039a214c0090cfd109600486e486ff002429687111f8e20840a0882a869b05540d3434b801241821a3c72f21d60dc2191c6bb0a010c560118029093e1742147c1a11b25043e0878838809b1b54026427f852e43bc69c41a788aa40e40d3427b85d60d22131cdb91b76129c678423582aa21c20f4c009028e401c37241e780121c448128ff883cb33bc6cd84a71b2d065e0f2904c8327217c86841819fc6002445e4169878e3ae2087c10f0f69057e70c815f08f50586004892e82bf1b244814119929a064a089c00904f60a92087c1a3020f060469c40f781ee041c0cd81a31a61041e07b8dc1032e350a07bce2d112e36da05fd0ef017e086206dc6250d020ed206cc5fd0bf6269205fd0f70259027e1a688a68137163440140919012070a035c6f50f4d016609a8646809b1bc4406403388ca111a008c953070e2632004c0091f7a1bf47128008801f24c43a28910801319bc33380110e4200247ef800e802300cc0088bb2806710f4008c0110dee0134004861900b200cc4ea405980b210943eb403388fa2252008c6fd03d20044871806b0df2043c3ac8c56802307a403590ff0066024462b86670e420a3c33c86e1002102460a38319020e006411a86f880d707a403590e321fe00240488c85051e016421286770cce1344004899b12a631e45f8826317c5024608c8c8510e901ae004806b190a024433c86e106fe199c39081e921fe0a3c02c84250cee199c268899b0e922fc2048cc8500b2109433b866700d613440f490ff0012186418c896f1336272c63c81e712a6024429b406b990a00242b489cf00122392026c059084a1b7c36c861904720c5c18a40338df2051c36c856f0aa500461bf839e801f03dc39e873913bd003605781ca801319bc00880091fbe03dc2c5809e8013072c008800d0012016421286770cce153426a804d090a1492004c009001a00442a688cb02321444008800d009a186c30e92b70012153446581190092199c392800f01b6043c02c84250c32186c6348c571e0e1f5c38c8bce801f003400480110a9a232c03e867910aa43fc3e64009801a004400480330632003c0264009802200342c5861b0c3a4adc02c806b02323cdc87192a521863b740248009096a128c286844b18c101ae00680110b16153430d861d256e19bc36c8f5113063f7c33786770fc6210428280af020601aa007c805021e10f2006c04d001a0d2c089851c801b0034008858b0cde31b40078fdf01ee026c04fc73f0029026e3338f171081003e04d8c6d1f5e186c30e80110b164adc026866f0cee1b8430f8fdf01ee003c3f188410a0a3b2402281b503720d1c0b0817118b5003e3378fdf01ee00442c58677001e00540af85e10bca01144be88e6801f19bc7ef80f70c361874008858b256e121433b86e122521a2c28280451e2205a41da85bb0df60c8c087823b001e027c854409b802201342428ef8809b00442c5804d002a19bc7ef91e6809b00443378fdf01ee162c28b868b18d900ce2a686a880231bf471286fd03d201348cb86df0c36187c0a390ff1dd60d4c1ac8c6721ca301c008809b191a00cc02388330cf6057c0b0857122d211e427385248067016423586df0ae6002401992110851026e008861b03d2013477583590c32121c32b401183d201348cb80590022438c87f828f0c32321404d80bf189e315c5f187a918e102fe33786df0cce2f347ef87210ae203dc92580150d1632c2026c0110dbe1b843208c6d0a1607a43378fdf0dfa0c64057838f108100460f4866f0cee1b7c36c8011232e046479b80630096411c21485050aa623dc23f8c8480231bf437086df0c82013496e801104fe07a487f8059084a1b7c30c8c85017e00542b980d900f6026c63187d7180631b42708b7a817f19e4370837f0dbe19042cf8c34802309fc02681e9028e1b8436f8641048215bc64280bf0022005205fc1e921fe02fc87c905b106509fe02686e10dbe19040f48059084a1df418c846f015e441464286f9017f1b7c2b9866f0cee186c30e91471fbe13ec21480f7215602fc5b3403380b200cc13f85848a1b14342b345378df2090465083190a6e3dac1f182de8adf130488082348ad302441f2456798ea323a0b4c6770c3e18740b486628a6f180c1dc428b862e0a2a005c7a50eca002a05fc775017e303a13fc135184107e613f81f88a3b315c61a817718251436111821d18e5142e62b8be302f630d2106c393041913ae031852489cf146c3f244bd81d21aba0bfcc6b186e05fc62c41819a4e060467144b598aa04cc61044af90ce48121eec3dd07ae2bb2256c2eb215912ae2fb8554893346dc6fb434b97c6315c0c08c12868f0d2c1a34497892e3a040ce87371211125e3848d40891f251c6de417d82fa391223fc4c10a3904ee09d89371c1511f62c5800688e722cc70d417d9b7a05f4680446f803e3ff42ab401190423c840ad847d0021109e3058e00815f02bc21388211e421166120835c88af446422b815a88830ec414b443386de0ec2213cfc7015d10762e28bc70b7e2ea2017c02f0c2608aa1f2cf8901550f86677817b1b190e662968558871f43e441043318732))) (q (q (ReplayFast.packedGroup 6 0x17c03181c90a46071c15f88fd11ed0afe2fc85e311d5071e031852300be063c0e4804b008e04442bb8344822304443b4818f00be006400b8045008e05b40e382188223044427588ee8223063c0238045195208647d88ec70032005c0b582bf157e11f4088892911f622dc28b88f0857f018c28f8047008a086400b80a7031e0afc2a686550d1217a43c943458096011c71d8da11c8e0d147c345e98bd217f447546898c76006400b818f02d6011402387b506de437a2b6c01500b5152e024804707e6152a088c3eb0221003e2b6800e8ce31d1402d466f8e8e1cf448d45178162012c0228d5a822304443ff85168cd3231c456820111f1192632486a88c7b10fc49443a5874a3a4a31dc8790e8e21d213dc35304f505863b485350e1e162c0b088208bf7176457945a98de618ea17cc47d0df903be07782f902d516363a280668ae70b1c4ab4567815e26121c5c49107150e8e33e8424849f1a7412784288737011402588ef1d4213aa1c5c69d08510dc61038371031a264a1b8c38b073606344b6428185021e0437c436b82b214a417483d306d61c5c10243398e1620841d188210e1614b419c43558a3216a42b9407f8d161d1c186403780fe00da0adc3c7077a2832039c18f06be05bc03981cb0022054c3338db702b6162c37e905d0fda3f9c1fd415b8022063c1af816f00e6495c0e581531f120dc2039c35f073a056c1af8011031e072c0a9816f00e636da0adc35f0022063c0e5815b02a6159c0b78db7031e05bc0e58dc10b1a3f1c19e8219008a026c1aa458d831e05bc0e58b890cd217cc76d8b668acf0d7c1ce4193810647520adc01102a60d7c809818f02de15740ad8193031e05bc0e58668832715740c780110e161cc44238fdf20223b6c413869f0cca086438f85cb122e44748eb923d24ae1a841e6865b08fa17ea0adc18f24a6063c0b788410c7900460088193131a159c4b782e72462056c36283c100ce26dc80982a11382167c2d985ef0fdd004683180108acf495c008c193131a254c123801102b61b141e08067136e404c7c489c10b3e266c2f787e88a270bcc21e41938a26274c91a898102b626dc362810d00ce41e44a9851313a6072c385885f0d3e064c16382dd1b1d056e0ad893286bb162c2b342fd8e62163492a83770d21056e7568edb1f12056c02d885b1db626a402d8fe7139e205429090d1059639b405882fd1ab9056e296870b1f8e07a488c8fc71e420904385849f0b163e24296857302b60d7433780fa8cd321046e045cf843214647d043719b82016c0558cf11eee17bc5a7809714e502ce2fd8b968133404476d837080b702644f8805b20f219c202dca35108a28d492985cf000e288c3348a09146a24fc4418edb00b6286c8088a29016628ca2e7c70d06830a742c5849f10420e3c1a0834680b7173c02d92748ce31b3451b4099946a0264338873d24a628e2338c671108a28d2338c099146a097c33886891fbe0ec4061c6650e41026651a88450132217c4fb40998d9a28dc39883e7140202648088a32813328d4353824505a224fc04c80c3142a48cc4fe46cd8e8628d2364c37f10811b16033893e857f018c29282be8d8320f489389c90be626ca35cc313084901de2b0860700ed1ade02891ec86f307040df90fd056a0aec04e432b86f234ba05bc32b016d1aae0668d42879b241c81987b4877f0f341df89948c4f189c3b490c48d531ab410087c486d71bd41b546a388d63dea350c0e710b11a7e7dd86028d3306dc28c416188d6058422b83391065058637f81610d3d0ce619c8fc68d2711ac09646918dc61c343989253094f129c7e3468b8a5a15ba29cc3ed015e14e400a468986a641747e380068d0b0b441658a410e7a3f9c533412b825a03ac095447796961d1c5a640cba04611dc065405b80b624f2340c14520bd19fe3718547064119e6187842482e33bec0b846118f2a102c2068df48907061c8e6417182e2120a25dc2530c2112c625d84b1085108d68888995046a2cb22f6c6790bda28922fdc5ef0bf22dd22f6c5fb0bda28b233cc5f50bf62e32095c83302560c82035c6150dd601aa241ca91077a2a621adc35b0df90e8e7dd855284bb120c1d1825c8cef3b3c18b922288ef021c21442c3858611dc14c411d90463d7408e466f86163b3a333c3892451198e0aa88728cb708ac2af89068ca314b42b84647a3b20c52320cfe3057616622b3c6fd0616159a147c839051e1ed231ec3fb1bad12b60aa8157141d002600484ac850b002414241e1801207821d4c0090751122600484888c73002485746378012257a318c00912b9187e00491ee8c3b002440d461b80121e7a152c00905491866004878c8c2f0024362461380122132306c0090e99180e004913e8bd700243e545e1801242b2141c009050509b6004826c8b8b002491345b9801223a22d4c009119d1686004875a8b3300243ed458d80121eda2c3c009109d146600485188b0b0024934457b80121de214ec009053906a600481a8871b00241c6433980120ce22b7c0091dbd0176004805c822f002408b456980123e7a2b3c00923e5154e00492a88a6f0024956451d801245c228bc0091e8d14360048ee889af002426b450b8012461a282c00915051406004902480ff002403f44f78012448a273c009224113560048ff880a3002402844b58012) (ReplayFast.packedGroup 6 0x52e0728c4b08fe06cc6df40e581ca0d8c6df40e586c6111c722814b01ca31ac2c98365095a38fc25d8c6b09ae164e0dd851889af08842bb44bb919215b2256cd9f09b60d9403b444786c631ac1ec85b90295102627a8599088e13da1e5c66325062ca2072c0e506c638aa1c0c81102ae054c4f740e586c6052c1ec83cb08160a6c7fe80e505420e04336871f06f50f2e1b183d902960c64205829a86c7441c0a542fd9ce2102473a4179895a28ba0a5c20302963e5448f414b84060bf40a5840b02f106be0d78c8085fb073c101422f89ee43f20d4c61d035209ac04e4229a1de464c34e84b304d613dc27390fc83db07b48b98fa509ae43b2112c2f1063d006e2c9801a843f121c00d4093a1d605c2027c5c905c100fe12385af00b620cc0e5803f1c5a365467d819f08fe34ea01fc1cb1066091c07185af00b600440168d95007e024c2a68e2d009e38a40cf81350ac234ec2c08083102e05b40b585a5043e1d8c36880d5012a22e47888ff11c4e0a9c28584f3097e15dc23b421f843e381c4488424843f0894114821f201222e41078dea81a70aac7884093848e00440e582fd21c620cc6ca803f005a038c2d7805b1c5a013c70385b9033e04cc1128e291a761584041876302da034c0498f111fe222e435f849b1d6e17ac43e4225844a08bc6ef42fd811e4a04709424780b6004412381cb05fa2192117c229043e37e41178dea848f072c02d824708fe03da123c7110e1e091a17ec8330da60462165c3cf07960f041e38abb166a0f8c585424790c630fa0b0cedb02c1069e31c83f682c3069c1228160834f069c1228338834f091402d8011034e05545d587431751069e1658bab048e091402d80111db60bf40d38b8085971d0c16542fd8e1a16cc26642cb848e091402d8011175210740d38edb16fd091e7f38ab7048a0bf43a18247048a016c0e58fe715722ac42fb90791db648f416e8aa30be63802123c743048a016c7f38ab907820bf40394245802202bc3a78245156e091c16585f6848f0044057874f124a0d8c3a78a8d24ae3b6c3989011148a2a8c55a82470d0e20bc3ee847d0be20b245584245848a12ec3108b31002202bc1b18b0720221a0c5e044bb80220e841c4862509762cc2312c383002202bc599902124950d8e386829c848b00440578363048918860088615815e0b2e2968500848b0b2c3a190111e6a48dc3988b33165e2bb41dd92570de6295c23e82450c921be21b1c011202248dc76d83890c4218541b1462196fa1a0c57a46158fba1d0c3989237049202bc30a86831612495c528847d0d0e0b242f88b008c2b3f7c3329011015e1c345e187210bfb3f1c185849e86c71c341b1849e8beb3ff47e045ed8a5a0cfc28090f88023273c00888e48ad3203c26d43a5874a093434e828903ea006a2adc5fd0bf226fa21fc55b0aae14bc2ea404d8cc204342fc843f0099122e3a18747002227421b4c9b70e8e26ea188c53d00390a6621884aa82bb17bc96040fd8396419c95183e305ba15a43e480fd053217b4868836912b625e44e489e102ba40144ec415d8d4e1c1c3438245070618543de815d0c96122c24689dd13660c444d14369a00a1cf435883cb1376255c4ba89d506d21caa2f6cdcd060643e48c9821885330f8c951906714961cf495183e304ba419c52585f50e160a6407a89568533097452585f50e160b1c07a896881fb3e2407792a307c60b742b4829920ce03f214cc0ab060503f6525886704ba0a642f689f301fa27e20fbc72d21b103f635880fd03ed145e28b88408aab055480c45418aaa15042ad45ff8e8e1d1459d44a78a5a129a2fbca950e8e2a5a254c27101390ece0bb8e1e8223028c08840f589520ecc07a85ce8bd30d7c03c89fa8ba30ff483745bba4ae02ba2a5c0510d5d1276129849d085114e602592488a570d440fa80048a3f2c6c5db85d71745145e05781248a2305bc33344fd9c02034c68244478cea19b422344eba0da146485b4479809211e2266c52d1f8e07a419f40ef8ee2250a007c00f01dd0e8e00783a28977003c29c44ab801e12ea249c00f0c8d036e00780da862b003c18a4323801e0c8a0b2c00f02c9119e00784aa85b3003c16c41ed801e07b2229c00f12a910860078922883f003c2dd43a5801e114a192c00f06490e6e00784668203003c0804393801e1b1a1a2c00f0e350cbe00787128657003c37442c9801e1a3215fc00f0cf90726007864e838f003c2954111801e18d2038c00f0c5d018e007862480c3003c310405f801e1082025c00f0bfd01260078492808f003c2fb4045801e1742015c00f1e050076007802a8037003c03840198e8e016a00bc43d0ba9003e0e38abf001e0114025806309fa017c31d8019002e006c00e804710fe3e1447680af0a961d3c79a9257118a22ac469889905920e4c26640478a22017c31d856d038e144402485df0222001c0234049838e2afc007851100c6017c31d804900c2220447d80af0a961d3c287925705b622b4334889b0592393a023c06300960114023850f074a0caa088c0450096018c27e88f1008e0cac31d805f111602bc2888049157e152c0888929119a395419782011aa60fd445b406380c6148c1cd81c78cde107c49a411191f618f4478405f822223bc0c7805f008a011c0e484eb04321da47d841118096011c0888577031e)) (q (ReplayFast.packedGroup 6 0x23541d880d704ce102c5e882e48153026c2de85c324ea29ca04dc09b0143004c006409b8026028405487230706483404d8eeb0816383204dc0a10152026c04787230706483438f866b0cca1c2c133840b0c6e3832054c09b012e023c2518013015e4014000820321f23ecc05480fb0a9e158c2bb89ec8153004c057809b012e028404783d90002080c87c8fb313ce128c215927501fa27a41a78951053502860508013015e404c0b740a18136025c00980af1b7e49d41c0409b8946026c0558d028137004c05780ab2372344c0578ed7082a3452009c71f0cca004c7ef803b92e60042009c0130e460eac802870b00764a4c04d84cd00cd026e38583fb07fa0bac1a987b120ba020457b8455047647ac32b403b80261c8c1d58ff309f24014385803b25260fec04d82eb06a641740408f990d3e499a01dc71f0cca3f7c009871f0cd61c8c1d58ff309f24014385809b00760bac1a987b10c3641742a18f99047607ec7808021004a0d2496a80a90362080a01dc7471fd641a401d873f0a522e8a04dc58b1f8e0d7482e830b084a149c3a3803ba0d21cfc072401389f2401438580a1002500ae868829f0ae5004e38f86650e66004c2c5802b12e6004c2c5802b1fe6026c08a803b0e7e38ac2e18b62822b1c8c009858b00560eac01d873f161e0ef459e403b8026162c3a3802b8e460eac7f984f91266005401540138e460eac7f984f9024624cc009802b8396045401d91a70055004e09189330e3e19ac39183ab1fe613e438580671ec23f1c1858359084a149c0998b0716b22ea40098b308247232427c90050e16028404dc4f90e3e13c4170929b1fe604c4336866b0cca1c8c1d5813d028a026c7f584f105c2147c4828123058205c47444123824600020a2c58b02c904f6098908f09f213c4099c2e1013504c627f871e822b1c7c3328733022a1c8c1d581310236072c7f984f90e163d543f3860f0d4649d42c58569023203ba098c4f9200a1c2c050411589f2401438580a103961c8c1d5811b01360f5471586051c59026e39183ab112a026c3a3811506323f1c00a811b8076091a04dc7470e3e1a6c7f991a7112a1c8c1d5866d0cca046c160888d00c2048c04d816b0076129204dc0671f8e026c20f41238356072a08dd1a7112a1fdc3c28d0f0e7a243208ac8950e8e1c7c34d8ff30156080c0e584f12536019c16c816481cb2d8c59e89e100262c3a070c70b0e1a2302050d05d01021f0201fc0a1007d035e12588d4806f147401b40c5879e1bba049c71104a102060a483a880ef09140334061836a3fba02cc58f00da046c7e2403fa1fa0f0a018c57b0c39006e2c8801a805700fc7404009a16600245e287351785002639d874117ad00060729193000200ac13c800908fe32e42068c9c801300c40d78c6b01ca00c48c9802b015e00048e4909300b2018403380091f320782004d193035e13e419b800902862322030c0e5005602bc018805900f643bc1cc852d08620e8a02cc0af0626127c057831301c206bc33d806700b201743074059a126464c877869d0c3208844808420806303948c9802b031e0004877919b0382016406080611baa32e46d48e8900ee00c43f18e830d7a12a203bce891b52063c7de80310aee0884741406181ca01ec0578001038200ac8c9827909f24724877919b00b203047de81cf1c4a05144bf874f03061f8c17e4059800207040729193015e472487e80591c4a3c2c04940598002070407291930056063c877869d1baa32e46d48e890c323a0c018cfbd00ee3a1a015c0e523260004846802b08fe172c386870f189632e46578235079e23d2015c02b01ca464c000908d0062016404080610e1a05c465c408181ca00c402c90fd232600ac000908d0d7605c46ea8e7702ee441c6c54061a1de43f42489193015e073c7128145064d016603080e521de466c8c980af09f2000484680590e1a312c65c8caf19be073c1b089e3018a2c8202cd19321de1a74057805908f2039c05782f11c4a0c82030c0e5232602bc27c86bd118100c6057802b01ca464c000908d1c5610dc01881c080b3406c155904c8063464c877867b027a14b401883a5012643f2018c06f0b120cba015c0e50062312c6df802b08fd00c607291930002423401881af1c5605fc21b8e1d08fe43e41b0812309f2020422488b11642278a018c00101ca00c423f817f1dae1b72018c001038200ae05781cf1c4a1a02000c0e5232643bc34e807b029605e40c780af036606ec8e58215061204c487e83f91c92367c018852b086e0184000851b09ea15ec0158004800337bc2958d9f05d60ca4248869d00023bd40158348800338fc06f8e4909b21d7c27d856508c60b7c08a91751bfe1e3c18d821d01ae00040998e0c8063037c19490ef0922464c34e909304e209e430b86191bc212d46ff91c11c7e00c41118e3901ae159402c84631c8a0bec240812f026618ac1a88e0c80c3464c29590fd21de1a7419d82a903aa1dec10880e704de0182098c0e521de052c0bc81b3232602bc34e82af056a04c414484370636236a098c0e5029605e40d990ef03760c240608379096e0abc15b919304be424c6f78d9f015e0bfc6ff8e351c7e378423480d70b0604cc0988e0d063235da184c0e5029605e40d98c6a82f311fc2e587110e1a1c3c11a8739061205e210acedb0429) (ReplayFast.packedGroup 6 0x97c17f926516bd05761af825f05fe0ec4767839d175d053e2c58fc708b21be204fc38320c6027a0a3c43d24ea0dcc93f4141905a4342080c2e7040903e610c80df894e1a7a053c0a70e8e41a2053c385014d033e3a389c4814f063c76d8fe70e8e2dd455989c511ba1b3a00fc025003e014402240318bde1bd4381836b0e2a00c2052c3f902e220e204ed2bd0b8101ee0df8ebf0a090196867844d0a6a3abc02bc16307450156009824280673f9c2fb403185d20f4c294865d02ba14a432f400b8ace13a2004cdf91c02068c69b40058016034400484dd000a09d48c940058012002c068807b09ba03e402b8c6f1bc6464c05290ef08fe097c13e826b1c3e00c4707830102660014112831f05de0afc1078049082e37c42739091018e1e8c26c84b50f3a38ec418844280630844005c09d006637c40048c6f0016199433a822f1a86033c700823105bd002e04e806504be00cc6f8800901f2392c02b805518de06a470080cf1a8601ec877876f018e44f425184c30966093c2548e3b09b238dc0188e1f0832378c216800b0c461fac3f887ab088607bc3198301237e383a04ec065006637c40048c6f049a02746a180cf014e380204ec2b9013a43ba032c0651a86033c70080331be2002411882db18de029e15681a880cb464c0044033801200cc6a180cf1c0201948d88e1f0f0e1044707406581be383c0198d43019e380405382b100c9037e0198d43019e38040048c6f035200cc6a180cf1c02002435f86bd1dc60f6c3e140a78066350c0678e01001231bc0d44033806603e411088308067002403d81ff01f231bc0808033014e43f43b784ef0c86037c700824521fa3b6c85982d3059a291a053c00918de029c1148e00814f0404004807b18de029c1628033056a1932019c03301bf002463782288067002403d81ff01f238040a08e2d028e43f4885876f225613640c781bb1c7637046d080df0066391c0a784e30472378c16a821c828f0404004807b18de0ad405341419c020a54080800900f607fc07c81410ede190c16a8abc828338041dd81ff001203e415e824d04aa456471b82cf05aa10140f58e1f03f2378a080c00918de199433a822f05660aec2e34065881638b2004cd050d560354720806509fa31bc0048edb0a421a740c0874f09d9002607c8d050d5603547208065044204043228df1106213f485980090d3631bc8319257112a09a405784f70301002607c8d050d5603547208221020237c441886450011040668286ab09fa08c445a40659a0a1aac03280d51c8213bc45d84fc80cb13f416e8d0501aa390435584fd18de0a4c15582b3054e139c6f88f551a0a1aac06a8e41044238ec27e80f91c9631bc25184b10d2a38dc20c8101090a391c03287eb0f5e1e240e881d30f32378a080cd050d56035472082211c76106407c84fd1c96148c26c912d0fe21d9421691bb1bc503e607c81011c0213f406791931a8503e607c8d43019e3804080c22318de07b207cc223090e31bc0e484fd00f608f487e84f509de0a1470f8141048e03e40808d79220a0614724414184821a9207ccc6f039213f4111823d21fa13d427782851c3e0a0c6f1807b0ede38ec885818f090e18ac0a381411b42091c44481011c8e03e46bc4247839213f4111823d21fa13d463784ef048b0a14352423d8446072427e824d00f631bc11e80a7813a029a11ec48709ea148a0e4c22318de08f434e81c9047f13dc87641c9844644c40e4423d9f4a088e72084dd01a20354682823d055e38b411f82791c3e0844111423f81a2390406a91931a0908f626e823f05bd051e18383011af2051c70741419c3e06ec0a08e2d0447100c707421d819e350c16284fd00f6137410e913d1c6d08766f880cf1a860b1427e81eb04be464a0f5ce4b0c46015c02a81eb0f5a1fe432942158cea1994145828c842308443c384dc81a339040688d428423137472080d51a0a3b8c0688d43055e3fa411e82e120c623020fdc56b0c3507d618584248137026c2ea41e7836e0fb4057919f036a436492b872307a20b74410801503aa079c48186090a9a37f20f3d0d907a21c8c0da87b5020b04142a381e683ab1cfc52541b5839602bc84381ad1e1906ce14b84c1079106c622d8010835f353c69583051a9506ae1b385b08307177c2eb89a6806f1afc01b4179810607342bb417791fa019a0a5c0af03961c2c390872307a21b2435087b4829317742aa907b201905162a381e8827b140424983a2826702bc05041318c12016a091c38105a20f2a05ac0b50126063203cc0790bd2284208ad1cf09064752059c8dd0165024e46b8fdf01262302084c0b7120d040e0c78c6f1b820ecc2e740fd81fa2dd42eb8b6c81fb177c2ec8b8c81f71034700409b8ba6026c47289de81cb10bc34e901b01ca094c255810308cd039634e901b05120a340fa80a3008e0cba055c5ed104102a639f80108143122c4ba409b8e8a004204bc09b0b7a170c25180a9012e028407280fb0156080a07dc72300260a8405791a7086603ec19f80fd225233ba07ec0af00b6042424b80831dc2183207dd0050a810396391801307ca0394775843319ee102c67d40e580260f9487c8cef0e3e19ac39182a1015e16b407e805b16020ce40868b8881530284054801301ca3bac777872305420dbc74e861081cb128c05491a70026)))) (q (q (ReplayFast.packedGroup 6 0x103403940798036002c809812314f629d48fc89f280bf006c00590130246104c6da4009801201fc00580af0396006c03c8091052e0ec442f805e81231c2c073809080bf017c004807f001602bc0e5801b20263c6c257923d04ba05548fc40918e1603e203cc00900fe002c05781cb202601e414b90f91042145c02040798e1601e4350805f001201fc00580af0396006c809870b1fe6025c1818685099a15a45ac40798016006c1d8805f001201fc05781cb2026082436483cc80bf01e400d82dd1fce017a03cc01b1d3a0b74004807f001602bc0e5870b07c61354220405f80363a74004807f001602bc0e590130e1640047e3851709aa241a004c009001602bc80987311fbe40cc0614009801602bc809816f0396006c0048eef1dd60e3c74e85171c02383c207884b1c3d0026809800b015e05bc03f81cb00361c2c0a5836f06ea0dcc00480791c5a4a54048840b0e3a3a7470790010696017c2968e8480f3404c00580af0d9205ba004d013001602bc0b7814b06de01e4004808302da03c43094091801602bc048407980360b740e5805b00f2171a004c01b05ba002c05781cb00120314525407f80360f9203cd0130e7e1d1c46f8a3e80d706d4005403b8e1617f2005c00b00d600ec1b4858b071e0262035c06b01521c2c00589bf00f20c3424f4079912a01ae005836900fe0042005c06b00f2002c1dd80fb1c4a25da048c1cb0b8d01e6008855d2026049476d818280eb006c7d38f5480bf0ab4105805f085101ae00583bb003600ec7f482dc80d3006c7a9400b8076002c398402b88121902005c0a90022404c067800b0056083a025d05d0a7e186a015c02b0022012c1f98068809700ac2948011003601542d9806b1db60fd4868874712ae26144c889af070e012c759406b802201a60778159113d012e3f085fa805705441f683e701de421c050801100361d1c4ab898500d6051a005c04b00d2002c2d98054801700442ae801b0e160fb41f583e7039603bc34982dd0056363c3a3810d03ee002a034c04b002216d40f5404b809614a400885d70b36208c7ae801100361d1c816404b8a5200442eb859b10461e84245803b07da0f9c07781691309006e00d80bf02a202cc025901324ae41e404f82430a2e05bc2d98067026602bc1b490d1114a15d41df85290202265200dc0bf20261c2c00d806907d21adc00d806907de042483183af10a2093434d81c7003601a41f79063028202fc0d6804b0e1605dc03a80f1084901d600d806907de042483183af10a202fc80983e9256614e42914069817e404c03c401b82120a4c05f80b30096097c809801b039605bc7928841110e0eb48e490271dd6003c6d08e2d010601f46a18d050f6a067403a401b8166012c8099063075e145c06f85c70e161a6c83183ad075e037c05f90132566009c048804b00ce006c9648752803709e416b83ad075e037c08480bf21c61a6c809870b01d2161400d814f09be01a4307414f8ba6148447e41098d361c8414980bf0166012c34d825f20261c2c1d783ad0a2e05bc0c78133015e053c13c8273021206e4158858501c606ba084c3ad029e09cc13c83af202602fc0b780af0266063c059804b0a2e0424149825f03620acc0e290f9035f218403a81ae836302fc34d901301831c2c2e240918d7e030424e8090829f012c1d790130166145c084835682830eb41d780bf20261c2c2c340df839602bc06f40bf817e04260e585bb01bd02fe05f80de81f317d426a40df802202cc4b940bf8166012c809925720f2145c05781ee8167012c809925701be02bc398907902de090c4138edb0ba6148405980070e8e03e405f856c8167404c1e58dc1043602cc2b640f98096404c92b80df015e404414090790e620eec07c816f0e16090c3508827120e196c11586090ada01cc59140df9f12495c050804b20f20da400882430b66404c24589c5133e2644246883b110a208c0778f5d0e9e0502053c6bb0715012e0259257029e2082025d079009603bc06f92570142004405390130bb6042439f89948213404c0b781cb1e39029e0089013014e262a06fc1cb0096004483c80de8097404c0258079a0f205ba025d06324ae0844371822103960eb4025816100f23b6c2c58fc70df2123c120894f043d01e60b090130e8e0f2a025c69b0e3e0eb40e59013009609e403c80b707b637047008e410d960f2a03cc04b0b96072c809821d20b207e2025c1cb0212087443281b1009601e2110c70b06a908761fe83fb0097492417a82f7009504268098108836706cc21b40df8b161be476d870b24a61cc480888fd01be121c7e242118e16127a107c89513c107be0f78dc083f301e42e881ef846a1cfc2cf41eb9f12268a0e9c30b0df903e6385869e817f072c38585cb01f202fa0e8c5e710d107262d1839282b7056c27441b188c2230c1e7892c83530f1c58541a587fe0e341fd41818006182449c40c58e7e48f203cc0c500f105763ef810d0bc6054c0d24149872a0f5c12485bf1d51051e12f82ff02ba051c3a39265166d051e42f8f89104e0e5c12f814703523b6c12f82dd104e14840c081b104ba0b0c0a484ae8363209c0c241a985fe02bc76d8180830b109c6fd41818a420b740d8802b1bf5057612f82ff06be05741d88fa682bb1d1c1af825f05fe05740c083b1066a3b3c4ea418186be) (q (ReplayFast.packedGroup 6 0x3fc7d280950f3a034c3a840b387c2061c6cf854d1b3a020c071816d1b42366c30387690aa2079405940d388fe0f8478280d3045906c662c846908da38640f68e208167064c05941ab835602420d7c00701f106ae3a28ab6833f06ac0cf840d1bed06ae203819f8c5237e200cc0190141067606f850100e9066e3a28160832f1d140cb419987ee1cc20cbc74314f5064e1d08184831b36fc6a081991c91044634e901b022200720c5c2eb08790616008848b0e8a033a0c1c1270b59060617882ef057e106c1cd41338266016a0b8c171013d05ce10c836f022905c627480a10122025c026807881e70bc4079404d84021ab402641698e8603ea0aac15502b33b6c004415591ba016c5d485f316fd006e00d80c0829f067c69d414b919200420a3c08905d202620a2d0db007505060ca8e1e81371c3c18883a2804b00840128196811b096404640038006026a00bc003002d02d600180b48273000c21f413380062d1a094c0030bfd049e001836c824b000c1b840db8006036a085c0030215048e001841c8243000c0c6411f800625fa08dc00315a904260018336820b000c1cf40bd800602f2080c003159503f6001842281f7000c2bc40f980060f7a078c00306f503be001857e81cf000c52440df80060eda06cc003178d033e00189de818b000c58440c380062f0a060c003166502fe0018b988167000c5ad40a980062e02052c003157102860018a3c813f000c5d0409980062c3204bc003170902460018ac0811f000c5ec408980062cea03fc003176901e60018bd280eb000c1dc406b80062d22034c00316c1019e00183b480bf10dc2a588d480ab1c3c028804f832605aa025c73110ee03dc0c7847f0096015402790430232146414b88131c59012e02a804f10ee03dc0c7847f0232146414b87310096017c0958eaf04c9017e0c7887700aa13ac02740559c3e384c0cd8db480971cc443b80f7031e11fc08c8519052e1b0419580c900be0154025811a80bf03642ad89b280ab048429a85b103ae06aa027c87701ee063c23f81190a320a5c00180a1040e11c484688f28097063c0e8403b8006175201bd099233a417a00dc003247500568ca852f064a1dfc0f988e08027000c08f8b8f0b6e26f2005c46b024d002646080038012000c843800900064a7c00180090756002c01b801b03ce00547c4889d0026404c01d8841020a0f3201dc00300120bb4108403780123c340014015801207dc001401380d6000e413801300aa3b6c033804b20260024385801300a205cc041801b02de1d3c16e8edb00ee01540c792b30e623f7c47e9011246e06dc332858b0a7e001c10b872103ea03f400140138012004c00a854d0a8e1c2c0f486fc802b012c00d80150ba6469a00ac03b006e0054005901308e90056025803b0e16404c01b816f002a017c0278051088a3d12027c00b00ea240c02787b480cf174c29040378076019c38e80090a7e187c034870b0912012c09490130e161bdc02885c5006e05ca034c01500360b7403440378096020c809816f031e4acc385808f006e30cc3f181c50562000a033c03b2026012c0b781770012417438e803b2026012c01392b302de006c03381b9036e022409c808f00fe1c0418b90e517a208cc03c9277106d01e680987e30a42117403c408f8096404c38581da80ff121c38581ed0012074c11d905d0096019c044901302de06dc0dc871d002a063c9598c330cae01fc35f8521097219dc0c0407fa026030402540678076019a03cc4a3097238dc6ec8073889638ea033c00903a64174809804b02de1c2c37e853703c22cfa01dc0090076019a034c17107f207546fc40679f4e3b3c421405f8012002c83680a4802b002c809804b02de005401380090e16004c2c586f90dfa3e2424f814503a63e7476790c4809f006c80986c305a2147a025c05f0096013c004870b00aa151c2a686790df9013e004801b046e0b82025c0090026017c027801b05ba3f9c004870b00e6162c033804b00d101ce004800b20ba01a401d801480d30fec08d404f80e6017c034800b00fe013c7c48525044d013e004801b03a6013a039c05f00120c6438580730a9a1c040f688fc80e7004c004405f80e6017c00590130e7a1d1c6d8859f00ee259a039c05f00e637dc004801300be002c00d901300f229ec5988ba9041a174c5ac40798012004c02f800b003601e478d8999030901e60048013063221aa039c00b003641f202fc05f0012002c00d90130026266403986cb0132048c6dd4073811e002400985b30016006c8098413081a01cc091818b00f21e5c762902b141a2ca48fc8b3080e7103420a801b00e6027c52c4073858e025c20684130012004c2d9800b00e6055c80b876c80e70b1c206901300e5017e004800b2026017c0488389082a103404c809f058e02cc0ab807380e602a483440b39b6a33c46d98261062e36ba054c00b0036404c76d874f04ba2a9c1be876c813f002c1c48009002616cc17f801b20261c2c948927314f61cfc6da8db3150a0c2c1a98edb14a629ac21282e90bb2149c102409980360b4439e874700ee29fa048c05f01220b4416380978bee2cc439f874f1679024600d8a590e8e295a039c01b202629cc1688ba880bf006c005901302460024678805f00e609846d7831d062e096a039c01b202601e43a3805b14ae) (ReplayFast.packedGroup 6 0x23a037c09301323652032c0bd00c9019e04384ef018d018e1dd80d721f205ca021c36f0e2211fc021406183f61a8a025c1591716148a01cc11903820062006c185001a00e4033807f00960614090804f8b5e006407f92b500c211fc071828e8073019c03f804b0b5e061400c8121007212f423f91d48073019c0c2804f007201bc16e8063120501be018804d9fce03e201cc031030a0484027804b014203a4037806711aa01fc04b809d00723e94025806100ce061403f81070f6a048470c84e101d222fc3f980f9009a0c8c054409d80fe012c0b785a70b5e1a7404f4039830a019c027812100fe012c45f80a101d201bc7878de9007201840b788d50b4e025c8ec85af013a09dc04fc2a5034d02760838cf9019a0cc46b7813704be084c6ee862d0b06117c0d884391c2901be03f804b23b212ac0b7818500ce23542d388bf0b5e0254018809f013a057c03785248143019c0258185024201fc00c91d5256a16bc028404f830a0484033807f0096006487c80e3009d027646b809d050d027e46b82870d2e3e0a04ec69703f9025e0b785af0b4a017a049c099034634b2025c09701260284092807f003200c4033809d013e0504025803b21f2131c88c884121320be2052c4c10075028604b81850142019c14b40a180fe025c87c81250032028403381948143019c04fc097024a387a04ec097024a061403f801907b210dc0bf90f908fe22a204bc00d0309024e387818500fe00647a5928b2272019c0258097015a11fc48b8093013a09fa04bc18500fe006408180970202179c08540978032258c081401b81f200643a187471fbe0fd41f980590d6a05a400d80c3014a21bc06240658076148473082911cf50066338801880b31cc41f5805900621d0c05c40638062039c168819680b703c4229850080b3404476d873107ce0fb40188747009a016c062816101a901363a1803180b2063c004873100620f9c274885f0356019476d837f20221d145cb8b7f009a2f02018c03102522cc2018c0090e1a01640c780630b2a0194018849f02aa0b8c26685b30cb100c602c818f00ca018c04f84e90062025a04fc00900b2018c032884703561d145cb8149030902761c180b4813306840a74037806e04aa00fc70f003d024638680a6811314cc0794079831e173a02cc079026603840048edb246e404402c8f211f8e127c0ec830f031101e6048813280c7026403c8009087a018c1bb873080f301e4004809d06520224149819881130194832808900ca414404e80650ce2019404f83950309027e03c810d00120264050852f07261bd4044870f013a0ca4349815b013e2adc35e81850396054c6c98d951b1a077c07e8113027a07fc041926c813f01e404e832902b6027c03240a180ca02843a28ade8143027409980790dea04341a7806500f20ca4174809d02b60ccc3e78eb5086a061204fc18502ba10d204ec0890121023e3b484570df10226032819b001101e60478099011213a4387834100f24154032408980ca02247f0408f811e02668428064811f023c04bd05100c9023e04780918b1a0192047c06509d241cc03281930a2606143a28edb108e016c5bf8ab723b62cc2044c11700ff02bc0c240798e720196004808910be022404f80cf00ca048c03f80910c2a02841a680788113033c06c806500fe02240478edb0e9e025c048811d21e1023e067808900ca01fc0ab80d90142072c0b791f880d3074c34540658262023c0348065014203642f3807880d301a4098808e80d3036403480799db6025a034c07900d2027c2e6925880f3136403280a1013e14d425185090a42390404e8d5d01623f9c0484065819e036405781270e1e027c29a861b00ca13243a7859d0ade02240a38051012203bc0a8816305de3d643ee883500f21ad422840798122026404f807903ba08042d48e53087649ba032c0cf02ce027c032874f0122092476d80970d660d7c29a870f015e167430d8151013203bc41287dd0f8e20d48088079040216a427282a280cb027c387808f01b2179404b80cf015e162c03241278e7e023a04fc1270132027c09a808f246a1cc404483f107e63b6c04880a1012e17e406783890d9d04d63938008824f04d409380a102623cd404741358012049c0508edb012e022404f874f01221f548088078824f0ca40c78131024e023a098c73f01b1049e76d8fdf20221af40b840ff9c2634e40d18e1e81ab02fc054804d0185034e85b905d03f61a7a05cc1ab014b1d1c05240b38e62002204ac4ab124100b623f8141005a0a5a049c02d0a321b4c2a6814100b63f5c7e88127097e00ac0cf4041897e00aa016c6d3070611fc01683d90106038c0b58f1110be1f0a016c02d0106038c0b58f1110be0022016c6d30706146423f802d0a9a11cc020817b065a04c468240419fa21b4c1c1847f0a9a11cc093894b097e016c015804a805b1b4c016838308fe024c10d8cf1008236ec06a85510a9a0f14131847300b604d42b0804b0b0202e440b84d90fea245c227849881271b4c28c847f02f60cb46828cff0c16016a016c6d30a3211fc677847f0a320f8404180e302da061c6cf85a5005a04f47754043a5be024a016c51908fe0f840c38d9f0a9a367404180e302da00b40b58da1027602cc7888ff1039a15440bc82570a1613640218d990abe365c25f846508ee))) (q (q (ReplayFast.packedGroup 6 0x19442f0800b8cf6253c01740099db6224c3a7847d0e1a002471182150df90026044869d00f600b4063806704da014a001c003000f001c39380f8800f001c07c800500b200342c58068800f03e43a18151000a0e0c008870d00b2037c028802b0032072c79d92b502d6022c3a380bf018a030400386f5021a077c6ca81ff07ee3bb4089926c800f00440d4805907ba0f040194005807a00140048007001a0c3c00580f90e1a109402e843d0a5a151c495816900ee14442b6400b8e860e2407d400985f203e2003d107000b00140e580af000a001c0a6835a800f073c002c009000e1c3c29780050b9a23542ac807d08620e8c057800f0849001600480050016004c861863e8027004c59c8138802711f407c400b8026001a004c007000a10dc14b852f027e004c1c84007904e005421b82970076131c88c800b015e00140048105003a06bc0034015807a209c07080350076002c07c874f08fa388c002810501c20082005c03d0015001e01d81450146011a002c015003603e402c800d0e1a001401d800b08fa01dc76d874f000e4a6c2a48523004205d40a28e250cfd008602880270d6e0252003c0f900b2002c76d8077007600347eb8507097213b40d9909f004e0442002c015003603e402c800d0e1a00440e480050042008c01280290106001c00c804f07ee38648ea850d0f16154a014c1b30305009602c800d0392007c0e580070e9e060c2a48110804303e400a8059001a072400d801d013601148ec807701f21cc40d6804b0fe500760148024802b006c07c8059001a1c3400e8039068a008400a403981f21c3402c801d0e9e3b6c00680350a9201947de80e4806b10dc35b88d4803b072c02f401b81f2004402c925300361cc2008c039002241b4004800c8023007400880df0e2201d401a800280730044020807501be1c4401c404180820bcc175800c8083012400e843d01c605bc85f918d0696151c3e1403581fa034a008c011003a01242d780410032072c01a800d219a0bcc21e86c9084a201c02180630a8e0f3201ac0410069004600e80490b5e010400c9225001a476445f816f08de026c2d2807d0106072c08a80110d32025a01ac03520d9012600e800280830074020800306de02ca020c00d0316002a01ec05901f1007600e8030807316e482e4035a0ba0384040401da46e03e200dc18f0035004e00280f8800f1c3c2d28056800b0014018874702c1001600e8031002612542d880070a0e001439881ad02ed001602c800d092a007c23785b10e1e006495a81cb0c6200141fb850d033a041402a401d8062001c00980590a0e14ec29e86f9006a000c35785a5003900d6018802b8e8e01da00ec49509a6189c26740139db600c400987430235004e01885150a1e1d040354011831e06140028519021d002e0b78002800b01bc86f4003803a00ac01a85190396000c006800508d60614005803b0022004c23f829701be00dc3498631108e14c406484ab012100de0b08fc3097200ba009c01d001600ec0028003001a072c01580350a32006407b80130a5a3f0c24f8145034e1a3c0c04013801a11ac8ad85190c6200dc06f811f1d2a011a008c00b030a000c0068035005611ac00281cb0a32007400c801101ee456c0098945006e21040848906802700ec006852d1f86127c14e814503c60604046840080230074005803b030a0014001800d039600ac01a851908fe241c42080b70a5a3f0c24f8571098a060404284b4801706140018035005611ac00281cb0a32006402f820308fe03dc8ad8f4102110016001800d005600d40a180610c05000e01a802b00160044351802b006a1464002847f0396000c101814a800700ac01a800b00221a8c001401185e618e402d4003806a00ac28c80050016140400e803b002611fc0e58011005e000a009c4b900823e740784011801600d4002847f039600ac28c8019002201243498865068e0b2a005c6e300b600ac0768035000a11fc0e58519003a14b4096800b07ce2104483801100062322002c1cb006a00ac00e801901ee01e401c83e706860cf4026818d007a18e429688410c06002c07a8dc1000a391c281812f002203744eb857d0025013601581cb003203dc01c80350c72007401d84a30396006407b802b00720cf41a183e7006a146429680710a6214fc2a288410c060e9c036804d120e029426580d108f638dc2818072809b00740014039803a00e400180390032072c07b802b009a165c024c035003a00ac351803b03961464024404d806a007401c802b0d4600ec0e5801901ee146429680498092436c4834049806a007401586a30076072c28c80190aae436c0f184c5097200bc02c81a5248d00e601a802b01561a4a01ac1cb003221ec386801d006a02dc6374035806a13cc637870d0db600747c98840806b1c44015801d0176167c6408c36805b00b402481f10eb900b62688299085100ae004800d039601fc3868019003a013410c8039011220840188185000e00b406f869d00561ae430d81e30b4100ae386869d005611fc29884ab0122245c0de831d006901fe00c821900720ff41fd82b704f5002602c8008809b00ec05e8364803b06440e5849b0e1e0074339866b00320864018804d0195007600e80ed0b5603ac24a8016803b0c54250801d00fe0bd421e407f8e1e146424d812d1ef6) (ReplayFast.packedGroup 2 0x2c845400d8d160c4c01b4009800601dc23e88c88003000c03b8edb08fa001c4498009000205f430084da8013000c02c800501be11f438680af000e00242ce831501b6072437c8017003e1a74255823f02ed00260018edb11261d3c02c800501be01dc23e870d015e001c008803b0d3a00240dd872f007e)) (q (ReplayFast.packedGroup 1 0x11f40b280ae8003000c03b8edb08fa002400083db11f900060048003015e1c340038001037e11ac0e180771db6001423e800b001a0b2401d400b8022) (ReplayFast.packedGroup 0 0x185006203e400180012536))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25157 : (runProg 6 (evenMask 217) (s25157,get4 s25157 0) p25157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h16 h32 h64 h72 h78 h96 h106 h111 h112 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25157 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3684,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,(R Z4959 u112 112),Z935,Z935⟩,⟨Z1605,Z6034,Z1605,Z1605⟩,⟨Z2455,(R (R Z7431 u16 16) u111 111),Z2455,Z2455⟩⟩,⟨⟨(R u65 Z208 65),Z4088,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1120,(R Z5179 u120 120),Z1120,Z1120⟩,⟨(R u68 Z1859 68),Z6394,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R Z7779 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R Z466 u42 42),Z4648,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1299,(R Z5481 u112 112),Z1299,Z1299⟩,⟨(R Z2027 u111 111),(R Z6788 u16 16),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨Z669,(R (R Z4806 u78 78) u112 112),Z669,Z669⟩,⟨Z1499,(R Z5736 u112 112),Z1499,Z1499⟩,⟨(R Z2264 u42 42),Z7112,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z5021,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1703 65),(R Z6174 u16 16),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z7451 u16 16),Z2560,Z2560⟩⟩,⟨⟨Z254,(R Z4174 u120 120),Z254,Z254⟩,⟨Z1153,Z5260,Z1153,Z1153⟩,⟨(R u117 Z1917 117),Z6486,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2807 53)⟩,⟨⟨Z535,(R Z4678 u120 120),Z535,Z535⟩,⟨(R Z1337 u122 122),Z5551,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),(R Z6860 u111 111),(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z724,(R Z4847 u78 78),Z724,Z724⟩,⟨(R u32 Z1516 32),(R Z5812 u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2321,(R (R Z7199 u16 16) u111 111),Z2321,Z2321⟩,Z3467⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3806,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),Z5061,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1787,Z6266,Z1787,Z1787⟩,⟨(R Z2661 u123 123),(R (R Z7476 u16 16) u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z327,(R Z4298 u120 120),Z327,Z327⟩,⟨Z1179,(R Z5308 u120 120),Z1179,Z1179⟩,⟨Z1965,Z6634,Z1965,Z1965⟩,Z2871⟩,⟨⟨(R u68 Z580 68),(R Z4745 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1379,Z5655,Z1379,Z1379⟩,⟨(R u106 Z2164 106),(R Z6942 u16 16),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u64 Z3278 64)⟩,⟨⟨(R Z754 u111 111),(R (R Z4876 u78 78) u112 112),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u32 Z1556 32),(R (R Z5843 u112 112) u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2362,(R (R Z7304 u16 16) u111 111),Z2362,Z2362⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3882,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,(R Z5131 u112 112),Z1088,Z1088⟩,⟨(R u4 Z1822 4),(R Z6322 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z7648,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4506,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1234 u72 72) u96 96) u120 120),(R Z5401 u112 112),(R (R (R Z1234 u72 72) u96 96) u120 120),(R (R (R Z1234 u72 72) u96 96) u120 120)⟩,⟨Z1986,Z6694,Z1986,Z1986⟩,(R u121 Z2943 121)⟩,⟨⟨Z639,(R Z4775 u78 78),Z639,Z639⟩,⟨Z1450,(R Z5703 u120 120),Z1450,Z1450⟩,⟨Z2196,(R Z7031 u111 111),Z2196,Z2196⟩,Z3353⟩,⟨⟨Z873,(R (R Z4900 u78 78) u120 120),Z873,Z873⟩,⟨Z1572,Z5966,Z1572,Z1572⟩,⟨Z2407,(R Z7407 u16 16),Z2407,Z2407⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,(R Z4972 u112 112),Z942,Z942⟩,⟨(R u32 Z1611 32),Z6054,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u64 Z2460 64),(R Z7438 u16 16),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4106 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1124,Z5208,Z1124,Z1124⟩,⟨(R u68 Z1864 68),Z6426,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),(R Z7791 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z493,(R Z4656 u112 112),Z493,Z493⟩,⟨Z1310,(R Z5492 u112 112),Z1310,Z1310⟩,⟨Z2032,(R Z6803 u111 111),Z2032,Z2032⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z675 u16 16),(R Z4812 u78 78),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u32 Z1503 32),(R Z5789 u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u106 Z2270 106),(R Z7134 u111 111),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z5029 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1724,Z6210,Z1724,Z1724⟩,⟨Z2602,(R Z7456 u16 16),Z2602,Z2602⟩⟩,⟨⟨(R Z277 u72 72),Z4198,(R Z277 u72 72),(R Z277 u72 72)⟩,⟨Z1160,Z5266,Z1160,Z1160⟩,⟨Z1939,Z6538,Z1939,Z1939⟩,(R u53 Z2817 53)⟩,⟨⟨Z543,(R Z4696 u120 120),Z543,Z543⟩,⟨Z1341,(R Z5562 u120 120),Z1341,Z1341⟩,⟨(R u57 Z2095 57),Z6889,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 Z3221 64)⟩,⟨⟨Z732,(R (R Z4852 u78 78) u112 112),Z732,Z732⟩,⟨Z1531,(R (R Z5819 u112 112) u120 120),Z1531,Z1531⟩,⟨(R Z2342 u111 111),Z7261,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),Z5071,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1796,Z6278,Z1796,Z1796⟩,⟨Z2666,(R (R Z7483 u16 16) u111 111),Z2666,Z2666⟩⟩,⟨⟨(R Z332 u72 72),(R Z4342 u112 112),(R Z332 u72 72),(R Z332 u72 72)⟩,⟨Z1186,Z5329,Z1186,Z1186⟩,⟨Z1969,Z6654,Z1969,Z1969⟩,Z2878⟩,⟨⟨(R u68 Z587 68),(R Z4752 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1391 u123 123),Z5661,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u106 Z2171 106),Z6953,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u64 (R Z3285 u60 60) 64)⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u112 112),(R Z4882 u78 78),(R (R (R Z806 u72 72) u78 78) u112 112),(R (R (R Z806 u72 72) u78 78) u112 112)⟩,⟨(R u32 Z1560 32),(R (R Z5849 u112 112) u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2370 u42 42),Z7335,(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3982 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1104,(R Z5141 u112 112),Z1104,Z1104⟩,⟨(R u4 Z1831 4),(R Z6334 u16 16),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),Z7665,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4524,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),Z5422,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2001,(R Z6733 u16 16),Z2001,Z2001⟩,(R u57 Z2953 57)⟩,⟨⟨Z645,(R (R Z4780 u78 78) u120 120),Z645,Z645⟩,⟨Z1472,Z5719,Z1472,Z1472⟩,⟨Z2215,(R Z7068 u16 16),Z2215,Z2215⟩,Z3373⟩,⟨⟨Z885,Z4906,Z885,Z885⟩,⟨Z1593,Z5981,Z1593,Z1593⟩,⟨Z2411,(R Z7413 u16 16),Z2411,Z2411⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,Z4978,Z966,Z966⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6106,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u64 Z2468 64),(R Z7442 u16 16),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z237,Z4122,Z237,Z237⟩,⟨Z1128,Z5221,Z1128,Z1128⟩,⟨(R u117 Z1900 117),Z6453,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2763 53),(R Z7812 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z515,(R (R Z4660 u112 112) u120 120),Z515,Z515⟩,⟨Z1319,Z5521,Z1319,Z1319⟩,⟨Z2040,Z6823,Z2040,Z2040⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z716,(R (R Z4822 u78 78) u120 120),Z716,Z716⟩,⟨Z1507,Z5795,Z1507,Z1507⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z7191 u16 16),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3786,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z5035,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z1743 106),(R Z6222 u111 111),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2611 u122 122),(R Z7462 u16 16),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z301,Z4230,Z301,Z301⟩,⟨Z1164,(R Z5285 u112 112),Z1164,Z1164⟩,⟨Z1951,(R Z6558 u111 111),Z1951,Z1951⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z548 4),(R Z4716 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1363,(R (R Z5568 u112 112) u120 120),Z1363,Z1363⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6917 u16 16),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨Z737,(R Z4857 u78 78),Z737,Z737⟩,⟨(R (R Z1547 u78 78) u96 96),Z5826,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2347 u111 111),(R Z7295 u16 16),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3861,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 Z1058 117),(R Z5095 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1805,(R Z6298 u16 16),Z1805,Z1805⟩,⟨Z2673,Z7576,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z341 4),Z4374,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1197 32),Z5352,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1973,(R Z6664 u111 111),Z1973,Z1973⟩,(R u57 Z2919 57)⟩,⟨⟨Z599,(R Z4759 u78 78),Z599,Z599⟩,⟨Z1422,(R Z5683 u120 120),Z1422,Z1422⟩,⟨(R u106 Z2180 106),Z6995,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3327⟩,⟨⟨Z811,(R (R Z4887 u78 78) u112 112),Z811,Z811⟩,⟨Z1564,(R Z5859 u120 120),Z1564,Z1564⟩,⟨Z2382,Z7357,Z2382,Z2382⟩,Z3575⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u72 72),(R Z4008 u78 78),(R (R u68 Z174 68) u72 72),(R (R u68 Z174 68) u72 72)⟩,⟨Z1110,Z5164,Z1110,Z1110⟩,⟨(R u4 Z1837 4),(R Z6342 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),(R Z7682 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4540 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5430,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2009,(R Z6764 u16 16),Z2009,Z2009⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z649 u78 78),(R Z4793 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1478,Z5724,Z1478,Z1478⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z7073 u16 16),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3380⟩,⟨⟨Z895,(R Z4914 u112 112),Z895,Z895⟩,⟨Z1597,Z5990,Z1597,Z1597⟩,⟨Z2415,(R (R Z7420 u16 16) u111 111),Z2415,Z2415⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,Z5004,Z970,Z970⟩,⟨(R u1 Z1663 1),Z6150,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7447 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z249,Z4148,Z249,Z249⟩,⟨Z1137,Z5234,Z1137,Z1137⟩,⟨(R u117 Z1909 117),Z6474,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2787 117),(R Z7834 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z525,(R Z4671 u112 112),Z525,Z525⟩,⟨Z1326,(R Z5535 u112 112),Z1326,Z1326⟩,⟨Z2056,Z6842,Z2056,Z2056⟩,(R u64 Z3174 64)⟩,⟨⟨Z720,(R Z4841 u78 78),Z720,Z720⟩,⟨(R u32 Z1512 32),(R Z5800 u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2316,(R Z7195 u16 16),Z2316,Z2316⟩,Z3456⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3792,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5041 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1761,Z6238,Z1761,Z1761⟩,⟨Z2635,(R Z7470 u16 16),Z2635,Z2635⟩⟩,⟨⟨Z306,Z4246,Z306,Z306⟩,⟨Z1174,(R Z5296 u112 112),Z1174,Z1174⟩,⟨Z1961,Z6588,Z1961,Z1961⟩,(R u117 Z2845 117)⟩,⟨⟨(R u4 Z561 4),Z4732,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1370,(R Z5577 u120 120),Z1370,Z1370⟩,⟨(R u121 Z2125 121),(R Z6936 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z745,(R Z4871 u78 78),Z745,Z745⟩,⟨(R (R Z1552 u78 78) u96 96),Z5837,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2352,(R Z7299 u16 16),Z2352,Z2352⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3875,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),(R Z5111 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1815,(R Z6312 u16 16),Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z7637,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z387,Z4414,Z387,Z387⟩,⟨(R (R Z1229 u72 72) u96 96),Z5371,(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨Z1977,(R Z6678 u111 111),Z1977,Z1977⟩,(R u121 Z2939 121)⟩,⟨⟨Z615,(R Z4766 u78 78),Z615,Z615⟩,⟨(R u124 Z1435 124),(R (R Z5689 u112 112) u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z7013 u111 111),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,Z3339⟩,⟨⟨(R u65 Z845 65),(R Z4893 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1568,(R Z5871 u120 120),Z1568,Z1568⟩,⟨Z2403,(R Z7398 u16 16),Z2403,Z2403⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4036 u78 78) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1116,(R Z5172 u112 112),Z1116,Z1116⟩,⟨(R u68 Z1851 68),Z6370,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),Z7748,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z452,Z4604,Z452,Z452⟩,⟨(R u121 Z1279 121),Z5462,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2022,(R Z6783 u16 16),Z2022,Z2022⟩,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z659,(R Z4798 u78 78),Z659,Z659⟩,⟨Z1495,Z5731,Z1495,Z1495⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z7079 u16 16) u111 111),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3386⟩,⟨⟨Z911,(R Z4933 u120 120),Z911,Z911⟩,⟨(R Z1601 u96 96),Z6010,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2419,(R Z7425 u16 16),Z2419,Z2419⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,Z4960,Z938,Z938⟩,⟨(R u32 Z1607 32),(R Z6042 u16 16),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2456,(R Z7432 u16 16),Z2456,Z2456⟩⟩,⟨⟨(R u65 Z212 65),(R Z4093 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1121,(R Z5188 u120 120),Z1121,Z1121⟩,⟨(R u68 Z1860 68),Z6410,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),Z7783,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4650 u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1300,(R Z5484 u120 120),Z1300,Z1300⟩,⟨(R Z2028 u111 111),(R Z6789 u16 16),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z670,(R Z4808 u78 78),Z670,Z670⟩,⟨Z1500,(R Z5737 u112 112),Z1500,Z1500⟩,⟨(R (R Z2265 u42 42) u60 60),Z7124,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R Z5022 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1706,Z6182,Z1706,Z1706⟩,⟨Z2576,(R Z7453 u16 16),Z2576,Z2576⟩⟩,⟨⟨Z264,Z4182,Z264,Z264⟩,⟨Z1155,(R Z5261 u112 112),Z1155,Z1155⟩,⟨Z1924,Z6502,Z1924,Z1924⟩,(R u53 Z2808 53)⟩,⟨⟨Z538,Z4686,Z538,Z538⟩,⟨(R Z1338 u122 122),(R Z5552 u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R Z2081 u72 72) u112 112) u120 120),(R Z6871 u111 111),(R (R (R Z2081 u72 72) u112 112) u120 120),(R (R (R Z2081 u72 72) u112 112) u120 120)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z725,(R Z4848 u78 78),Z725,Z725⟩,⟨Z1517,(R Z5813 u120 120),Z1517,Z1517⟩,⟨Z2326,(R Z7200 u16 16),Z2326,Z2326⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3809,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z5065,Z1023,Z1023⟩,⟨Z1788,Z6270,Z1788,Z1788⟩,⟨Z2662,(R Z7477 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R Z328 u72 72),Z4310,(R Z328 u72 72),(R Z328 u72 72)⟩,⟨Z1181,(R Z5309 u120 120),Z1181,Z1181⟩,⟨Z1966,Z6638,Z1966,Z1966⟩,(R u64 Z2873 64)⟩,⟨⟨(R u68 Z581 68),(R (R Z4747 u78 78) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1384,(R Z5656 u112 112),Z1384,Z1384⟩,⟨(R u106 Z2166 106),(R (R Z6943 u16 16) u111 111),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨(R Z755 u111 111),(R Z4877 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u32 Z1557 32),(R Z5845 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2363,(R Z7305 u16 16),Z2363,Z2363⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3885,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1093,Z5133,Z1093,Z1093⟩,⟨(R u4 Z1825 4),(R Z6326 u16 16),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R Z7649 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4510,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R Z5402 u112 112),Z1235,Z1235⟩,⟨Z1990,(R Z6716 u16 16),Z1990,Z1990⟩,(R u121 Z2944 121)⟩,⟨⟨Z640,(R Z4776 u78 78),Z640,Z640⟩,⟨Z1469,(R Z5704 u120 120),Z1469,Z1469⟩,⟨Z2198,(R Z7038 u16 16),Z2198,Z2198⟩,Z3355⟩,⟨⟨Z877,(R Z4903 u78 78),Z877,Z877⟩,⟨Z1590,(R Z5970 u16 16),Z1590,Z1590⟩,⟨Z2408,(R (R Z7408 u16 16) u111 111),Z2408,Z2408⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,Z4973,Z954,Z954⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6078,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u64 Z2462 64),(R Z7439 u16 16),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4108 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1125,Z5214,Z1125,Z1125⟩,⟨(R u53 Z1874 53),Z6428,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),Z7797,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z503,(R (R Z4657 u112 112) u120 120),Z503,Z503⟩,⟨Z1315,(R Z5493 u112 112),Z1315,Z1315⟩,⟨Z2033,Z6818,Z2033,Z2033⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z676 u16 16),(R Z4818 u78 78),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u32 Z1504 32),Z5790,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z7141,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),Z5030,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1734 u42 42),Z6212,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2607 u122 122),(R Z7457 u16 16),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R (R Z280 u72 72) u78 78),Z4212,(R (R Z280 u72 72) u78 78),(R (R Z280 u72 72) u78 78)⟩,⟨Z1161,Z5277,Z1161,Z1161⟩,⟨Z1942,Z6546,Z1942,Z1942⟩,(R u53 Z2818 53)⟩,⟨⟨Z544,Z4702,Z544,Z544⟩,⟨Z1347,Z5564,Z1347,Z1347⟩,⟨(R u57 Z2100 57),(R Z6898 u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3237⟩,⟨⟨Z733,(R Z4853 u78 78),Z733,Z733⟩,⟨Z1533,(R Z5821 u112 112),Z1533,Z1533⟩,⟨(R Z2344 u111 111),(R Z7275 u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3835,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),Z5072,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1797,Z6280,Z1797,Z1797⟩,⟨Z2667,(R (R Z7486 u16 16) u111 111),Z2667,Z2667⟩⟩,⟨⟨Z333,(R Z4354 u120 120),Z333,Z333⟩,⟨(R u32 Z1191 32),(R Z5333 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1970,Z6656,Z1970,Z1970⟩,(R u64 Z2879 64)⟩,⟨⟨(R u68 Z589 68),(R Z4753 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1393 u123 123),(R Z5673 u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u106 Z2173 106),(R Z6956 u111 111),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3317⟩,⟨⟨(R (R (R (R Z808 u72 72) u78 78) u96 96) u112 112),(R (R Z4883 u78 78) u112 112),(R (R (R (R Z808 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z808 u72 72) u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1561 32),(R Z5852 u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2374 u42 42),Z7336,(R Z2374 u42 42),(R Z2374 u42 42)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3984 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1105,(R Z5144 u120 120),Z1105,Z1105⟩,⟨(R u4 Z1833 4),(R Z6336 u16 16),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z7667,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4528 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z5423,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2003,Z6737,Z2003,Z2003⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z646 u78 78),(R Z4784 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1473,Z5720,Z1473,Z1473⟩,⟨Z2219,(R Z7070 u16 16),Z2219,Z2219⟩,Z3375⟩,⟨⟨Z887,Z4907,Z887,Z887⟩,⟨Z1594,Z5982,Z1594,Z1594⟩,⟨Z2412,(R Z7414 u16 16),Z2412,Z2412⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,Z4991,Z967,Z967⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z6110 u16 16),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u64 Z2471 64),(R Z7444 u16 16),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z242,Z4124,Z242,Z242⟩,⟨Z1129,Z5227,Z1129,Z1129⟩,⟨(R u117 Z1903 117),Z6462,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),(R Z7820 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z517,(R Z4668 u112 112),Z517,Z517⟩,⟨Z1320,(R Z5525 u112 112),Z1320,Z1320⟩,⟨Z2042,Z6825,Z2042,Z2042⟩,Z3158⟩,⟨⟨Z717,(R Z4824 u78 78),Z717,Z717⟩,⟨Z1508,(R Z5796 u112 112),Z1508,Z1508⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z7192 u16 16),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3787,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5037 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z1746 106),Z6226,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2613,(R Z7463 u16 16),Z2613,Z2613⟩⟩,⟨⟨Z302,Z4234,Z302,Z302⟩,⟨Z1165,(R Z5288 u120 120),Z1165,Z1165⟩,⟨Z1954,Z6578,Z1954,Z1954⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z554 4),(R Z4718 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1364,(R Z5570 u112 112),Z1364,Z1364⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6920,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z739,(R Z4858 u78 78),Z739,Z739⟩,⟨(R Z1548 u96 96),Z5827,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2348,(R Z7296 u16 16),Z2348,Z2348⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3866,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R Z5098 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1808,(R Z6302 u16 16),Z1808,Z1808⟩,⟨(R Z2692 u60 60),(R Z7602 u111 111),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z346 4),Z4380,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1198,(R Z5356 u112 112),Z1198,Z1198⟩,⟨Z1974,Z6666,Z1974,Z1974⟩,(R u57 Z2920 57)⟩,⟨⟨Z602,(R (R Z4761 u78 78) u112 112),Z602,Z602⟩,⟨(R u124 Z1424 124),Z5685,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z7006 u111 111),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3331⟩,⟨⟨(R u1 Z814 1),(R (R Z4888 u78 78) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1565,(R Z5864 u120 120),Z1565,Z1565⟩,⟨(R u106 Z2391 106),(R Z7359 u111 111),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3577⟩⟩,⟨⟨⟨Z175,(R (R Z4022 u78 78) u112 112),Z175,Z175⟩,⟨Z1113,(R Z5165 u112 112),Z1113,Z1113⟩,⟨(R u4 Z1838 4),Z6350,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),(R Z7702 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z436,Z4546,Z436,Z436⟩,⟨(R u121 Z1274 121),(R Z5450 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2010,Z6768,Z2010,Z2010⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z650 u78 78),(R Z4794 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1479,(R Z5725 u112 112),Z1479,Z1479⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z7076 u16 16),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3382⟩,⟨⟨Z899,(R Z4917 u120 120),Z899,Z899⟩,⟨Z1598,Z5994,Z1598,Z1598⟩,⟨Z2416,(R Z7421 u16 16),Z2416,Z2416⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R Z5005 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1689 65),Z6154,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7448 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z250,Z4156,Z250,Z250⟩,⟨Z1141,Z5247,Z1141,Z1141⟩,⟨(R u117 Z1911 117),Z6477,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2788 117),(R Z7837 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z526,(R Z4672 u112 112),Z526,Z526⟩,⟨Z1328,(R Z5538 u120 120),Z1328,Z1328⟩,⟨Z2057,Z6843,Z2057,Z2057⟩,Z3183⟩,⟨⟨Z721,(R (R Z4842 u78 78) u112 112),Z721,Z721⟩,⟨(R u32 Z1513 32),(R Z5801 u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2318,(R Z7196 u16 16),Z2318,Z2318⟩,Z3458⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3800,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z5045,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1765,Z6246,Z1765,Z1765⟩,⟨Z2639,(R (R Z7471 u16 16) u111 111),Z2639,Z2639⟩⟩,⟨⟨Z307,Z4250,Z307,Z307⟩,⟨Z1175,(R Z5297 u112 112),Z1175,Z1175⟩,⟨Z1962,(R Z6590 u111 111),Z1962,Z1962⟩,(R u117 Z2846 117)⟩,⟨⟨(R u4 Z566 4),(R Z4740 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1372,(R Z5582 u120 120),Z1372,Z1372⟩,⟨(R u121 Z2126 121),(R Z6937 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 Z3272 64)⟩,⟨⟨Z748,(R (R Z4872 u78 78) u120 120),Z748,Z748⟩,⟨Z1553,(R (R Z5839 u112 112) u120 120),Z1553,Z1553⟩,⟨Z2356,(R Z7301 u16 16),Z2356,Z2356⟩,Z3528⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3878,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),Z5113,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1816,(R Z6314 u16 16),Z1816,Z1816⟩,⟨(R u53 Z2729 53),(R Z7640 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4418,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1231 u72 72) u120 120),(R Z5386 u120 120),(R (R Z1231 u72 72) u120 120),(R (R Z1231 u72 72) u120 120)⟩,⟨Z1981,(R Z6680 u111 111),Z1981,Z1981⟩,(R u121 Z2940 121)⟩,⟨⟨Z621,(R Z4767 u78 78),Z621,Z621⟩,⟨(R u124 Z1436 124),(R Z5691 u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z7019 u111 111),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3341⟩,⟨⟨(R u65 Z849 65),(R (R Z4894 u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1569,Z5954,Z1569,Z1569⟩,⟨Z2404,(R Z7400 u16 16),Z2404,Z2404⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4042 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1117,(R (R Z5174 u112 112) u120 120),Z1117,Z1117⟩,⟨(R u68 Z1853 68),Z6378,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),Z7755,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z461,(R Z4608 u120 120),Z461,Z461⟩,⟨(R u121 Z1280 121),Z5463,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2024 u111 111),(R Z6784 u16 16),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z660,(R Z4802 u78 78),Z660,Z660⟩,⟨Z1496,(R Z5732 u112 112),Z1496,Z1496⟩,⟨Z2242,(R Z7080 u16 16),Z2242,Z2242⟩,Z3388⟩,⟨⟨Z913,Z4936,Z913,Z913⟩,⟨(R Z1602 u96 96),Z6014,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2420,(R Z7428 u16 16),Z2420,Z2420⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,(R Z4962 u120 120),Z940,Z940⟩,⟨(R u32 Z1608 32),(R Z6044 u16 16),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u64 Z2457 64),(R Z7434 u16 16),(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4094 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1122,(R Z5189 u120 120),Z1122,Z1122⟩,⟨(R u68 Z1862 68),Z6414,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),(R Z7784 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4652 u112 112),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1302,Z5487,Z1302,Z1302⟩,⟨(R Z2029 u111 111),(R (R Z6790 u16 16) u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z671,(R (R Z4809 u78 78) u120 120),Z671,Z671⟩,⟨(R u32 Z1501 32),(R Z5748 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2266 u42 42) u60 60),Z7131,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R Z5025 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1712,Z6186,Z1712,Z1712⟩,⟨Z2582,(R Z7454 u16 16),Z2582,Z2582⟩⟩,⟨⟨(R (R Z275 u72 72) u78 78),Z4186,(R (R Z275 u72 72) u78 78),(R (R Z275 u72 72) u78 78)⟩,⟨Z1157,Z5263,Z1157,Z1157⟩,⟨Z1935,Z6510,Z1935,Z1935⟩,(R u53 Z2809 53)⟩,⟨⟨Z540,Z4690,Z540,Z540⟩,⟨(R Z1339 u122 122),Z5558,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R Z6878 u111 111),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z728 u16 16),(R Z4850 u78 78),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1518,(R Z5817 u112 112),Z1518,Z1518⟩,⟨Z2328,Z7232,Z2328,Z2328⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3823,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5066 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1789,Z6272,Z1789,Z1789⟩,⟨(R Z2663 u123 123),(R Z7479 u16 16),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z329 u72 72),Z4328,(R Z329 u72 72),(R Z329 u72 72)⟩,⟨Z1182,Z5313,Z1182,Z1182⟩,⟨Z1967,(R Z6642 u111 111),Z1967,Z1967⟩,(R u64 Z2876 64)⟩,⟨⟨(R u68 Z583 68),(R Z4750 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1389 u123 123),Z5657,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u106 Z2167 106),(R Z6944 u16 16),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R Z756 u111 111),(R (R Z4879 u78 78) u120 120),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u32 Z1558 32),(R Z5846 u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2364,Z7320,Z2364,Z2364⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3888,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1098,(R Z5134 u120 120),Z1098,Z1098⟩,⟨(R u4 Z1827 4),(R Z6328 u16 16),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R Z7657 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4512,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z5408 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1995,Z6719,Z1995,Z1995⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z641,(R (R Z4777 u78 78) u112 112),Z641,Z641⟩,⟨Z1470,Z5717,Z1470,Z1470⟩,⟨Z2207,(R Z7053 u16 16),Z2207,Z2207⟩,Z3359⟩,⟨⟨Z879,Z4904,Z879,Z879⟩,⟨Z1591,Z5974,Z1591,Z1591⟩,⟨Z2409,(R Z7409 u16 16),Z2409,Z2409⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R Z4975 u120 120),Z961,Z961⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6080,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2465,(R Z7440 u16 16),Z2465,Z2465⟩⟩,⟨⟨Z225,Z4114,Z225,Z225⟩,⟨Z1126,(R Z5215 u112 112),Z1126,Z1126⟩,⟨(R u53 Z1879 53),Z6442,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),(R Z7800 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z512,(R (R Z4658 u112 112) u120 120),Z512,Z512⟩,⟨Z1316,(R Z5504 u120 120),Z1316,Z1316⟩,⟨Z2036,Z6819,Z2036,Z2036⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z678 u16 16),(R (R Z4819 u78 78) u112 112),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1505,(R Z5792 u120 120),Z1505,Z1505⟩,⟨(R u124 Z2276 124),(R Z7173 u16 16),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3775,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z5032 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1735,Z6214,Z1735,Z1735⟩,⟨(R Z2608 u122 122),(R (R Z7458 u16 16) u111 111),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z281,Z4220,Z281,Z281⟩,⟨Z1162,(R Z5278 u112 112),Z1162,Z1162⟩,⟨Z1948,Z6554,Z1948,Z1948⟩,(R u53 Z2819 53)⟩,⟨⟨Z545,Z4704,Z545,Z545⟩,⟨Z1349,Z5565,Z1349,Z1349⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6902 u16 16),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨Z734,(R Z4854 u78 78),Z734,Z734⟩,⟨Z1535,(R Z5822 u112 112),Z1535,Z1535⟩,⟨(R Z2345 u111 111),(R Z7280 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3496⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3837,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),Z5074,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1802,(R Z6282 u111 111),Z1802,Z1802⟩,⟨Z2669,Z7502,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z335 4),(R Z4356 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1192,(R Z5336 u120 120),Z1192,Z1192⟩,⟨Z1971,Z6658,Z1971,Z1971⟩,Z2882⟩,⟨⟨(R u68 Z590 68),(R Z4754 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1394,(R Z5676 u120 120),Z1394,Z1394⟩,⟨(R u106 Z2175 106),Z6976,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3319⟩,⟨⟨(R (R (R Z809 u72 72) u96 96) u112 112),(R (R Z4884 u78 78) u112 112),(R (R (R Z809 u72 72) u96 96) u112 112),(R (R (R Z809 u72 72) u96 96) u112 112)⟩,⟨(R u32 Z1562 32),(R Z5853 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u106 Z2379 106),Z7349,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3994 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1107,Z5157,Z1107,Z1107⟩,⟨(R u4 Z1834 4),(R (R Z6338 u16 16) u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),(R Z7675 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4536,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R Z5424 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2004,(R Z6745 u111 111),Z2004,Z2004⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z647 u78 78),(R Z4785 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1474,(R Z5721 u120 120),Z1474,Z1474⟩,⟨Z2224,(R Z7071 u16 16),Z2224,Z2224⟩,Z3376⟩,⟨⟨Z888,Z4912,Z888,Z888⟩,⟨Z1595,Z5983,Z1595,Z1595⟩,⟨Z2413,(R Z7418 u16 16),Z2413,Z2413⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3727,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z968,(R Z4995 u112 112),Z968,Z968⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6142,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7445 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z243,Z4130,Z243,Z243⟩,⟨Z1134,(R Z5228 u112 112),Z1134,Z1134⟩,⟨(R u117 Z1905 117),Z6466,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2785 117),(R Z7824 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z519,(R Z4669 u112 112),Z519,Z519⟩,⟨Z1322,(R Z5528 u120 120),Z1322,Z1322⟩,⟨Z2044,Z6835,Z2044,Z2044⟩,(R u64 Z3170 64)⟩,⟨⟨Z718,(R Z4825 u78 78),Z718,Z718⟩,⟨Z1510,(R Z5797 u112 112),Z1510,Z1510⟩,⟨Z2295,(R Z7193 u16 16),Z2295,Z2295⟩,Z3445⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3789,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5038 u112 112) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z1749 106),(R Z6234 u16 16),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2623,(R Z7464 u16 16),Z2623,Z2623⟩⟩,⟨⟨Z303,(R Z4238 u120 120),Z303,Z303⟩,⟨Z1169,(R Z5293 u112 112),Z1169,Z1169⟩,⟨Z1955,Z6580,Z1955,Z1955⟩,(R u117 Z2843 117)⟩,⟨⟨(R u4 Z555 4),(R Z4720 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1367,(R Z5571 u112 112),Z1367,Z1367⟩,⟨(R u121 Z2121 121),(R Z6933 u16 16),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3266 64)⟩,⟨⟨Z742,(R Z4868 u78 78),Z742,Z742⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5833 u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2350,(R Z7297 u16 16),Z2350,Z2350⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3868,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),Z5107,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1813,(R Z6306 u16 16),Z1813,Z1813⟩,⟨(R u124 Z2694 124),(R Z7615 u111 111),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4394 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1202 32),(R Z5366 u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1975,Z6668,Z1975,Z1975⟩,(R u57 Z2928 57)⟩,⟨⟨Z603,(R Z4763 u78 78),Z603,Z603⟩,⟨(R u124 Z1429 124),Z5686,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R (R u106 Z2185 106) u122 122),Z7009,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,Z3335⟩,⟨⟨(R u65 Z840 65),(R (R Z4890 u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1566,(R Z5865 u120 120),Z1566,Z1566⟩,⟨(R (R Z2398 u78 78) u112 112),Z7366,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4024 u78 78) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1114,(R Z5168 u120 120),Z1114,Z1114⟩,⟨Z1839,Z6354,Z1839,Z1839⟩,⟨(R u117 Z2745 117),(R Z7727 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z440,Z4552,Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z5457 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2013,(R Z6781 u16 16),Z2013,Z2013⟩,(R u57 Z3015 57)⟩,⟨⟨Z657,(R (R Z4795 u78 78) u120 120),Z657,Z657⟩,⟨Z1481,(R Z5728 u120 120),Z1481,Z1481⟩,⟨(R Z2239 u123 123),(R Z7077 u16 16),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3384⟩,⟨⟨Z901,Z4923,Z901,Z901⟩,⟨Z1599,Z6002,Z1599,Z1599⟩,⟨Z2417,(R Z7423 u16 16),Z2417,Z2417⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R Z5008 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1698 65),(R Z6158 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7449 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z251,(R Z4162 u112 112),Z251,Z251⟩,⟨Z1146,(R Z5251 u112 112),Z1146,Z1146⟩,⟨(R u117 Z1913 117),Z6480,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2789 117)⟩,⟨⟨Z531,Z4674,Z531,Z531⟩,⟨Z1331,Z5540,Z1331,Z1331⟩,⟨(R (R Z2078 u72 72) u112 112),(R Z6845 u111 111),(R (R Z2078 u72 72) u112 112),(R (R Z2078 u72 72) u112 112)⟩,Z3204⟩,⟨⟨Z722,(R Z4844 u78 78),Z722,Z722⟩,⟨(R u32 Z1514 32),Z5802,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2319,(R Z7197 u16 16),Z2319,Z2319⟩,Z3462⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5052 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1771,Z6254,Z1771,Z1771⟩,⟨Z2649,(R Z7474 u16 16),Z2649,Z2649⟩⟩,⟨⟨Z321,Z4252,Z321,Z321⟩,⟨Z1177,(R Z5303 u120 120),Z1177,Z1177⟩,⟨Z1963,Z6608,Z1963,Z1963⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z574 68),(R Z4743 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1373,(R Z5583 u120 120),Z1373,Z1373⟩,⟨(R u121 Z2128 121),(R Z6940 u16 16),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨Z752,(R Z4874 u78 78),Z752,Z752⟩,⟨(R u32 Z1554 32),(R Z5841 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2357,(R Z7302 u16 16),Z2357,Z2357⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3880,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),Z5127,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1817,(R Z6316 u16 16),Z1817,Z1817⟩,⟨(R u53 Z2731 53),Z7644,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4486 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),(R Z5393 u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩,⟨Z1982,(R Z6690 u111 111),Z1982,Z1982⟩,(R u121 Z2941 121)⟩,⟨⟨Z637,(R Z4772 u78 78),Z637,Z637⟩,⟨(R Z1441 u96 96),(R Z5692 u112 112),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2189,(R Z7024 u111 111),Z2189,Z2189⟩,Z3351⟩,⟨⟨(R u65 Z851 65),(R Z4897 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1570,Z5958,Z1570,Z1570⟩,⟨Z2405,(R Z7401 u16 16),Z2405,Z2405⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4046 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1118,(R Z5176 u112 112),Z1118,Z1118⟩,⟨(R u68 Z1854 68),Z6380,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),(R Z7756 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z462 u42 42),Z4618,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1282,(R Z5474 u112 112),Z1282,Z1282⟩,⟨(R Z2025 u111 111),(R Z6785 u16 16),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z661,(R Z4804 u78 78),Z661,Z661⟩,⟨Z1497,(R Z5733 u112 112),Z1497,Z1497⟩,⟨Z2247,Z7107,Z2247,Z2247⟩,Z3390⟩,⟨⟨Z914,(R Z4945 u112 112),Z914,Z914⟩,⟨(R Z1603 u96 96),(R Z6018 u111 111),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2421,(R Z7429 u16 16),Z2421,Z2421⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,Z4965,Z941,Z941⟩,⟨(R u64 (R u32 Z1610 32) 64),Z6050,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2459,(R Z7435 u16 16),Z2459,Z2459⟩⟩,⟨⟨(R u65 Z214 65),(R Z4096 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1123,(R Z5204 u120 120),Z1123,Z1123⟩,⟨(R u68 Z1863 68),Z6422,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2757 53),Z7787,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4654 u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1305,(R (R Z5490 u112 112) u120 120),Z1305,Z1305⟩,⟨Z2030,(R Z6791 u16 16),Z2030,Z2030⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z672,(R Z4811 u78 78),Z672,Z672⟩,⟨(R u32 Z1502 32),(R Z5749 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2268 u42 42) u60 60),Z7132,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z5028,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1715,Z6206,Z1715,Z1715⟩,⟨Z2598,(R Z7455 u16 16),Z2598,Z2598⟩⟩,⟨⟨(R (R Z276 u72 72) u78 78),Z4188,(R (R Z276 u72 72) u78 78),(R (R Z276 u72 72) u78 78)⟩,⟨Z1158,(R Z5264 u120 120),Z1158,Z1158⟩,⟨Z1937,Z6512,Z1937,Z1937⟩,(R u53 Z2810 53)⟩,⟨⟨Z541,(R Z4694 u120 120),Z541,Z541⟩,⟨(R Z1340 u122 122),(R Z5559 u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2083,(R Z6886 u16 16),Z2083,Z2083⟩,Z3211⟩,⟨⟨(R Z729 u16 16),(R Z4851 u78 78),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1519,(R Z5818 u112 112),Z1519,Z1519⟩,⟨Z2330,Z7251,Z2330,Z2330⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3829,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),Z5068,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1790,Z6274,Z1790,Z1790⟩,⟨(R Z2665 u123 123),(R (R Z7480 u16 16) u111 111),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z330 u72 72),Z4336,(R Z330 u72 72),(R Z330 u72 72)⟩,⟨(R u32 Z1184 32),(R Z5323 u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1968,Z6646,Z1968,Z1968⟩,(R u64 Z2877 64)⟩,⟨⟨(R u68 Z586 68),(R Z4751 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1390 u123 123),(R Z5659 u120 120),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u106 Z2169 106),Z6947,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u96 96),(R Z4881 u78 78),(R (R (R Z805 u72 72) u78 78) u96 96),(R (R (R Z805 u72 72) u78 78) u96 96)⟩,⟨(R u32 Z1559 32),(R (R Z5848 u112 112) u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2368,Z7332,Z2368,Z2368⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3974 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1100,Z5137,Z1100,Z1100⟩,⟨(R u4 Z1828 4),(R Z6330 u16 16),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z7661,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4520,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z5414 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1998,Z6725,Z1998,Z1998⟩,(R u57 Z2951 57)⟩,⟨⟨Z644,(R Z4779 u78 78),Z644,Z644⟩,⟨Z1471,(R Z5718 u112 112),Z1471,Z1471⟩,⟨Z2210,Z7057,Z2210,Z2210⟩,Z3372⟩,⟨⟨Z882,Z4905,Z882,Z882⟩,⟨Z1592,Z5978,Z1592,Z1592⟩,⟨Z2410,(R Z7412 u16 16),Z2410,Z2410⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z964,Z4977,Z964,Z964⟩,⟨(R u32 Z1617 32),(R Z6090 u111 111),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u64 Z2466 64),(R (R Z7441 u16 16) u111 111),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z228,Z4120,Z228,Z228⟩,⟨Z1127,(R Z5218 u120 120),Z1127,Z1127⟩,⟨(R u53 Z1885 53),Z6450,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),(R Z7805 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z514,(R (R Z4659 u112 112) u120 120),Z514,Z514⟩,⟨Z1317,(R Z5505 u120 120),Z1317,Z1317⟩,⟨Z2038,Z6820,Z2038,Z2038⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z705,(R Z4820 u78 78),Z705,Z705⟩,⟨Z1506,Z5794,Z1506,Z1506⟩,⟨(R u124 Z2278 124),(R Z7190 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3778,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),Z5034,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1738 u42 42),Z6218,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2609,(R Z7459 u16 16),Z2609,Z2609⟩⟩,⟨⟨Z291,(R Z4226 u112 112),Z291,Z291⟩,⟨Z1163,Z5283,Z1163,Z1163⟩,⟨Z1949,Z6556,Z1949,Z1949⟩,(R u53 Z2820 53)⟩,⟨⟨Z546,(R Z4714 u120 120),Z546,Z546⟩,⟨Z1358,(R Z5567 u112 112),Z1358,Z1358⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6914 u111 111),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z736,(R (R Z4855 u78 78) u120 120),Z736,Z736⟩,⟨Z1544,(R Z5824 u120 120),Z1544,Z1544⟩,⟨Z2346,(R Z7293 u16 16),Z2346,Z2346⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3854,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1056 117),Z5086,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1803,(R Z6294 u16 16),Z1803,Z1803⟩,⟨Z2672,Z7572,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z340 4),Z4362,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1196 32),Z5338,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1972,(R Z6662 u111 111),Z1972,Z1972⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z592 68),(R Z4757 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1395 32),(R Z5680 u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u106 Z2177 106),(R Z6989 u111 111),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3321⟩,⟨⟨(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),(R (R (R Z4885 u78 78) u112 112) u120 120),(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1563 32),Z5855,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u106 Z2380 106),Z7356,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4006 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1108,(R Z5158 u112 112),Z1108,Z1108⟩,⟨(R u4 Z1836 4),(R (R Z6340 u16 16) u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z7676,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4538 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5429,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2007,(R Z6749 u16 16),Z2007,Z2007⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z648 u78 78),(R (R Z4792 u78 78) u112 112),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1476,Z5723,Z1476,Z1476⟩,⟨Z2230,(R Z7072 u16 16),Z2230,Z2230⟩,Z3378⟩,⟨⟨Z890,Z4913,Z890,Z890⟩,⟨Z1596,Z5986,Z1596,Z1596⟩,⟨Z2414,(R Z7419 u16 16),Z2414,Z2414⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,Z5003,Z969,Z969⟩,⟨Z1659,Z6146,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7446 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z248,Z4134,Z248,Z248⟩,⟨Z1135,(R Z5231 u120 120),Z1135,Z1135⟩,⟨(R u117 Z1907 117),Z6470,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2786 117),(R Z7827 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z523,(R Z4670 u112 112),Z523,Z523⟩,⟨Z1325,Z5533,Z1325,Z1325⟩,⟨Z2052,(R Z6836 u111 111),Z2052,Z2052⟩,(R u64 Z3171 64)⟩,⟨⟨Z719,(R Z4838 u78 78),Z719,Z719⟩,⟨(R u32 Z1511 32),(R (R Z5798 u112 112) u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2299,(R Z7194 u16 16),Z2299,Z2299⟩,Z3451⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3791,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5040 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z1755 106),(R Z6236 u16 16),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2634,(R (R Z7465 u16 16) u111 111),Z2634,Z2634⟩⟩,⟨⟨Z304,(R Z4240 u120 120),Z304,Z304⟩,⟨Z1172,(R (R Z5294 u112 112) u120 120),Z1172,Z1172⟩,⟨Z1957,Z6586,Z1957,Z1957⟩,(R u117 Z2844 117)⟩,⟨⟨(R u4 Z560 4),Z4730,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1368,(R Z5573 u120 120),Z1368,Z1368⟩,⟨(R u121 Z2123 121),(R Z6934 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 Z3267 64)⟩,⟨⟨Z743,(R (R Z4869 u78 78) u112 112),Z743,Z743⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5834 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2351,(R Z7298 u16 16),Z2351,Z2351⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),(R Z5108 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1814,(R Z6310 u16 16),Z1814,Z1814⟩,⟨(R Z2715 u120 120),Z7633,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4406 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1209,(R Z5369 u120 120),Z1209,Z1209⟩,⟨Z1976,Z6674,Z1976,Z1976⟩,(R u57 Z2929 57)⟩,⟨⟨Z609,(R (R Z4764 u78 78) u120 120),Z609,Z609⟩,⟨(R u124 Z1430 124),(R Z5687 u112 112),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R u106 Z2186 106) u122 122),Z7010,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3337⟩,⟨⟨(R u65 Z843 65),(R Z4892 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1567,Z5868,Z1567,Z1567⟩,⟨Z2402,(R Z7367 u111 111),Z2402,Z2402⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4034 u78 78) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1115,Z5171,Z1115,Z1115⟩,⟨(R u68 Z1848 68),Z6362,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),Z7737,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z446,(R Z4596 u112 112),Z446,Z446⟩,⟨(R u121 Z1277 121),(R Z5460 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2016,(R Z6782 u16 16),Z2016,Z2016⟩,(R u124 Z3098 124)⟩,⟨⟨Z658,(R Z4797 u78 78),Z658,Z658⟩,⟨Z1485,Z5730,Z1485,Z1485⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z7078 u16 16),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3385⟩,⟨⟨Z908,(R Z4930 u112 112),Z908,Z908⟩,⟨(R Z1600 u96 96),Z6006,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2418,(R Z7424 u16 16),Z2418,Z2418⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z5011,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1700 65),Z6170,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7450 u16 16) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z253,Z4170,Z253,Z253⟩,⟨Z1151,(R Z5254 u120 120),Z1151,Z1151⟩,⟨(R u117 Z1914 117),(R Z6482 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2806⟩,⟨⟨Z532,Z4676,Z532,Z532⟩,⟨(R Z1336 u122 122),Z5541,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2079 u72 72) u120 120),Z6852,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z723,(R (R Z4845 u78 78) u120 120),Z723,Z723⟩,⟨(R u32 Z1515 32),Z5806,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2320,(R Z7198 u16 16),Z2320,Z2320⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3803,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5053 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1782,Z6260,Z1782,Z1782⟩,⟨(R Z2660 u123 123),(R Z7475 u16 16),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z323,(R Z4286 u112 112),Z323,Z323⟩,⟨Z1178,Z5305,Z1178,Z1178⟩,⟨Z1964,Z6630,Z1964,Z1964⟩,(R u117 Z2848 117)⟩,⟨⟨(R u68 Z577 68),(R (R Z4744 u78 78) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1375,Z5586,Z1375,Z1375⟩,⟨(R u106 Z2163 106),(R Z6941 u16 16),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨(R Z753 u111 111),(R Z4875 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u32 Z1555 32),(R Z5842 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2358,(R Z7303 u16 16),Z2358,Z2358⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3881,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1076,Z5129,Z1076,Z1076⟩,⟨Z1818,(R Z6318 u16 16),Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z7646,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4498 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1233 u72 72) u96 96) u120 120),(R (R Z5399 u112 112) u120 120),(R (R (R Z1233 u72 72) u96 96) u120 120),(R (R (R Z1233 u72 72) u96 96) u120 120)⟩,⟨Z1984,(R Z6692 u111 111),Z1984,Z1984⟩,(R u121 Z2942 121)⟩,⟨⟨Z638,(R Z4773 u78 78),Z638,Z638⟩,⟨Z1447,(R Z5694 u120 120),Z1447,Z1447⟩,⟨Z2194,(R Z7028 u111 111),Z2194,Z2194⟩,Z3352⟩,⟨⟨Z859,(R (R Z4899 u78 78) u120 120),Z859,Z859⟩,⟨Z1571,Z5962,Z1571,Z1571⟩,⟨Z2406,(R Z7402 u16 16),Z2406,Z2406⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4080,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1119,(R Z5177 u112 112),Z1119,Z1119⟩,⟨(R u68 Z1857 68),(R Z6390 u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),Z7757,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4646,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1288,Z5476,Z1288,Z1288⟩,⟨Z2026,(R Z6787 u16 16),Z2026,Z2026⟩,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z662,(R Z4805 u78 78),Z662,Z662⟩,⟨Z1498,(R (R Z5734 u112 112) u120 120),Z1498,Z1498⟩,⟨(R (R Z2263 u42 42) u60 60),Z7108,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,Z3412⟩,⟨⟨Z917,Z4952,Z917,Z917⟩,⟨(R Z1604 u96 96),Z6022,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2426,(R Z7430 u16 16),Z2426,Z2426⟩,Z3683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25157 ok25157)
