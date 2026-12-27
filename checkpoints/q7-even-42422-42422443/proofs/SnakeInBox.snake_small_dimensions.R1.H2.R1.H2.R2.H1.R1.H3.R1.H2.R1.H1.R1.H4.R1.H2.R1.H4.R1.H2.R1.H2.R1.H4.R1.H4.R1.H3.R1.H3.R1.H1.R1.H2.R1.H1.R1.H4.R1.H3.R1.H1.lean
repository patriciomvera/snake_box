import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s29759 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309887) (lf 90117) (lf 90117)) (node (lf 3825606697) (lf 1135033558995271782) (lf 3825606697) (lf 3825606697)) (node (lf 5436448781) (lf 927843783054819386) (lf 5436448781) (lf 5436448781)) (node (lf 1958115) (lf 84671790792716) (lf 1958115) (lf 1958115))) (node (node (lf 1384601) (lf 3482023) (lf 1384601) (lf 1384601)) (node (lf 8781442908838841073806) (lf 117660227125306) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134154915823764) (lf 1144031961552732246) (lf 134154915823764) (lf 134154915823764)) (node (lf 1085498367650955440) (lf 6789194534027151147028) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403094675) (lf 837764097616855084) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 783720896786710572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402715) (lf 720657310883774484) (lf 8389402715) (lf 8389402715)) (node (lf 136905775456473) (lf 7231952429390097743908) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111055) (lf 138547391594550) (lf 10403111055) (lf 10403111055)) (node (lf 103366442483872) (lf 1008901980485795886) (lf 103366442483872) (lf 103366442483872)) (node (lf 134705812644005) (lf 1022424879901212728) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326223) (lf 14898937918) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 11543461932) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967751) (lf 9371954898024021098554) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693645) (lf 103363488743436) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 11879686289) (lf 16643981388) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881991) (lf 1144046255204073562) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 91269531746326) (lf 2023603) (lf 2023603))) (node (node (lf 12147957909) (lf 95666571755566) (lf 12147957909) (lf 12147957909)) (node (lf 16711622825) (lf 837764094731173932) (lf 16711622825) (lf 16711622825)) (node (lf 12913288357932669026382) (lf 1044959918186889238) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 1007707) (lf 96768163708966) (lf 1007707) (lf 1007707))) (node (node (lf 1297089471455625232) (lf 1135009369739460666) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98530627489893313900199942) (lf 98962086740020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 12617474108) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277083) (lf 127557845188696) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1220741) (lf 3490139) (lf 1220741) (lf 1220741)) (node (lf 33538124849165) (lf 126455514972206) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418185) (lf 1026943867054456908) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735143) (lf 87970459942926) (lf 8523735143) (lf 8523735143))) (node (node (lf 13892722831) (lf 11678048302) (lf 13892722831) (lf 13892722831)) (node (lf 1482805) (lf 131955757547606) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 9298240003512342544486) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 90170288537626) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410069) (lf 1144009971924451374) (lf 3825410069) (lf 3825410069)) (node (lf 9224218816401005428890) (lf 9371954890327439704108) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332689952801) (lf 10738229280) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093884496544902529086) (lf 8191201142220318539824) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528894341157) (lf 1008919575154917454) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 9298194940028278063156) (lf 5436416071) (lf 5436416071)) (node (lf 136904835916005) (lf 1022431477910601798) (lf 136904835916005) (lf 136904835916005)) (lf 3309863))) (node (node (node (lf 204817) (lf 3457383) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (node (lf 1080987069898621072) (lf 9298122896727891165262) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1974385) (lf 1044913185855356942) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 15301640197) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 139653010145376) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272265) (lf 1022425976460066828) (lf 15101272265) (lf 15101272265)) (node (lf 8523800631) (lf 8191291205416773091360) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 1144013270459334708) (lf 1269787) (lf 1269787)) (node (lf 1135011022429913260) (lf 1135002771930923054) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 124805710331942) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 114361557975096) (lf 3383707) (lf 3383707))) (node (node (lf 127004935774371) (lf 1080987064797626464) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564335817) (lf 1135020364117164086) (lf 14564335817) (lf 14564335817)) (node (lf 8855486620552901755048) (lf 1044959923018727518) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424567)))) (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (node (lf 11879653543) (lf 1144046255673950320) (lf 11879653543) (lf 11879653543)) (node (lf 44535523139599) (lf 1144016568389828666) (lf 44535523139599) (lf 44535523139599)) (node (lf 1859787) (lf 6789140486433576091660) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 3473779) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 9371981935014948159574) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 101165002326036) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1026915281966759980) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 783720899202629676) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 1022435872601735188) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 103365099356196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 87971266216078) (lf 102263507484730) (lf 87971266216078) (lf 87971266216078)) (node (lf 13624713411) (lf 1144009971320176686) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 1022439173552586808) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277077) (lf 8560226106682844512324) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 136350985551916) (lf 12550774955) (lf 12550774955)) (node (lf 113813078204559) (lf 9372080998813587701818) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315497005) (lf 107761535320076) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686353) (lf 13825163342) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 9298185957018279116896) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 7674674279463350894614) (lf 1859795) (lf 1859795))) (node (node (lf 10256777027746147745798) (lf 927837189676056622) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638710399019) (lf 1144008871808434220) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101321423) (lf 1022408385213284378) (lf 15101321423) (lf 15101321423)) (node (lf 2056379) (lf 846767993571999782) (lf 2056379) (lf 2056379))) (node (node (lf 1843361) (lf 8926216268) (lf 1843361) (lf 1843361)) (node (lf 118211393167559) (lf 8412553066105004310580) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243941) (lf 124808529051710) (lf 62129454243941) (lf 62129454243941)) (lf 3277089))) (node (node (node (lf 188423) (lf 3244383) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 139649654702126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553901350691461164236816) (lf 1035953265466703948) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735087) (lf 90169483231246) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842263877932630150) (lf 12483338298) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 15033172058) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691792317210438467608) (lf 9372081028500401651824) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072821) (lf 936833390257618970) (lf 2072821) (lf 2072821))) (node (node (lf 5973155865) (lf 98964972716084) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860085) (lf 9372080991117006307372) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332287299617) (lf 1022420480512458788) (lf 53332287299617) (lf 53332287299617)) (node (lf 1148555360443678942) (lf 11811668016) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 125905692598437) (lf 1144027564110495822) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286981) (lf 102259682132022) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404841) (lf 15235334214) (lf 132506789404841) (lf 132506789404841)) (lf 3457325))) (node (node (node (lf 79791760605869320014184452) (lf 3260777) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 13825065014) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728707) (lf 1135020364117262414) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 114358739402766) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 16107217008) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 138553766936676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711884953) (lf 1044959917515800588) (lf 16711884953) (lf 16711884953)) (node (lf 17114800375) (lf 122056528871456) (lf 17114800375) (lf 17114800375))) (node (node (lf 1270064574753816586) (lf 117656670355510) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 69823216672815) (lf 8264979110216524578862) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876195) (lf 1022431475763118118) (lf 1876195) (lf 1876195)) (node (lf 3260681) (lf 12616974396) (lf 3260681) (lf 3260681))) (node (node (lf 8486285992611741450374) (lf 1035953267547095140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 123151745499190) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 15571116136) (lf 909421) (lf 909421)) (lf 3227961)))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 12416524453) (lf 1144052852877934716) (lf 12416524453) (lf 12416524453)) (node (lf 52232104534087) (lf 8265105217603160948794) (lf 52232104534087) (lf 52232104534087)) (node (lf 1663147) (lf 8560036924712169029644) (lf 1663147) (lf 1663147))) (node (node (lf 5033385995) (lf 3408249) (lf 5033385995) (lf 5033385995)) (node (lf 11879702701) (lf 139650460008506) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 1080987063388209242) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 999880487445446676) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 1116987274514333740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511025036863824265240) (lf 8412526040109193527340) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690001999) (lf 1022401787874983958) (lf 53332690001999) (lf 53332690001999)) (node (lf 1121531563521933496) (lf 7674728330355460833316) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122056529330318) (lf 1026922978548154426) (lf 122056529330318) (lf 122056529330318)) (node (lf 1613893) (lf 9298194936729743179822) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 1022424880169648188) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211543) (lf 114362497499206) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3178841) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 11677384750) (lf 11745452171) (lf 11745452171)) (node (lf 8781587041621250719886) (lf 1080977167783411788) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484325) (lf 8191020979543525720078) (lf 16980484325) (lf 16980484325))) (node (node (lf 94567463469188) (lf 3473791) (lf 94567463469188) (lf 94567463469188)) (node (lf 3959857203) (lf 131955220676686) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 9371981940512506298464) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 936831191234363414) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 1026916381612605486) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 9298086849239174463532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114587343) (lf 1022435873004388378) (lf 17114587343) (lf 17114587343)) (node (lf 1139548161054703804) (lf 999890383050096678) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2617548835) (lf 126452897726540) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 1080962874132234292) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 811070) (lf 66528037642341) (lf 66528037642341)) (lf 3227941))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 113261777895476) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595473) (lf 1144039658134208588) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194319) (lf 7674638246268285353998) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288473615) (lf 622599) (lf 3288473615) (lf 3288473615)) (node (lf 93091568007182266614972436) (lf 16643981402) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101272279) (lf 1022399588180606988) (lf 15101272279) (lf 15101272279)) (node (lf 2007221) (lf 127553684439066) (lf 2007221) (lf 2007221))) (node (node (lf 14563877015) (lf 1026919680147488820) (lf 14563877015) (lf 14563877015)) (node (lf 12685107381) (lf 7896017207143898185774) (lf 12685107381) (lf 12685107381)) (node (lf 123709622460577) (lf 1022431475628900388) (lf 123709622460577) (lf 123709622460577)) (node (lf 1148555360443678942) (lf 118759067680816) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8412490009117514285188) (lf 125353251864666) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047159881) (lf 1080966172666970166) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388489) (lf 1044959922079203408) (lf 132506789388489) (lf 132506789388489)) (lf 3457327))) (node (node (node (lf 1646727) (lf 3457387) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 15301640246) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564352197) (lf 9371954909019137376334) (lf 14564352197) (lf 14564352197)) (node (lf 132507057856721) (lf 82473304375316) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14027071633) (lf 16912523388) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424645268) (lf 138553901154406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6376087627) (lf 1022408384407977998) (lf 6376087627) (lf 6376087627)) (node (lf 17114783959) (lf 8560036937906308562980) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627467) (lf 123154228576310) (lf 12550627467) (lf 12550627467)) (node (lf 12685090977) (lf 1144009971320061998) (lf 12685090977) (lf 12685090977)) (node (lf 1876069) (lf 15235072038) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 118759872987196) (lf 3195149) (lf 3195149))) (node (node (lf 1384489) (lf 1117018059967332359) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 1135030259721961526) (lf 13893197963) (lf 13893197963)) (node (lf 909355) (lf 6493893502061884063756) (lf 909355) (lf 909355)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 102266124582956) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929465358) (lf 1135009369000984634) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 96766418878476) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 16174686383) (lf 15033172044) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151126) (lf 1135032458745249882) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007219) (lf 122055723565076) (lf 2007219) (lf 2007219))) (node (node (lf 10182836929063844724740) (lf 810743599364210734) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622761) (lf 94564040228908) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451415) (lf 1022425977131155478) (lf 69825364451415) (lf 69825364451415)) (node (lf 1121530463204868280) (lf 122056797306916) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1297089471455625232) (lf 1080966174076698682) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15369543875) (lf 9372080992216517935150) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 1022439173821022268) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326231) (lf 8560289163674697580624) (lf 3326231) (lf 3326231)))) (node (node (node (lf 172037) (lf 3293529) (lf 172037) (lf 172037)) (node (lf 33538393350181) (lf 117659421818926) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 123151745499212) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 82472901722126) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961593089371192508422) (lf 136348368306183) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12148170899) (lf 14362034262) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 9371981942711529554020) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566565) (lf 114359276273686) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797335) (lf 1135002772535476270) (lf 2214797335) (lf 2214797335)) (node (lf 103916399583387) (lf 1135001672419590188) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510338129) (lf 1022425977802244128) (lf 6510338129) (lf 6510338129)) (node (lf 2089087) (lf 6936804530807277813808) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 138547391594572) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 9298167918430513791028) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642281) (lf 1022431477776384068) (lf 66528037642281) (lf 66528037642281)) (lf 3162407))) (node (node (node (lf 204807) (lf 3539301) (lf 204807) (lf 204807)) (node (lf 8707655931444491223180) (lf 125356405981236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322158224) (lf 1144046255204073548) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16040911023) (lf 8560117990604973473806) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 1089626) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740181) (lf 126458870415456) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930391) (lf 1022408384273760268) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 101165807632416) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458905) (lf 1116991672560844852) (lf 12416458905) (lf 12416458905)) (node (lf 12685058221) (lf 1008901980485500974) (lf 12685058221) (lf 12685058221)) (node (lf 123709957996704) (lf 15235055652) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293443) (lf 936849882932035640) (lf 3293443) (lf 3293443))) (node (node (lf 56628540203047) (lf 139646903238746) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 123151745384502) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 1022439175700070488) (lf 136905372803273) (lf 136905372803273)) (lf 3375413))) (node (node (node (lf 1646725) (lf 3375473) (lf 1646725) (lf 1646725)) (node (lf 131403519221927) (lf 16912449590) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443449493) (lf 9372081009808703979598) (lf 16443449493) (lf 16443449493)) (node (lf 1085498367919587536) (lf 8560027921910960783380) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1543675923) (lf 17046757502) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 139654083887216) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232909905947) (lf 1022435872199081998) (lf 52232909905947) (lf 52232909905947)) (node (lf 13872496543863466164312) (lf 8191147092427720228900) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966595739) (lf 126452897726518) (lf 14966595739) (lf 14966595739)) (node (lf 12617973936) (lf 9298086850338686091310) (lf 12617973936) (lf 12617973936)) (node (lf 107598678076773038304280644) (lf 15235153968) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 13288128574) (lf 3162383) (lf 3162383))) (node (node (lf 7046766631) (lf 1144039658738401380) (lf 7046766631) (lf 7046766631)) (node (lf 5167996997) (lf 1144040757645852726) (lf 5167996997) (lf 5167996997)) (node (lf 1941731) (lf 81373255860236) (lf 1941731) (lf 1941731)) (lf 3522875))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 7046832169) (lf 1144040758115811430) (lf 7046832169) (lf 7046832169)) (node (lf 5167947789) (lf 1008908577555447866) (lf 5167947789) (lf 5167947789)) (node (lf 2056431) (lf 6493974566855176880140) (lf 2056431) (lf 2056431))) (node (node (lf 1646745) (lf 3359091) (lf 1646745) (lf 1646745)) (node (lf 1071953480082866318) (lf 12482986042) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1098997070428668052) (lf 8855446079352376918102) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1085497268139327664) (lf 6936768486617095995412) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013707411) (lf 94566926090284) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 6862972516317008347180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389353549) (lf 1022408384810631188) (lf 8389353549) (lf 8389353549)) (node (lf 136905775456441) (lf 101166076067876) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14966546583) (lf 138547525812278) (lf 14966546583) (lf 14966546583)) (node (lf 1597507) (lf 1035923578652672046) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 1022425979412856888) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178773) (lf 15570108478) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 3959775267) (lf 123156845821996) (lf 3959775267) (lf 3959775267)) (node (lf 114912858267791) (lf 8486529196882861523002) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693613) (lf 936825693676224524) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624369291) (lf 3441021) (lf 13624369291) (lf 13624369291)) (node (lf 16174686381) (lf 16912449612) (lf 16174686381) (lf 16174686381)) (node (lf 135804653084887) (lf 1144052852273938522) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 6789194535126662774806) (lf 2056419) (lf 2056419))) (node (node (lf 810731505810817156) (lf 837765197128482862) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622809) (lf 8264979109117012951084) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 16845553686) (lf 140202833862871) (lf 140202833862871)) (node (lf 1007675) (lf 828753595062485030) (lf 1007675) (lf 1007675))) (node (node (lf 1319065) (lf 1144016568860000314) (lf 1319065) (lf 1319065)) (node (lf 98531217785703672605851654) (lf 1144013269854765108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 16845865020) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178785) (lf 127558247841886) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1351813) (lf 3178845) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 131953073193006) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192781) (lf 1035951066443415628) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 6936714440123032567822) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745222795) (lf 12080685108) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286629) (lf 136353804124246) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348809) (lf 9372026979807314968678) (lf 53332287348809) (lf 53332287348809)) (node (lf 2040053) (lf 96767358402586) (lf 2040053) (lf 2040053))) (node (node (lf 5972893717) (lf 98964972421172) (lf 5972893717) (lf 5972893717)) (node (lf 1126002723126591642) (lf 9298185928430976794668) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288977) (lf 15235022880) (lf 6510288977) (lf 6510288977)) (node (lf 14093884496544902398014) (lf 8560136023695180660784) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88253503491431971867082756) (lf 1026933973798649934) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286983) (lf 9371981916323250487348) (lf 5973286983) (lf 5973286983)) (node (lf 128108608659657) (lf 1022435875957178438) (lf 128108608659657) (lf 128108608659657)) (lf 3375405))) (node (node (node (lf 335889) (lf 3506535) (lf 335889) (lf 335889)) (node (lf 26941189349415) (lf 139650057355316) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 9371909873022863589454) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 9529966606) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715087) (lf 15301910628) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025317) (lf 126459138850916) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711950553) (lf 1022431474018287628) (lf 16711950553) (lf 16711950553)) (node (lf 7986798679) (lf 114359947362336) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707987) (lf 102263507337270) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576148527) (lf 1144009971319881774) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 137999849865254) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 122058139484216) (lf 3178761) (lf 3178761))) (node (node (lf 127005338443943) (lf 1135030260326170720) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638077641) (lf 117653784674358) (lf 15638077641) (lf 15638077641)) (node (lf 9150634525732254580904) (lf 14898978910) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473719)))) (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 1135043454465704056) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784583) (lf 8265069188806141919290) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859755) (lf 7674584201973245181964) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 3539315) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688749) (lf 131953878499386) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106587159) (lf 9298239994716249522262) (lf 48934106587159) (lf 48934106587159)) (node (lf 974899) (lf 8560136008302017871892) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1035922481221517356) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 8855220876281263800364) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690034775) (lf 1022439171136667668) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905641107641) (lf 936838887815757860) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 999887088542466190) (lf 927843786745823290) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13624729795) (lf 9298167915131978907694) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1044959920468590648) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293461) (lf 114362363281476) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 138550008840236) (lf 11611234443) (lf 11611234443)) (node (lf 122609439662223) (lf 1008919572671742028) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177957) (lf 114358605185036) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8855234388183685070992) (lf 123159127523406) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415255) (lf 9371972933313251541088) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 8560117995003019984918) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 963865986829303854) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638710399003) (lf 8265069181109560524844) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114603743) (lf 124804905025562) (lf 17114603743) (lf 17114603743)) (node (lf 2072701) (lf 103365233573926) (lf 2072701) (lf 2072701))) (node (node (lf 15100813465) (lf 125353251864652) (lf 15100813465) (lf 15100813465)) (node (lf 127008023060679) (lf 9371783757939645825076) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 124809065988158) (lf 66527500755045) (lf 66527500755045)) (lf 3326241))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 12080037940) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573321) (lf 1080989262411497548) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449731119) (lf 7674593210272011567118) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 12483354682) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 15301640282) (lf 64325524299797) (lf 64325524299797)) (node (lf 12691900403601495359512) (lf 127558583541864) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980549813) (lf 10335272986) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 1008905281503756340) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860077) (lf 810743594062610478) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025179345) (lf 124805576114212) (lf 123710025179345) (lf 123710025179345)) (node (lf 140204511772910) (lf 107763951239216) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 125906229469349) (lf 1135024762902249558) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028805) (lf 102260621656118) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915977) (lf 16845946950) (lf 136904835915977) (lf 136904835915977)) (lf 3522861))) (node (node (node (lf 1106053) (lf 3359083) (lf 1106053) (lf 1106053)) (node (lf 34637904994319) (lf 14362001462) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728659) (lf 1144027563506221134) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 118756785979406) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456909) (lf 16644087928) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 139653278580836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930377) (lf 15234859020) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130791) (lf 127554087092256) (lf 16712130791) (lf 16712130791))) (node (node (lf 1270064576834265106) (lf 117656804573238) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1432179320012849198) (lf 8412553062806469427246) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1892579) (lf 1022435873809694758) (lf 1892579) (lf 1892579)) (node (lf 3293449) (lf 107764756545596) (lf 3293449) (lf 3293449))) (node (node (lf 1035920284480454790) (lf 1035953267681312868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107537483) (lf 126450683035702) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 16846225512) (lf 892971) (lf 892971)) (lf 3277113)))) (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 15637749925) (lf 95669054717996) (lf 15637749925) (lf 15637749925)) (node (lf 52232104501263) (lf 8855401027962940342330) (lf 52232104501263) (lf 52232104501263)) (node (lf 9224444023323630321834) (lf 6789194529629104635916) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 132503030849709) (lf 13825065036) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470535) (lf 1135030259721961562) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056437) (lf 9932619796) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 1135001673023848492) (lf 1220629) (lf 1220629)) (node (lf 94300641405253634983526424) (lf 9371756731943835041836) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825498701911) (lf 1022407285433204758) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521802424) (lf 107763145932836) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 122056126677134) (lf 1026922978682372154) (lf 122056126677134) (lf 122056126677134)) (node (lf 11953832472922519257092) (lf 9371981913024715604014) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798886) (lf 1022425979681292348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227927) (lf 122059079008326) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 102266258800686) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092566125297806) (lf 1117005965339246668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906676909) (lf 8559955861018387841038) (lf 15906676909) (lf 15906676909))) (node (node (lf 94567664820356) (lf 3506559) (lf 94567664820356) (lf 94567664820356)) (node (lf 3959873587) (lf 136353267253326) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 9372026976508780085344) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389599349) (lf 999881586957074454) (lf 8389599349) (lf 8389599349))) (node (node (lf 963853893275631750) (lf 1035923580733145134) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665754) (lf 963864884297777196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621446862) (lf 1022439171539320858) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 139105000128700) (lf 11140579366) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 11208532131) (lf 131950321729612) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 1144013269854945332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 1859646) (lf 62129454227529) (lf 62129454227529)) (lf 3260709))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 117659824472116) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353737) (lf 1080990361923141708) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194287) (lf 8560081961807954444302) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957263) (lf 1105996) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 16912449626) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384969) (lf 1022401787203895308) (lf 14564384969) (lf 14564384969)) (node (lf 2023543) (lf 90170691190816) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 1035926879268028468) (lf 10805780629) (lf 10805780629)) (node (lf 12685107373) (lf 9371756733043346669614) (lf 12685107373) (lf 12685107373)) (node (lf 123709958062288) (lf 1022435873675477028) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162371) (lf 122057602613296) (lf 3162371) (lf 3162371))) (node (node (lf 8412526037914533249156) (lf 131950321729626) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 1135009369000722486) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388457) (lf 13959454800) (lf 132506789388457) (lf 132506789388457)) (lf 3522863))) (node (node (node (lf 1187973) (lf 3506539) (lf 1187973) (lf 1187973)) (node (lf 97318524510375) (lf 15435874358) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564352149) (lf 9298194954321929224270) (lf 14564352149) (lf 14564352149)) (node (lf 132507057856689) (lf 84672327663636) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14027202705) (lf 16912449543) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930791) (lf 139653412798566) (lf 34638441930791) (lf 34638441930791)) (node (lf 6376087579) (lf 1022420479036063758) (lf 6376087579) (lf 6376087579)) (node (lf 16577781975) (lf 91270471270436) (lf 16577781975) (lf 16577781975))) (node (node (lf 102264984453258) (lf 123154362794038) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685025441) (lf 7896134300734210031662) (lf 12685025441) (lf 12685025441)) (node (lf 57731139018789) (lf 16845684774) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244301) (lf 122058407919676) (lf 3244301) (lf 3244301))) (node (node (lf 2751782949) (lf 1135032459349426276) (lf 2751782949) (lf 2751782949)) (node (lf 113263322349706) (lf 1144037459110920246) (lf 113263322349706) (lf 113263322349706)) (node (lf 811051) (lf 6936615359831718608908) (lf 811051) (lf 811051)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 11543347244) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 1144016568389943354) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194637) (lf 7231952416195958210572) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403045515) (lf 3219847) (lf 10403045515) (lf 10403045515)) (node (lf 132503030849681) (lf 15301640268) (lf 132503030849681) (lf 132503030849681)) (node (lf 103367511432038939215052822) (lf 1135033558256894042) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056439) (lf 127553281785876) (lf 2056439) (lf 2056439))) (node (node (lf 1243022085866012676) (lf 95661135872005) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12416622745) (lf 1008900880973873196) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451407) (lf 1022431474689376278) (lf 69825364451407) (lf 69825364451407)) (node (lf 2056315) (lf 127554355527716) (lf 2056315) (lf 2056315))) (node (node (lf 158336117121048) (lf 1116994971095728186) (lf 158336117121048) (lf 158336117121048)) (node (lf 1026930679425286276) (lf 837768490630168628) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805189808295) (lf 1044959920737026108) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162395) (lf 122059750096976) (lf 3162395) (lf 3162395)))) (node (node (node (lf 303109) (lf 3342681) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 11677679662) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 125351037190220) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523751535) (lf 84671925010446) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961593105863866925062) (lf 138547391594503) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12550824099) (lf 123159664394326) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 9372026978707803340900) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566517) (lf 122055857782806) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 1135002772669693998) (lf 3825410071) (lf 3825410071)) (node (lf 1126003273486450858) (lf 1144008871808548908) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6510338081) (lf 1022431475360464928) (lf 6510338081) (lf 6510338081)) (node (lf 69826975096895) (lf 7231952435987167510576) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12013854883) (lf 139646903238732) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 9371954894725486215220) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 1044959921273897028) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211559))) (node (node (node (lf 335879) (lf 3359079) (lf 335879) (lf 335879)) (node (lf 8707709976289488486540) (lf 126455917625396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1080978823360086160) (lf 963883575995449422) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17114718415) (lf 101164599672846) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288604689) (lf 1106010) (lf 3288604689) (lf 3288604689)) (node (lf 103915996995733) (lf 131956428636256) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709622509721) (lf 1022418279878557708) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147447) (lf 103364830920736) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942553) (lf 1116991671687872519) (lf 14563942553) (lf 14563942553)) (node (lf 16980091061) (lf 1026916379263418414) (lf 16980091061) (lf 16980091061)) (node (lf 1013431976446263456) (lf 16845668388) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3416479) (lf 999900278654746680) (lf 3416479) (lf 3416479))) (node (node (lf 88858040197222780681601030) (lf 1026943869269082208) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 131948912148534) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803241) (lf 1044959922616074328) (lf 136905372803241) (lf 136905372803241)) (lf 3424565))) (node (node (node (lf 1253521) (lf 3408241) (lf 1253521) (lf 1253521)) (node (lf 131403384938639) (lf 17046683702) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443285653) (lf 1008923970718351446) (lf 16443285653) (lf 16443285653)) (node (lf 1085498367919587504) (lf 90169885884436) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1812111379) (lf 783720902088310828) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680279) (lf 138555109113976) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033349713947) (lf 1044959917650018318) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872496543863466164280) (lf 8560081973902582349860) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805764239) (lf 131950321729590) (lf 10805764239) (lf 10805764239)) (node (lf 12617973920) (lf 9371873826633658515502) (lf 12617973920) (lf 12617973920)) (node (lf 107598678076773038304280612) (lf 11812167728) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211535) (lf 999913472794427454) (lf 3211535) (lf 3211535))) (node (node (lf 3288670245) (lf 1080990363332509798) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 1144046255204073526) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 82472767504396) (lf 2056429) (lf 2056429)) (lf 3244349))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 7046897705) (lf 1144040758250029158) (lf 7046897705) (lf 7046897705)) (node (lf 7315496973) (lf 1026922976333365306) (lf 7315496973) (lf 7315496973)) (node (lf 1958091) (lf 7674566187574735667212) (lf 1958091) (lf 1958091))) (node (node (lf 1646761) (lf 3391859) (lf 1646761) (lf 1646761)) (node (lf 1071953480082833550) (lf 123157785346106) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134154513055892) (lf 9298167937122211463254) (lf 134154513055892) (lf 134154513055892)) (node (lf 974965) (lf 8191147083631627206676) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 94566926204972) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 783720898263105580) (lf 1515577) (lf 1515577)) (node (lf 8389402701) (lf 1022425976996937748) (lf 8389402701) (lf 8389402701)) (node (lf 136905775325369) (lf 846766894060372004) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14966546575) (lf 139646903238710) (lf 14966546575) (lf 14966546575)) (node (lf 4765294659) (lf 1080959575597465646) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 1022431476971077688) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195157) (lf 8560181070686570725444) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3260753) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 125355869110316) (lf 11745468587) (lf 11745468587)) (node (lf 122609573945487) (lf 9371972912422530613306) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389501005) (lf 999876089398935564) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833297) (lf 17046683724) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881943) (lf 8486529217773582450784) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 7674638250666331865110) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 837765192095219719) (lf 1237015) (lf 1237015)) (node (lf 1116994424494424216) (lf 8412553061706957799468) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101321431) (lf 1022405086678351898) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 7674674288259443916838) (lf 2072827) (lf 2072827))) (node (node (lf 15100813465) (lf 1144016568994218042) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821732469624815622) (lf 837768491838160948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 124807857881150) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211553))) (node (node (node (lf 1613957) (lf 3244381) (lf 1613957) (lf 1613957)) (node (lf 90673421184014633310388236) (lf 136351119769646) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 101553310987325458780586000) (lf 1080987063388209228) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449927727) (lf 8191093037137563779086) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892706443) (lf 12080701492) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 138552827412566) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769431) (lf 9372063008604333998182) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114357) (lf 103364428267546) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825475609) (lf 837768495663366196) (lf 3825475609) (lf 3825475609)) (node (lf 1548349) (lf 9298194935630231552044) (lf 1548349) (lf 1548349)) (node (lf 6510288929) (lf 16845635616) (lf 6510288929) (lf 6510288929)) (node (lf 14093884496544365527102) (lf 103365904662576) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274378863047984037892) (lf 1117005965339246599) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 9372026952319524274228) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803303) (lf 1022439174492110918) (lf 136905372803303) (lf 136905372803303)) (lf 3391789))) (node (node (node (lf 598033) (lf 3539303) (lf 598033) (lf 598033)) (node (lf 26941189349391) (lf 12482723894) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107619411) (lf 1008919572671840334) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992464) (lf 107761669537806) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456911) (lf 15301640199) (lf 11879456911) (lf 11879456911)) (node (lf 103915996881045) (lf 131956697071716) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272217) (lf 1022435872064864268) (lf 15101272217) (lf 15101272217)) (node (lf 7986798647) (lf 8191327234213792120864) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738707979) (lf 8926101558) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216705591) (lf 837765193303277614) (lf 69823216705591) (lf 69823216705591)) (node (lf 811075) (lf 1022425978204897318) (lf 811075) (lf 811075)) (node (lf 3211529) (lf 127555697705016) (lf 3211529) (lf 3211529))) (node (node (lf 127005338427555) (lf 1135030260460388448) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 1035945568885194806) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579047833768) (lf 15235530846) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3522871)))) (node (node (node (node (lf 286731) (lf 3162439) (lf 286731) (lf 286731)) (node (lf 15637749927) (lf 1144050653250650119) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 8855364999165921312826) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056395) (lf 90169349013516) (lf 2056395) (lf 2056395))) (node (node (lf 1812062219) (lf 3252619) (lf 1812062219) (lf 1812062219)) (node (lf 62125695688745) (lf 136351925076026) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232775721031) (lf 9372081014206750490710) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 103364025614356) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 1035922481355735084) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119913) (lf 9371729710346070769708) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690034767) (lf 1044959918052671508) (lf 53332690034767) (lf 53332690034767)) (node (lf 136904835801273) (lf 999889283538468900) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 122056529363094) (lf 102263507599418) (lf 122056529363094) (lf 122056529363094)) (node (lf 14161600707) (lf 9371954891426951331886) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 15235219512) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 127556503011396) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 139649520484396) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125297862) (lf 1026933971449659468) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980517101) (lf 122055186694156) (lf 16980517101) (lf 16980517101))) (node (node (lf 774698310208405636) (lf 3408255) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 125358150811726) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 8855473106447699329120) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 101165136543766) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044238889312262) (lf 1008901982968873006) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 33539064422427) (lf 8486430109994477797420) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967038159) (lf 1022425977399590938) (lf 14967038159) (lf 14967038159)) (node (lf 14020088513050675347516) (lf 882796790993633318) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15100813457) (lf 125353386082380) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151171) (lf 1008905279020564532) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642343) (lf 122052435230782) (lf 66528037642343) (lf 66528037642343)) (lf 3178789))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 102266661453876) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353743) (lf 1117018059967332428) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 8560036925811680657422) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 622597) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 15435874394) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048137830297584074776) (lf 1022395190134030348) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007269) (lf 114359544709146) (lf 2007269) (lf 2007269))) (node (node (lf 10805780631) (lf 1026919680013271092) (lf 10805780631) (lf 10805780631)) (node (lf 68723570810925) (lf 6862999539014284247086) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025179297) (lf 1022424878559035428) (lf 123710025179297) (lf 123710025179297)) (node (lf 140204511772894) (lf 108863462883376) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 125906229502117) (lf 1144031962157006934) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973352521) (lf 1008908577555300406) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915945) (lf 1022435876628267088) (lf 136904835915945) (lf 136904835915945)) (lf 3359023))) (node (node (node (lf 1187975) (lf 3391851) (lf 1187975) (lf 1187975)) (node (lf 34637770711055) (lf 737334) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 8855446074954330406990) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074417) (lf 122055320911886) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940557) (lf 16644104312) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 131956831289446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930329) (lf 16845471756) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130775) (lf 747687702258040868) (lf 16712130775) (lf 16712130775))) (node (node (lf 1270064576834265098) (lf 8926216246) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1432213954964701230) (lf 9297996778346138517550) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1859779) (lf 1022439172344627238) (lf 1859779) (lf 1859779)) (node (lf 3326217) (lf 108864268189756) (lf 3326217) (lf 3326217))) (node (node (lf 1035923583082487942) (lf 1080989263820882020) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107553867) (lf 131948912263222) (lf 6107553867) (lf 6107553867)) (node (lf 909411) (lf 5903597691702104670220) (lf 909411) (lf 909411)) (lf 3309881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 98967589650476) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644900102929465414) (lf 1008908577555562554) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 7674638245168773726220) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 11879702697) (lf 14362001484) (lf 11879702697) (lf 11879702697)) (node (lf 52232641372183) (lf 1144037459110920282) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 7674728321559367811092) (lf 2007267) (lf 2007267))) (node (node (lf 10182836929063844724740) (lf 1144008872278605868) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511308765289750265880) (lf 837764092583657516) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825498701903) (lf 1022408384944848918) (lf 69825498701903) (lf 69825498701903)) (node (lf 9187586568371679461560) (lf 8191291207615796346916) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1318945) (lf 1035930177802911802) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 9372026949020989390894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 1022431477239513148) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277079) (lf 127556637229126) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3227993) (lf 1089541) (lf 1089541)) (node (lf 12550758539) (lf 11677564974) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 1144027563506122828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484269) (lf 81373390077966) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 138552290541646) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571270) (lf 9372081019704308629600) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131109) (lf 10066837526) (lf 8121131109) (lf 8121131109))) (node (node (lf 1253401) (lf 1080959577006932014) (lf 1253401) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 8855401020266358947884) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1843297) (lf 1044959918455324698) (lf 1843297) (lf 1843297)) (node (lf 139105000063164) (lf 8191291208715307974694) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 11476967587) (lf 136348368306252) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 9298086853637220974644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 2056254) (lf 62129454227497) (lf 62129454227497)) (lf 3309861))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 12080332852) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353681) (lf 1117019159478976588) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718439) (lf 96766553096206) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 13825515598) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447603) (lf 17046683738) (lf 103916265447603) (lf 103916265447603)) (node (lf 16711885015) (lf 1022405085738827788) (lf 16711885015) (lf 16711885015)) (node (lf 8523817079) (lf 7674638256163890004000) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 1035926879402246196) (lf 12416393365) (lf 12416393365)) (node (lf 16980091067) (lf 963865983540707374) (lf 16980091067) (lf 16980091067)) (node (lf 1013431976446263456) (lf 1022439172210409508) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195139) (lf 127555160834096) (lf 3195139) (lf 3195139))) (node (node (lf 8412526040113757855876) (lf 136347495645191) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399367) (lf 113254932774966) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899593) (lf 15235416144) (lf 136904835899593) (lf 136904835899593)) (lf 3178801))) (node (node (node (lf 1253509) (lf 3539307) (lf 1253509) (lf 1253509)) (node (lf 97318524510351) (lf 16107044918) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443449541) (lf 9371981930616901648462) (lf 16443449541) (lf 16443449541)) (node (lf 132507057660081) (lf 87970862596116) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7674638256168252850316) (lf 16912539772) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930775) (lf 136355548954736) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107586587) (lf 936826794463068174) (lf 6107586587) (lf 6107586587)) (node (lf 2039929) (lf 6789194542823244169252) (lf 2039929) (lf 2039929))) (node (node (lf 10805797015) (lf 125353251864630) (lf 10805797015) (lf 10805797015)) (node (lf 12416589985) (lf 927837186790375470) (lf 12416589985) (lf 12416589985)) (node (lf 64328745918533) (lf 1044959919931719728) (lf 64328745918533) (lf 64328745918533)) (node (lf 3260685) (lf 127555966140476) (lf 3260685) (lf 3260685))) (node (node (lf 3288670247) (lf 1135032459483644004) (lf 3288670247) (lf 3288670247)) (node (lf 5436448843) (lf 1035953265466703926) (lf 5436448843) (lf 5436448843)) (node (lf 109412288176133264657432618) (lf 78074720927756) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473723)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 113261241024556) (lf 3154485291) (lf 3154485291)) (node (lf 122609573945547) (lf 8855446063959214129210) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584194605) (lf 101164465455116) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 15435874380) (lf 11879686313) (lf 11879686313)) (node (lf 122610110882003) (lf 1144040757645852762) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 693636810148102166) (lf 2023651) (lf 2023651))) (node (node (lf 1243022086067363844) (lf 95666437537838) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 16711622837) (lf 1144008871808253996) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418639) (lf 1022435872735952918) (lf 69825364418639) (lf 69825364418639)) (node (lf 1024123) (lf 792724798043455526) (lf 1024123) (lf 1024123))) (node (node (lf 158336117121040) (lf 1116994970222804999) (lf 158336117121040) (lf 158336117121040)) (node (lf 1630279) (lf 98961147215924) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 12617277500) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195163) (lf 127557308317776) (lf 3195163) (lf 3195163)))) (node (node (node (lf 565253) (lf 3359067) (lf 565253) (lf 565253)) (node (lf 33538393350157) (lf 123156980039726) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843434573) (lf 131948912263244) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 6493974567954688507918) (lf 7584211023) (lf 7584211023))) (node (node (lf 96216999387275) (lf 11543814188) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550824083) (lf 125358687682646) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 9372063007504822370404) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564533) (lf 127553416003606) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893719) (lf 1144009971790233646) (lf 5972893719) (lf 5972893719)) (node (lf 1126003273486450842) (lf 8855446056262632734764) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690018385) (lf 1022435873407041568) (lf 53332690018385) (lf 53332690018385)) (node (lf 69826438225983) (lf 8191183127821809025072) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8338730055520019054755) (lf 963883579015348302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 9298185932829023305780) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 15235317828) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227943))) (node (node (node (lf 598023) (lf 3408231) (lf 598023) (lf 598023)) (node (lf 8707709974640019669132) (lf 131953475846196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080987069898670224) (lf 8265105228598277226574) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17114718383) (lf 8560136005003482988558) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436088337) (lf 15033475168) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447589) (lf 136354475212896) (lf 103916265447589) (lf 103916265447589)) (node (lf 136903762043081) (lf 1022420478901846028) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800679) (lf 10737926176) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 1135006071070359604) (lf 14564139161) (lf 14564139161)) (node (lf 16980091053) (lf 1035923578652377134) (lf 16980091053) (lf 16980091053)) (node (lf 123709555343520) (lf 1022418281623388198) (lf 123709555343520) (lf 123709555343520)) (node (lf 3514795) (lf 12348538936) (lf 3514795) (lf 3514795))) (node (node (lf 88859811084653856798556166) (lf 1026943869403299936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 139646433067062) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579048063176) (lf 15235481688) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473717))) (node (node (node (lf 1384593) (lf 3441009) (lf 1384593) (lf 1384593)) (node (lf 792729753094504590) (lf 12482871354) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 134154915823812) (lf 1080981565830021206) (lf 134154915823812) (lf 134154915823812)) (node (lf 8892402629997261095088) (lf 747678906165018644) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1812127763) (lf 810742499852582956) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 139654620758136) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825607806998102042) (lf 15234875406) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466033208) (lf 96768029491236) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14966595735) (lf 136348368306230) (lf 14966595735) (lf 14966595735)) (node (lf 12617908384) (lf 963865983809404974) (lf 12617908384) (lf 12617908384)) (node (lf 107598678076771388835266596) (lf 16845766704) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 13959299134) (lf 3244303) (lf 3244303))) (node (node (lf 3825541157) (lf 1117019159478976519) (lf 3825541157) (lf 3825541157)) (node (lf 5436448837) (lf 1135043453861691446) (lf 5436448837) (lf 5436448837)) (node (lf 1941707) (lf 6493947545257412608012) (lf 1941707) (lf 1941707)) (lf 3309885))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 11342766245) (lf 1135039056419192944) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 1080966172667117626) (lf 1695823) (lf 1695823)) (node (lf 1958059) (lf 87970325725196) (lf 1958059) (lf 1958059))) (node (node (lf 7379454317793767374980) (lf 3424627) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071952929991475342) (lf 125356808634426) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134154915709076) (lf 9371954913417183887446) (lf 134154915709076) (lf 134154915709076)) (node (lf 958515) (lf 96766955749396) (lf 958515) (lf 958515))) (node (node (lf 10403111059) (lf 1008900883457245228) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 7600842279266732589100) (lf 66524279136309) (lf 66524279136309)) (node (lf 191321466421324) (lf 1022431474555158548) (lf 191321466421324) (lf 191321466421324)) (node (lf 136905641238745) (lf 8191201135623248773156) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14966513807) (lf 139647037456438) (lf 14966513807) (lf 14966513807)) (node (lf 13356277955) (lf 1135002771931217966) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 1022435875017654328) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227925) (lf 8191291225207982391364) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3342673) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 131952938975276) (lf 11611234467) (lf 11611234467)) (node (lf 122609439695047) (lf 9372026955618059157562) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389500973) (lf 9395748876) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 117661569302606) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415303) (lf 8855464099248444571744) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056371) (lf 96767089967126) (lf 2056371) (lf 2056371))) (node (node (lf 10256632912558071889926) (lf 95666437718062) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1531963) (lf 9371783753541599313964) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 1022407285701640218) (lf 140202833862863) (lf 140202833862863)) (node (lf 2089211) (lf 101166210285606) (lf 2089211) (lf 2089211))) (node (node (lf 1319057) (lf 117656670355532) (lf 1319057) (lf 1319057)) (node (lf 127007083520195) (lf 837768492777685044) (lf 127007083520195) (lf 127007083520195)) (node (lf 1908841) (lf 114355853721662) (lf 1908841) (lf 1908841)) (lf 3244321))) (node (node (node (lf 122887) (lf 3162463) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651596) (lf 138550143057966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553901350691461298454544) (lf 1144037459110920268) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523735119) (lf 8560027918612425900046) (lf 8523735119) (lf 8523735119))) (node (node (lf 13892968591) (lf 1105974) (lf 13892968591) (lf 13892968591)) (node (lf 31339638464533) (lf 139652339056726) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882073) (lf 9372081023002843512934) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980549861) (lf 882790193923866650) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972959257) (lf 98964972601396) (lf 5972959257) (lf 5972959257)) (node (lf 33539064504365) (lf 9372026947921477763116) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510223393) (lf 1022408385884373028) (lf 6510223393) (lf 6510223393)) (node (lf 115457101795695841518534718) (lf 936845484885524528) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274414891845003001860) (lf 1135020364855738446) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 9372080995515052818484) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404873) (lf 1044959921408114758) (lf 132506789404873) (lf 132506789404873)) (lf 3440941))) (node (node (node (lf 598057) (lf 3228009) (lf 598057) (lf 598057)) (node (lf 34637904994343) (lf 622646) (lf 34637904994343) (lf 34637904994343)) (node (lf 1761491) (lf 1117005965339344974) (lf 1761491) (lf 1761491)) (node (lf 13577312605488510992432) (lf 108861181181966) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940559) (lf 15301927012) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 136354743648356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711885001) (lf 1022439170599796748) (lf 16711885001) (lf 16711885001)) (node (lf 7986667575) (lf 118757993938976) (lf 7986667575) (lf 7986667575))) (node (node (lf 1270046982567772170) (lf 113258757996598) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 69823216705583) (lf 837765194242801710) (lf 69823216705583) (lf 69823216705583)) (node (lf 811043) (lf 936839988602601510) (lf 811043) (lf 811043)) (node (lf 3227913) (lf 999902477678002236) (lf 3227913) (lf 3227913))) (node (node (lf 783718705347707014) (lf 1144037459580928096) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1663051) (lf 1135024762163740726) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 16846143582) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178809)))) (node (node (node (node (lf 548875) (lf 3211591) (lf 548875) (lf 548875)) (node (lf 11879653541) (lf 1144050653854679160) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784527) (lf 963872580879171642) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056363) (lf 747674508118507532) (lf 2056363) (lf 2056363))) (node (node (lf 2885902347) (lf 3375481) (lf 2885902347) (lf 2885902347)) (node (lf 11216124826914795094032) (lf 138550948364346) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232775720983) (lf 1026943867054456922) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 936830091722735636) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 1080958477495304236) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119897) (lf 810742496027377708) (lf 66524279119897) (lf 66524279119897)) (node (lf 69825498701915) (lf 16845537300) (lf 69825498701915) (lf 69825498701915)) (node (lf 1121531563521933528) (lf 11006361636) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 122056529363086) (lf 1008908580038639674) (lf 122056529363086) (lf 122056529363086)) (node (lf 8338874188302428700867) (lf 9371972905825460846638) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 16845832248) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162391) (lf 8560226107782356140102) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 98967723868206) (lf 12550791339) (lf 12550791339)) (node (lf 8191291231262545068174) (lf 1035941170838618188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177901) (lf 127552744914956) (lf 16175177901) (lf 16175177901))) (node (node (lf 79174300680324) (lf 3441023) (lf 79174300680324) (lf 79174300680324)) (node (lf 3691421747) (lf 126457662455886) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 9298194964217533874272) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 103364159832086) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429659287) (lf 1026916381478387758) (lf 14429659287) (lf 14429659287)) (node (lf 34638576115739) (lf 8855364991469339918380) (lf 34638576115739) (lf 34638576115739)) (node (lf 17114587351) (lf 1022431474957811738) (lf 17114587351) (lf 17114587351)) (node (lf 139105000128748) (lf 936839987327385638) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1335331) (lf 126452763508812) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 1035926877187440692) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 127558583386174) (lf 62129454243913) (lf 62129454243913)) (lf 3195173))) (node (node (node (lf 1171591) (lf 3514795) (lf 1171591) (lf 1171591)) (node (lf 103915728511117) (lf 12080218164) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573265) (lf 1135032458745249868) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114734831) (lf 91268994875406) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731791) (lf 1089612) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 16107044954) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691900407449987383320) (lf 1022398488668962828) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16443547829) (lf 122056126218266) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393367) (lf 1026919677798285319) (lf 12416393367) (lf 12416393367)) (node (lf 1423205656064065580) (lf 810743595539005486) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 123710025113761) (lf 1022425978070679588) (lf 123710025113761) (lf 123710025113761)) (node (lf 140204511707358) (lf 114361021104176) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 6641602578041397330052) (lf 123154228576346) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047094345) (lf 1026922976333217846) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803301) (lf 1022439175163199568) (lf 136905372803301) (lf 136905372803301)) (lf 3440943))) (node (node (node (lf 1384583) (lf 3441003) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 15033172022) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 9298167932724164952142) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 127552879132686) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879587985) (lf 16912449541) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 136354877866086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9150593986187843141784) (lf 1022407284896333838) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114783975) (lf 7674593222366639472676) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627475) (lf 9060433974) (lf 12550627475) (lf 12550627475)) (node (lf 12685090993) (lf 927837185985052718) (lf 12685090993) (lf 12685090993)) (node (lf 1859747) (lf 1044959919260631078) (lf 1859747) (lf 1859747)) (node (lf 3178765) (lf 114361826410556) (lf 3178765) (lf 3178765))) (node (node (lf 1035923583015338118) (lf 1117018060839911524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 139646433181750) (lf 13893198019) (lf 13893198019)) (node (lf 909387) (lf 6051171644292049518604) (lf 909387) (lf 909387)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 15637815465) (lf 11543167020) (lf 15637815465) (lf 15637815465)) (node (lf 100949364581849158054887438) (lf 1080966172667232314) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194661) (lf 8560081960708442816524) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476770955) (lf 3473785) (lf 11476770955) (lf 11476770955)) (node (lf 11879702673) (lf 737356) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215151174) (lf 1035953265466703962) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007251) (lf 114359142055956) (lf 2007251) (lf 2007251))) (node (node (lf 1243006692703223812) (lf 1144008872412823596) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11511308765289616048152) (lf 94563100704812) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232909938767) (lf 1022424877619511318) (lf 52232909938767) (lf 52232909938767)) (node (lf 1121531562716496056) (lf 114360215797796) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 158331889188880) (lf 1035930177937129530) (lf 158331889188880) (lf 158331889188880)) (node (lf 11953940559313576148996) (lf 9298276001523035996206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805324288167) (lf 1022435875286089788) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293463) (lf 118761215164496) (lf 3293463) (lf 3293463)))) (node (node (node (lf 106501) (lf 3277145) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 113261375242286) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 1144031961552699468) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 7305586271203111387150) (lf 1957999) (lf 1957999))) (node (node (lf 9961448974183116652550) (lf 1089543) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170915) (lf 139651802185806) (lf 12148170915) (lf 12148170915)) (node (lf 8191327264458147414166) (lf 9150621013826612281444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131061) (lf 8191291199919214952470) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677910037) (lf 1116988374025961518) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 9371909854331165917228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510338137) (lf 1022420480244023328) (lf 6510338137) (lf 6510338137)) (node (lf 1139548161054703804) (lf 127554489745446) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013838499) (lf 136348502523980) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 1135006070466101300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 1022425980218163268) (lf 66528037642313) (lf 66528037642313)) (lf 3326245))) (node (node (node (lf 139271) (lf 3457381) (lf 139271) (lf 139271)) (node (lf 8707709976289488486564) (lf 123157382692916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080987069898670280) (lf 1144040757645852748) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16040911055) (lf 8191183109130111352846) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 13825531982) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 125359358771296) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384921) (lf 1022407284762116108) (lf 14564384921) (lf 14564384921)) (node (lf 8121147495) (lf 96767761055776) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877013) (lf 1080962875541815348) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021045) (lf 95663551856686) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709958062240) (lf 1044959919126413348) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260675) (lf 103366441533496) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 138547391594586) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 6040420406) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899561) (lf 16846028880) (lf 136904835899561) (lf 136904835899561)) (lf 3244337))) (node (node (node (lf 1384581) (lf 3285391) (lf 1384581) (lf 1384581)) (node (lf 97318524477583) (lf 16643981366) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564237461) (lf 9298239990318203011150) (lf 14564237461) (lf 14564237461)) (node (lf 132506789224625) (lf 6493992585651732906004) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1204243) (lf 17046741118) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 138554572243056) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107521051) (lf 1022431474152505358) (lf 6107521051) (lf 6107521051)) (node (lf 66527500640313) (lf 6936768495413189017636) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805797007) (lf 126452763508790) (lf 10805797007) (lf 10805797007)) (node (lf 103366442483872) (lf 8265069182209072152622) (lf 103366442483872) (lf 103366442483872)) (node (lf 64328208785445) (lf 11811971120) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326221) (lf 999906875724562494) (lf 3326221) (lf 3326221))) (node (node (lf 3825541159) (lf 1144039658604183652) (lf 3825541159) (lf 3825541159)) (node (lf 44535388921869) (lf 1135033558256894006) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958125) (lf 7674512144379207122956) (lf 1958125) (lf 1958125)) (lf 3506491)))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 117659287601196) (lf 3959791659) (lf 3959791659)) (node (lf 122609573945543) (lf 9298167921729048674362) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389501029) (lf 8191201122429109239820) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 132503030833321) (lf 16107044940) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441748119) (lf 1135039055815114842) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 7674593214670058078230) (lf 2023635) (lf 2023635))) (node (node (lf 12147925139) (lf 95661135872007) (lf 12147925139) (lf 12147925139)) (node (lf 136901614280873) (lf 837764093791649836) (lf 136901614280873) (lf 136901614280873)) (node (lf 12913153249393756520526) (lf 1022439171270885398) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 1040507) (lf 8560081975002093977638) (lf 1040507) (lf 1040507))) (node (node (lf 1297089471455625232) (lf 1135009369605242938) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687948871) (lf 963869282075590708) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 15235252284) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244315) (lf 122060286967896) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1155205) (lf 3391835) (lf 1155205) (lf 1155205)) (node (lf 59926672416781) (lf 125356003328046) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192783) (lf 139646433181772) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 7674566188674247294990) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 11678031918) (lf 11745239183) (lf 11745239183)) (node (lf 837768498751226002) (lf 126458199326806) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798001593970114710) (lf 9372081021903331885156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 87971265249306) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214797333) (lf 1144009971319816199) (lf 2214797333) (lf 2214797333)) (node (lf 1126003273486385306) (lf 9298167914032467279916) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 53332690018337) (lf 1044959918857977888) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544902529118) (lf 101166881374256) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351717) (lf 113258623877198) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 9371972909123995729972) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404901) (lf 16845930564) (lf 132506789404901) (lf 132506789404901)) (lf 3260711))) (node (node (node (lf 139269) (lf 3424615) (lf 139269) (lf 139269)) (node (lf 8707709976289488437388) (lf 136351522422836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8855446076609906933904) (lf 8412679181188222074958) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040714415) (lf 103363622961166) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436219409) (lf 15033171975) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 138553498501216) (lf 103916265447573) (lf 103916265447573)) (node (lf 136903762043033) (lf 124803965501452) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800663) (lf 7969930276531855818784) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576596) (lf 1144013270325116980) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139100905971885) (lf 1080959575597170734) (lf 139100905971885) (lf 139100905971885)) (node (lf 1859683) (lf 1022420480646676518) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 8191291218610912624696) (lf 3547567) (lf 3547567))) (node (node (lf 96218610196643) (lf 1035951068523839584) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638012101) (lf 113255738097718) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063144) (lf 16846094424) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522869))) (node (node (node (lf 1646737) (lf 3457393) (lf 1646737) (lf 1646737)) (node (lf 1071953480082866342) (lf 113262180548666) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 118761350267028) (lf 1135024762163773526) (lf 118761350267028) (lf 118761350267028)) (node (lf 1085498367919390896) (lf 91269397528596) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659219) (lf 94566925910060) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 139654889193596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510305357) (lf 16845488142) (lf 6510305357) (lf 6510305357)) (node (lf 113643491687329514818043960) (lf 6936804524210208047140) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14966595727) (lf 136347495350279) (lf 14966595727) (lf 14966595727)) (node (lf 12349472928) (lf 9298122879135705120814) (lf 12349472928) (lf 12349472928)) (node (lf 130307766132933) (lf 124806918291512) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260687) (lf 14496235582) (lf 3260687) (lf 3260687))) (node (node (lf 7046766629) (lf 1135033558861054054) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 1144052852273938486) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 693631312589963276) (lf 1941675) (lf 1941675)) (lf 3162431))))))
set_option maxRecDepth 524288 in
private def p29759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3a498c8e7162224c44c98b250e52368c15489509327239c58889310c1e180c394867f13ea368c4a880ed04b60c744c989c31751264e1a48a5892a30c744a88fdf13220d244a6495193260d244a849f5993227cc4fa808708aa32a427f8c4e968703c404348e7962224c434d86930e22176c2ec88e6964b27cc4fa909291cf363c6d18bbd164a0d1c1a482c51686239c6874bbd8c061ca44c98991213e2ef40434b258d4e180c3498a5905d6010459289f5010e424c5dec67f01e20e02592c34b144a239e0208603054619fc1c080f111ce021a588c9310d4e1a6c394869313b6173c6d183230e26363c0ad815705d6343c1628bbd17520e041a582a31621276e34d86930e1e057438849c3869a2c92498c69b0d2624c43898c3b1386056c6a249c398761a4c34d89310e2217642ed871321322ba46a289db0c1a180c33f8dd719da03bc0438ff7009e372c2188cff081a270a61dc6930d3624c4388871321322ba48538c3b191e1a6c349871309c6428a647c5471bad30ee2ec85db13b7138c61d8501214a276a61dcc8f0a0a30ea853c6930d3624c462fc4e90e25277628c851b18bd276e4ed89dd010d427e4c9899121253fae3d787649263427c3868ddf0b8a176410c909915d2183c301837106de0c8c6da8d450cfe35f42a290a51fd624c46b9827f04ce24ba498c727064627e43948fdf2136264c1b38930a14b1154851cc410a06323a3b4c0690ed220da850c767111a208a152c2a5010d33b66eb8045007e36fc67683ff1355427e301909d86de19ea84dc60f0c064004043804f050d1ec644687b093f327dc4fc8086a1331a6c30186930b9e19ec1b78710a12f039c043509582ba021a630c51b18c1424e15482a7010d42463298282890f07ec0e1447f88fe1a5c2434fe38e4e3f8a847c7270dde19543a5508d8e460d9483150218e4a408283ad0750e9520b644a882ca07f17d4332903f10d5206631e843d0bea206420a484f909e207a826c63b0a321b7c826508b81e6021a3fcc8050ff142263f1908791022182842c52b0e9d409e2fa90270fe9409639183652049420e1d8859ca10322a43f787418e3e1d043458330a0ff3f5c44e4fd38e523f4a399c3550e6541f61cf8dc8a057158c815507b8dba190439f5079873e16427e9cfd306751cc631687309f9b0f7c043433f8e520cfa399c7290e661cd434c8fcc8f3722643cd50778f5221b63b480688fd322343f4481990da228440c483990721fb642687ec8933119424c506989a241a283ac6a1067541ce31d873ea0e3194c33f487190e217d244fc65304fd1d2637887488eb71d6c44f506f887a19a23b0c761113a1cb2836c729045e0cfa835c0c7086541a623384b8a0cf1a643568480a0cb1304240483d915620f23a2c71f0e89418e3708742a0c318ec370873ea0bf11a42358032a0bb1ca41a144bd907a1d8443c8668896f12f434f84b6a0b7192438f86e106d21d0282cc3f107de00ca82bc7d320ab1c7c36e86410e8116562b18594a0a715ac32b83b10de61692828c20d040e1612827c56b0ade07a2826cfaf0e7d412e3b0886b0be921062fa889d115621aa41fc29906f91d763ae884088bb117441f5049a06622ba823c56d0ade00ca822c6df0a3a1cfa821c8b10e7d41067d388788f9b187481786670f9a40fe4558878a07b18ec81dc71f0e8140e62b486c70c62161281bc0c7045e0a0a81ac28b0cd11f4e80f88a88ebf1d7c3e947cf8f9e40ce44a885ea0630884137502f843a0a2c137502d915e1cfa7d6cfad0be940ae1cf8594a0532184440882ea03b1d1c80e826ea04f2204438502585660cc239fc71f0e7d408e21c8664a0431b24397501f915622723e8c8810fa140763e888811161406e0f3865903d5406602981e70cb23fb280bc31500d21fac3b4c8770ed140561c383b485e3010c10381b303a50b9e173869905e102b601f824f0159045609f80fb022a066c809c78502db226c3d2416b82da002c0b54105820a040c3575011856a0cea807c3d50842116a806c49d09461aba805c04102aa021a804c59907b23fea803c1b303a140162b4856d0735109e213838b0765400e0ae83e520013fee0298ffaa003014c10580869fff04040914ffd820205540914ffb83d600c41db4ff987aa107c22f4ff780aa0f640434eeb9dd6198c7714ff584a63fc27f9c10105c2048a7f8c03f01593fbe1ba8f488f5f226c3d74fe980a63fa27f6c2071fd9000600680010386188c0e34fed80a606cc0f54feb80a6082c7f4c1eb0036021a7f3c053041207b2406c89910193f9639386e91fc719743a54fe18e4a18c436387309fbf0c8419180869fbb0f8c0434fdb89c6155a7ecc65f086d3f5e45587ee9fab1c7c15986e1066e3eec3a0445d8eb622b222bc45700fe11727e9c6990e613f461d680329f9f1ca41148353067d3ede2b086bd0c463eda7e6c5ff06753f2e39286350d920d743984fc9856a0bba7e3c5690b053f163c9888d0ef93f0e35f8fc18e4a1cca7dfc6bb0c4e0d343964fbd8e3e1d0c3a286850bd21cb27ddc8ad0fe322843f84fb985620cc239bc7250e6d3ede0e0857c9f6b0f7c2f24fb38b4e1bea7d8c779113220827d7c5f5115a3eb6450886c9f571acc312872c8e9f1c9c3a74fa985660cd27d3c8ab11513e963ae88b28bbf14441f4839f082917762ee80850bbd) (ReplayFast.packedGroup 6 0x407c121891d00d601dc00d81e700863fac1338ef2a03f1c743e58805114e3efa7f5c0431e1d1f662b088510fb215ec16685a7060a1c427dcc6b91e0b187c396c71d0e592ef62b58bbc9bd70a8c11482589bcf158442887c30af6090c2d382890cf5377e3ee87c991021f226ebc4e308fd372e1108fb8977b17143758bbc9b7f35cc0eb828904dd363e328844d0cfd35ce2e2864d0cf5358e0e08efc9ab71cb480f9080903b220440e4d458a321cfa1fcc61f0ac21aec38e89a31a8a24f411082b106621fbc45588510af20fe44dd47618ec21fba6a2c9a3127a088415883310c8a409a4b3c0410086259a691c2bf0d5d343e391822106c60cc2676c2cd1953215c44087dc993300fc0218293044a0962647c855112a1f1a646c6070cfd321e3e887f4910f2254231888698f707cc6b7434384ea0d0a63cc651089a19e2627c8ab0fde0cc260cc03f008619ec3038258977b19342cf49db8dd226f6327874a92e71bb426c870e91cf194c14c867a8b0715a42c1485f90be225440d45838d82173c2c1402391ce008a4b3c31d05d9254626a84b491cf010402286a50d26121241ac88110ad1eae27184828ef314a42ad4767808e22643bc80b88e3719042c8469b911a1d9c0344447904e066440187aa8537111c8508068804726f4349869b12a2008c2ed8603183219fc473829b12ce25cc2e285a70ae21c6c35386a30c1e198437a8dd71a8a037441a870d0552021c26f815102ae343c01c8bbd1b960f0462782a3053207544ed8fe7037931860348feb0385313e35c861f0ac20bb417581bf068a15ec3968855112a228a5decd0f007203741db8031070e36fc1e3829913b7348c0248d8f028a07a46b982f703ee405a41acdd70d261a6c4b98d4501ba1bd46ef83cd028e15242238823111a20d426749c3829e021a4dec40711ce008c14d8c1912ce180c33f89510e4e1a6c34982a921263f7c38984df09da2ef24bcc4a1095206424b9c9c712d61c4a418c8310f1f22643c7496f89da021a4b5c1591385259e30185c50b4e1584306804f00aa10c44b3870d12d625cc4b748859142221434749739bae372c2068cfe92df1a9402880550d3612ec4de8ddf0922372a4b5c0511a45259e306804f0c06015421880510e4e1a6c349871312ce348c4b582f71b1d25ae0298d7292cf13044c3896f12f2259c320851b12e613644b58465073e276a4b9c50112e530660118951189e1a6c3498c190e2619dc6308fde98c706644c9c9930f2531866ef8d7d0d4a1a6c307860300a2013c02980551a4633fc6b982811b9612ec134849112553176419878591361e12627c951004630642e286f500da032c0788451189d2c4e5898349164d316e1e484ce989f35146ef81470d4a1a4c2a2847d202a372c1e189e5099d30ee3d381a09833306422a845109aa1c9c5de4c198e1a19dc2ed8c18983f125420989bc983313a40438603009e183c029828100a2363c6be8d2319fe35cc17b826912412ffe07c8128977b14cc6f38727177a2fc65f8850b0a1a143c6314bf197e231c428b8c8697e3146428d8c5c977b1c9c5de8c9517a7319428e8c7a977b1c9c4aa89839902144463549558a26145462d429b8046176c4a88603053619fc4aa89828faf1fa43eb4771832e05b60b6877096db13b44d0c455010d260e34d86930e2636d44c189a1010e056c1bf49a181e20dfa4aac603053619fc4a88db51306183c30189550506039c7ef49558e4e1ca44aa89a118520da45b649a186ca0d8c5cc49558e4e1ca45e9895517fd260e3938729142226841b28982975322bc3f0c8950fc12d8644a8887910e1a3a592c77d1623223441a4a018f4627d644c877893cb06644e5c835132722343d349319262318463f49318a321474634429b8046254434d869312621c4c191829a92771b7432084bb097214241ce87472092164214dc5db0d361a4c389893b0536426a49dc5c50d361a4c38989cb0e52424c7f389a1140224ec4c183671325272e3938a110646424a498c0230cee17142ed85a711ce15844a887270c1a180c26089311946284466384e3196a272c28484d509d23234299808708ca039414d843117320e7432289db8dc6125c814859093971c9c651860d0c06379c286850b18f23234216843309be03947fb493189c624c24cbc89b0ee124c63948931132e3062498c0230b8a25444988caf13b6137c64285190dba19043948c1f05121c6c1518299167e2e2c10f8367139640724edc9e52125272e0ec8bf09263008c33b85c50b4e239c2b089510e3618343018729126213a48494997932e36d24e3c15b138703bc043499786ca0d9c14c8b6092ab0d9c5b049318a1e013c02a89a1140210c432086dd1306271c1b2874711622204430907909aa272a011c8e712a21a8c34d86030d2619ec33c871113b6085407980231262021c80080550b3e270c5004023804624c602180451bd6356c2b98dbe921b0d2c1a488fc804703cc349869b0e2208544ed87270d46180c39480872002008c02a859f063a0dbc15189311386265c502895512f224340e0834906ca3c124e1cdeb1ae6163c6e5499383b2358a473c9510d461a6c30186931622239c2e7867b0cf2160c3888585042a03cc0228087004624c610a831d0546073a473c9510c06239c49882150bb619ea4a8c69b0c061a4c2ec867907c2)) (q (ReplayFast.packedGroup 6 0x21fa426c89511251f6e44a87da9017225442a48039006202a41dc8031075209e4018826902f200c40b4801909a20023fec84d0ff91f0642687c08f6b21343da475591361d52403c89b100d1e7644d879c8ea722643a948479132211a3ffc8990ffd1ee644c87b88d1f222c347487391121a3a437c8830d1d17d643a85f48edb21cc2fa476b90de17d2034c76d00d11d963b580688ec71d9403447578ec601a200ac75700291d663ac80148eab1d5400a5051916a1d1a198c72306610cde391833686671c8c19943358e460cd27d5c71d1f551d1e38f874689fb1c8427e457b8ac215ea2bec5610af93cb602a8f2c93b71c9c4ed49bd8e4e26f24b3c6c512cd008e39280228e631c9439847498e4e1d2280cc2072031406e029901a815b03ac056504f8ad2414280ac055202940de32f9036a08b191c82250118e524042213c055084d401e10390069ffb01047fe5009841a40227ffc0411ffd3fd604a8ff483cf014c0f341e980a607a20f5c05303d507be02981ee876f01541db43bb80aa0eea1dac05507690ece02a83b2877301541dc474d8e4e1d323a5c7270e951d46393875083db014c0f641d180860742058c03f016102be01f80ae837b15bc0de438f8ada0e3a091c0410245032602780c88b4b15ac2d2413380a204ca059c03f016516162b485848b1315a42c445a38ad6168a2d0c56b0b41167e2b5859e8b3b15ac2ce41cf8086073a0eac04303a9074e02181d2873701141cd433b8e520cea19ec72906790d0639483409f7f1c747df45878ad2161a2c5c5690b151cd639287348e5f1c943974ca38e3a328a2c1c62b0b0532663178c98a053014c8275005808a4012813c23d047238323a9c7530029027e04f86129fd707642d68f369fd30edc2b6838d0d5d11be305823504661abc236c46d08de00ca7d2cedb1ede15247b840a58c1618240529046903f19042c944198e3e191c20c87471f4a207a796c41b07160ed2794c6950d3a1c3a782c6c10b9e1c3a6f3c6230382090a651c7210e3e328a634c6ed0ca215ac2e2908298bf015425b4c4f8ade182c0e9825897231b0c62f4a039cc609a479949f78dda12e434b8712932b1bb4361898b89aa1c4a4b7c6490c822e42486c46709051eae2878c688e331b0c3d547178e2e1a4438c48a98aba21ae275896e90af15740bc85528fdf1b0c273870e87f31944228867e80d701e403b8043008201cc03a88f100d6239c2e28f2907f20d144868411863a0b9a1fcce0f00f201dc039807500d6239c2e28f291fca23c402285831e0a189c1fc8991129a25d44f489f7043e1aec1b28f2c87f301cc03b807511ce171403c8fe90532194c79485a71fca0a1413f821b0822215c3f7894306ca0fe23f7c6b90ac2189c38e81c10562313c6f38365115625dc3f788830dba0cd434784f512d9215e35c85610c4e1c744c2895f14060abc37281c11bce22ac3f788831f521a3c27a89d888231ae42b086270ca61c744a289951346258c0e086dd0c820abc063857b1bce262c42b88ab1102216c43588a90fba1c6c2c985f5059a1044179874687f3189c38e86b907f2087c627895f12a63cb63208d5a989f087c0e082b1189e379a1fcc04307f22512782c07900ee01cc03a806b11ce17147948fe5193223c447e890b1202245435d88ff06ca415c02285831e0a2422794c2990ca608bc7f4827e80d701ac707c6c512ce1ab47074ef391fe23ec1b189009833158c60c4e0f808201142424c198c8a1b94794406b804623c470780450b0624344ed806b123225344a2895f0c3e1d8635c822110c101ae01189db11e2383c48680450b061aec03586270ec224bc4c889f7043a21861b38ef28ec323c40118e0f121a01ac4ed81c10ec22184491893d06ca3faa430d02710c11d8601188f11c1e2434035891d0046276c3b0886180860fe60e08f0e80d7276c707871d008a160c035892f132224244fb82a318320d9c3248d730b4e372c4f487f50ac61b7444088610b2607644ba406b8d76276c707803f00d6006c02180770c3e0fe40f38bbd1e5a23ec491893d12660a8c12c83650c82086c6ad4f2d9c1e3cb4813c36306d2268a796ce0f007e010c79643f9923a276c70783f90ec3258c1b3898487f3187c35d89db1c1e00fc02183f90ec2192415182590436356c7078962a03f06a41bf50178b4e19ea796c3f90ec20a8c12c821b0c92187c35d8d5b11913ca60ec8592921b00fc02183451e4624344a2834d12013c8e151825e9de719246adc71d1ab539f60a090169baf01040228dd68ec31aec38e80450b0623ec48089091b96187c3b043f9808a160c4fb8915054630646b985a707f2280a707ce0f0d8a0ad44b34e0f80d601dc00d81e7177a010c01f8deb008a160c4ed901f1de639f41a6891912be254c1b481d91dda09047074e7d8082010c47d891511fa242c1b481d91dda0b2473e4ef380d601dc00d81e7007e010c02288bd11ee1b847798919129a254c324821d06d215840ec8f2d1dda383c2b9823b0b263c763e7826e9de701ac03b801b03ce010401f80431de624bc4f4836903b23bb47948e0f1cfa08ec1638f1d06de3c8a779c1c1055e1aec370806b00ee006c0f380431fd6409c16682f31de5409e2b0871d008201143ef880511161a3c23186c30909407e021803f1bd625d44a1891d11fe187c0e0821d069a) (ReplayFast.packedGroup 6 0x6a48e6c5290ab1472e51a91c98a0628ea8e3c25704ba0a8405751c58d420ba28dcd1b91161470e0e6863304ad4706429887aa2b3456445751bf88ce13ba8dec5b10af146ee4298890a373215433351b78d760d2439651b5a0821cfa8d9c5011475440e319910288df1ca423751b1a08219928d7c5db00d6021a8d6c45708c2039c21b51ab88be17141dc47078e0e1c0435751a984da076a8d3c0cf032d205e16381c28e17053c3858705021704cc084c10b02121aba3c0c8170f01469632c827ea34703e408c444781ba111c22251a182320c443f6878aa33f163c0ee519d8c661612002c0050155466e0a7820b064919c63c781268aff15fc1cd466b8ce219ac309519981f6045a8c3c70d07ca178c2c5870d230e18ac2f1493f8d9e162a492c8170f3110d61c28392885f10bc21a491f927e24941b2891ea32f15247cf48038726200c3bb5195810213ba8c9c0f308c1464603d84eea31f03b422f518d8d221a7c240518b82b613ba5b9cb730a1614445ba4b7396fa14345b951898cc63e8a8c3c70d0bc91d9e0468766a30b0f1434d50f18c6a43c28c1c1fd0076012409d886ca30308641f2870d0bcd11d623884750d5d45fe21180c8821b0434357517d81f2045a8bdc20703cd45e62548132a2ef1c34192517589b204ca89cd139022d45ce20f84b1076545c604a80aea2df0ed42df845aa2db1ed43c5516b811202e405589970ef545a608c91430251459e15c8032a2cb03f40b481290f261e7a3a0cfa71fae1d02346c6890d1a458e81d91619f760cc28afc097229f03b40574fd188da453c25a81311fa1457610781d2a2b7140c54c4fcd808a3f328acc84d0df51a2e3458330a2af03440678ed4a2ab023405c515381ba034c71e5151879a37428a7c46d097109c6110827092d70f4c4b5514d909a22ba8a5c1b10385452612681d0a28f08a419f514581d202ca8a1c7850f21450607080b2a27f19243a3513d83fe21b289dc33d067e1a84303874aa2731dd43c45137845e417289ac6d50e853036606843b180d44ce303905ca2631b44357512f8c6a44b61ae873691431924450512b8cae1bcc1d8859ca2530f942f3512783821af42bd5125855e2d82891c68b0e8d44861a4888ca23f0a441ac837ca23b0d4c86f50f18d961cda3fec5a70af51c9e1aa90f10e4e1cda3acc7fd0eb1446e365835b0e6d44661128282a22f0704166446f856a11bc8085115a0b2184a851c6cf2145444e26c9106a1df1d343a786a121dd44463678fc6a21f1ba43a6510d8cba1d42885c3510e9e181c8085109a1060a0a883c6ed0d89441637486c58d8a0c743895103839a1612844c6e503b2306484482fea203158c3728b60a1ff08d419f50fd845e435283bd077032d43ee2b086b916c143e634d877c89370e7424d50f78ace1d4a87ac61104b543ce10581ec8e4f17dc2ff8726a1e31a4434c874b21df181c19d50ed8cba08bc39350eb8bda1cfa874c4670901439e03d8460a1cb0ad417550e3839a4386319858aa1bf08a419d50dd856a1aba86dc22921a94366119823520bd435e04b8ff0a1ab0d4480850d38dde434632a8750a19f0c7438850cd8b4e1c3a864c59d0b4617dc32c904f2192079a3e9c7d30e59432e32c859ca19306cc2c250c7870e0eca862c6550dde0f5c1f2859ca187119c23e40bd846202f414150c1841a079a85fc105217b0b6409150bb8726200c03450b990b6223a84dc631213542de35f8fa907ca1c4a85ac43b1f3542ce10c85e0a1631ad42d586faa15f08642f250ad85060a1411681eaa157055409150a9845e0cea853c1c10fb142960828122a14707341744b6d96da3e8a850c7550ef5427e3c78756a1371b1c7e3509989c61c5a840c6e3116242044575083852e0a540435081a10e20b438d84970b4e130438b50798cba1d2283ac65d0e9d418e3788fe28bbf10ec2ef5057894213ba826c3551f8140be3f8888ca03b1b1c7f9c6310e5d3f560ca837e9f531afc3884f23842e178214ec2a1053a021a6f5c6bf0e5d372e26286f8989f1ba45ffc65b0ea1206e40d882d092d10be302842e96db3d8c37b8f9e92d70e1c1db47d98d7a1f6249dc71f127522ae38f904c90330fa440c48a18e3e407244dc569189d22662298b6c8f9b0a2c3e648958dc641e2393c72720e9224e1b28fd48bbf190c2ef481f8ac6207a1a1c729068522363918dca911701245ff471b8ac61c6a444c62f1e45220e3178dea910308544b544878076121a43fc63f205d21de38f906290eb05547f945798ac215e22c8c5630b21071601d81c4838f00ec0e341c38076070a1cac03d07290e4e01e8392872f00f41cb40a9806e02a2055c037015504ae024812a82530124094412d809204b2093c049024d046601c8118816f011c05b40b9808e02e205dc0470175077602581dc83b7012c0ed411d8072047208dc0390235045e01c811690df1c8c7d443a3809a0e8a1d2c04d07490e8602683a08e871c7c3a145938ac6164a3e2c8a10f89214e450885290d322ac437485b9156216a414c8ab1051005643b80148f7f21dc3df47b390ee1eca3bac8770ee9219e43b88688eff21dc3bf482590ee2092409c8771025204644688669013223440447bd911a1ef23c9c88d0f251e1e4468786900b223440847e5900a1f923efc8050fbd1f2e40287ca90e3220443848559102))) (q (q (ReplayFast.packedGroup 6 0x12841db48c5918623140434c11917e23040434c0f9bba37542a48d4297a70f6c1cd4ba9853e086433d48678082219a506cd571a1a0b1c6c549fd8ad215ac4f8cae715ea16a457749e587b627560768460938b0bc413f499d81da11624adc21103a5253e39c8bf117a522de6e28dd90922347a433c101012a411a3b4c08301021782385c63b0daa40ea2ddc6cf2205166e28c850f1821133660785131829016602480591c7101763b484c880b717dc2ff828280b333fc67e804d0096399c72784cd0b32166c45b80590e1e1c44254870a80b333f467f804b1c9e013473384cd0b3622dc0848059106639aa02cc94f0ae201640258e4f2336396c67e8cff009a399c266859b116e04242cc8e6f0b1a017402d86f70b76219c41b9235244e04ca4a7c0590096393c8cd8e5b19fa33fc0268e67099a166c45b81090b3239bc1788e49129e39ac37b895b244a0b1c0918e3492ff06ec15f494f8096393c67e8cff009a399c266859b116e042441948b7809a399c0258e4f099a1664737859b00b233fc67e86990d861b348cd82f11cb6392445b8e6b08ea11e4732894f1c6922e63198fc6899b012c727804d1cce33fc67e84cd03d600b40dd88b9095e3fec09948b9809a399c0258e4f099a07ac01688331cd63fb472480590d861b348cd8e5b116e39bc1ec85e2916f1b3436189f10dee39944ad847b058e38d2419c15122f113360258e4f1fda39240268e67010a02042668e6b09520edc0178132899b012c727820b1cb60834737808100b2130437b871712b60b1c71a830381fe048a02cc04b1c9e0134733812519fe33f4368923300b212c425484af1cd60ab40dd82b5099a07ac0f7820d041641e47378e5b0dee25fc4ce8a0d13fa1b841b2830317524152266c04d1cce01640258e4f095239ac2588e6d246616641d890d31cde13341058e5b0dee2714506851b13a913360268e6700b21b4441984a9099a390445b8e5b034e22e2419c04b1c9e33f467f804d1cce1b4402c84af037612a4040814d03d6133472040598096393c0268e6700b248a40a781511ff6396c73585990dee39ba02cc2c1000e01649148121244e38d44f28832a45348a4368804b1c9e01347338cff19fa48ba913c05900ba05340a88e411cd6489c2675233a4521b44160804b1c9e0134733800700b233fc67e86f5246638d408c878d107648d4804922f029e054438b5235809a399c02c805d091212a42658e6aa46703fc0a581330da212bc16c8994a45348a40268e6707ae0f4c04186d10906119c918c46b026548a604186d1009a399c67f8cfd01fe48c472d82d9245148c60268e6707ae0214041807f0da222e24f8c6f70ae627c24a7c2c70ae6253a917c133005e04242cd83b6916f012c727814d009a399c67f8cfd095e06ec0f583ab034e22dc80048b98096393c0268e6719fe33f445c81eb005a06ec914c4af026522e6735804b1c9e0134733805119fe33f42cc859b245239bc08486f7026622e41d58086895f12bc25986ae899b01347338cfd19fe12cc25786af091239ac913804b1c9e001c02b80590b3248a473784cd0dee396c8cd82c105b238d40cf87a513cb1e1408c44cd80ae016402e89e509993fee04180811ff548b610581eaa45703fc0a58132a45316642cd870ea44f013473385350a9214fc7348e6d07aa107c8b984b1005e04cc03d8458a44b052c0a78e35058e396a911c1b3039d48860758ff08b47082410b85a2a43f1a8434c8fc7070e432290ec2bb04660cea860c5a5218216728dec58b04263f1a7a0c6b523793c1e374874a9c3f387c783823b1e81486e028804f0325486623284fca42f1a041ba8716a42b3f7c04385db0e2d484e370903aa20f135488347fd8d0206fc3fe52118c5a0d5439a520f8ad61bcc898520d8efe1e82898c4672261284e3e58a3d142646cc5234a138f9628f41aa8a13148646cc523920b8c5a1cd2904c7d30e7d481e31690208d07424c340c6830bee1a02902c647146d22562b18894a4071afc39852018a4e1d3a8ffc6f10e9947f601681e6a3f70ec437984b4a3f306a42ab4d458dbe35128fbc69b1875472e319825a9427284c51e87cb8f96472c52351e98b621be2826c2c30af5284e8d98a471426291451fc6bf2099284e8d98a4706aa1cd43938a490c761f2c51e8ff30bfe185431a8631146a284c51f84430b62199486a91e88af30e442bc5167844e08ac8b351f58ff222d481d51f3a37615ea3e5c6c90f9547c681d85f1066147be37d91db909a21f2517c6f30b391f2e3e58a4310b318b439747df8b7e193433c47cb9f8228d430d91db148a3fcc1a2872f0c6a18c45098a3f0b620d54519821f06b628bc15881c10af621643e587df04860b3414491ed860a407a8f5c1c110e620d42bd51e9945e21f40e0880b0af5479e4388872a3cb149c86951e1842607528edc4e320423f0430a86350c620d145098a3f23b628bc0e091e123c711f423f869f08d642ac38951e1947e3fcc1c891df0afa120442c81130fbe0b4c1578a309fe71ac47f98a3f0d721af452391db145d477e34f84690e1e47261ef839a9fe728d48e48ff2a3bb0e7c822851d1162207420a51db86b63f027f9ca470d623fca8ecc63b0c36110c33251d7843e0cc28eac5a70512199a8e9c3eb115546c631d86d50b6246c28e8c6c91f8146c68d8903aa39f) (ReplayFast.packedGroup 6 0x8549695269828249a296bc0d325ad49f6069927ca503034c9405275879649d2942c3d3250949ae09e926aa29707cc8a54d09828e342292cc0e524b12ea63178ba8a59f04fc08b516b819a45aa8cfc1f9233d205e0fe8816a54314048ad50b18dae42c2868c6ef21a14a5e0a8932a8aff0f8c2bf528786ae4bba8bcc15b254145de1089286a2e708648bb5157841a4b3a8a9c551252d226e2fc889a9e83185c7a048958c8622523efc62b0fbd45261ea9172a1c7083c8a450c781a6455a519c0df22a5207e36e881e911704dc445471b8dba1c6a43ac04110e91f56068828f22f21f52509ca1314650276072809c80b3011c02c46cf8d9e438a796c3d3218d17ee1ea8f2c804717ec01150198366406280ac3d32029401e0219006a66b197c0638286a3eb0d948fa9024a667087c1b283309f5f158c7d79054a5f70ae497d53318fa6484a62ec14318b917a62f485eb22c5434629790d0a12b085484a532f8cb21682996c20f039d4cae2558132a6530f3406f8756a64f03b405953258d9a1622991c3250dda04ca095c49101fa04aa990c6f706294c7e042808303ce00b4099531d809204f434d5111839e44440e8531b83f215cc0d881c4a6330394064809d013d4c5e29684b684f708c413d809ea62b03ec0a18116a6270814988c1490d35002601e88090d3600241c9530f81d63fc2986cfb108894c2e3038611086d4c26163811ca60f100c8b551ab883e12848d584eea60b17dc3038256804b00941cd530381ce03227eec2171fb94c0605180a10c254bfe07982170cee0aaa97ec0f108c14bee15b8032a2f706cc8bd52f9884a4bde0738458968705345a152f58de226f286ec72921b94bce34b869f0e254bc61ea83b4a5a708441b88254a323455407e92d2850b01fc8c8427d850a181c13e52efa0221b2c2ff8736a5db03a47f8c0951fe14bae3599208a5d3088444952e78c9a1672972c69f0d2e1c3a971c1690f361e0a923c0f9248d4a9e1e3838508164a9a8bec13722f90c4e9078122821f0c4c95c8126821b043c08652e188024b7e04480cd0155147e29c84f30a3d4b760d881daa5b700f41e3886c8043008400c815707c2021a0b6c16d01554b661eb8086a5af023493e5299806e037409c929884bf0f5421183b284ab09542ff825ea5ab24941d252d39f8a049a968c58d03d545de0ae9176a59f16640f552cd87b20eda83cd079032d4b2e07480aea5930464963d013032d4b160748ff0a58703641ff80aaa583022c05552b1827e4ac2631c13918c604a295fc219010d4af609d8205024e4aee18a92b98fda1e5a923c13704ea491a95bc089019a02e22e7c5cf256b18ac33d52b387ae0eca958c0f924b94abe1fe8392a55b041c09952ab8f4a067a954c09301c202ba953c49507414a7e4cb8807253d4a9607f8132a547196c3a752a187c21544277529f88060e4c00780aaa30b01348c2529d8032008404342e3802e007c04342d785c60b5c35740138026002c201880301554a6e20180aaa533012483b529787c24a560788458a5270e241cd5291910a21742ca528f87c2107c25083b2a51b002c055528b82461b0c08252898dda1bac1db528785ae074a942c38712d60ecc941c6570b3d466616f90aa907304fc8cc409985be3ff204bc0970132184a003c03903421e943d387850d36001c08b4317899e20e418b5281881e02e293fc26d016d488e1039222a4fb103405c527b84d202da925c039249549e601c8143079a492a93bca8714b20d245745275870a163c1d1527388ce12fa938c03f01d2021a937c3bf070a0e841c98807101d49b6359872ca1e30d7c8784c798c5631e2935c491025149a607d82c70231499e04080830b3217926ddc1f71b75272e0cc89cb099116062c082f0a4cb00ec09e804907a244f2931c13901fa318c0934c5d822e3174264526183e606c40e3525f88ce1354361848284eb450c08b409d813a09d4064525d8332404c08b525b87a610ac8634fdd81e63f7292cc27703d200a40645257807a0f244365255811a02da896c6350d2a44b2929c4911a41214e2bd885310b9494604d904699ef033c67b524f858a050408c524d826e491e07c81269b770bcc1884c558b5231526dccdb91b760f1c6e84c7ba48e31ec6ab514b8592452a925c86d0f12045a12ec043007e0972924c86d0dee1fac18b515d8ad215bc8ae524783fe07e46a35245807a00ec6a64db9879e0f2c6dc524381aa03746715241953a16ac54d523f803e01b4057523d93fa34d291dc2e112b548e6025804719e1347e1eb8d1e9bb337646e6853f1b9d37662a485411bb148de3ca8128a46b19dc859510381aa022c881433590e21fd419a523393fa37a2917c26919f546c630b91b093fb15a42b589fc9a1304e409f8d1d06063422914c13d091e396e0948831099127f64fe8e5b244f16b42d88ae2a44b0334436430382960c0a8bcc9f5016d440e054816d82da066283cc6710f45256e2b4856f12b5329e2b4856b15b216ac56b4ca5994e32942d88cac994f16ac2d68ca69b0336146c083ff19b53fee09c81289cd701340248d189ccf02bc01381229ccb1a74354856b0ada12ec25c841f0769396e2b4856b1c932bb42d58ae49c8303042194e398ad615bc0f54e358a8e15146e64d8b8ad215bc10981d2913701cc03e80ed01e6226a68fc56b0ada)) (q (ReplayFast.packedGroup 6 0x2cc4323903b18ef22b43f8940d14c124c61a2836505661b6c34787e1281217b410f932323ea1fe431d86410c8e2de445a8c7718e64234284893108ce134437984b9024a0c041828bb58532407a598cbb506b22cc2a07c2250ca60a4c13f4c798b7e31e23aec7f9116a1fdc3ae84650a321d1c2f7c5ef09f950361a2932306b228aaa05c4b90de64052a04c6db0d6617a2245c6b70915501e2d68894a0cb1f043da81dd216207122f6c34506ba0d6c2f686b7280d17b61ad835d068a0d9415986db0d1e21343ed85ed08c61b24a03830720ca0b3aa03d207142a087c8fa863b14b9419637e811320c9501622191b089170d1436d8365056617b4347884d0fc21f6c1839331059e1bf418080f9026e0f442458e5aa8070ec425f54018c5e239a9ffc62d11cd327e59c8c9f27fb087c9fe53ef8c8e146c3a353ed8c8e14743a34b798c922de22f4c2b306ca17a439693ed27dd4ff631d91f48c0b17f4302867aa7f71bcc32c859ea6d31bd457b936926754fe603e807b06494fde37983ab09692de63238b78a7eb06a41c045a18c9a16822e3c5c70de619341d5859ca2cf0a6499c50a3a676199c18282892146459c8e153f386ca475c53052e98c924ba29f8c60f0505472e11491caa7df17a43e953ed913a17c47eb90248f9b16b40ec87cca7d70d6c365c6cb1f81091610e828b048928be32c8a2ea7d3193437985bf0b394f9e80b86faa76f19349db53e58ac2479a994c30b26514cae31d932aa7c701ec1554c6d8c76191c63653e180a2013c0c4539f86d24e7a9e5c29127954e663789398a7734ee43854c89852232229efc21f23e94f76108930517514f6e0ec87f30fc20bfa9ecc32506fd4f5e2d686db206621342c982f30df54f5629680c727a9067603e80bf2159066e0cd806103394f5632f912b07624c2c217828307c60a648c953d391ce09f410690aca7a30d343e953cf829e04ca9dbc62b276d4f361f18458a79708948e1536b8e46087c1f4936aa79308340f653c783b2164a9e2c6d520e5117622e8d44a78715ac2ee8de8a783185c1459127191f323c6f352cb812a4b2a9dfc289277b0c141bf4ca98382449c65482d2a7770ac436a916386ce19241109162a05b0a2c8dc44f18e3e479c5b084f1205947ae36a871f0ac216c48f548519fae21429dcc8ad0fe2475a9dbc5bf0cf54ed632583e920954e261f69388a767031c0c8425b8c0e096a9d8c64925d54ebe31782588b2b19042ca48618696087c3138860a75b185c43853ab817e09f292cc20924b14ea610482aaa74f3dc47ba86f71ead4e96021804105dd4e8e1d886f30cae43029d0c0c704f917b638f85eca73f192481d51f1840e07a2347c7f323e117b62f6868f16c21fe48f8c8af23e117b62f985eca73b18ec975539b8322063404d80c8a68f194c9a353778ac60fb49bb53998a5e1d32980c3390c252ffe2988bfe821b4c0408653978caa16729cac6310b154e4e29890d2a7230114021858a8aab10e42aa517589da45d28dec6c123794e3e1e7869aa71b0ad489b538b8dd616729c4c64b10e14e1e02980550b494e0e9c1892ea6cf18e49b353858f3a059a43fc1d910fd164e31c85ad0dae164a9c1c6330b0d4e06500819882db022c06a816ca6ff03ec08c537d8b5a1b5c37d4d23805e00c4691537b817e03d29bcc5630c8621c29bbc64320954dd606e8c62821b04340b9537390021e5a9b8c43d0cc947068e08664993b082c13e4c89844a3274644901904ad4dbe32a86ef0b3d4db6021803f04a90fde1fb8668a24b1b6c892536b8c5221c29b4caf715f616b4578506f8c7a41ba9b3c5ad0ccd4d9604b80aea6c703ac05953618dd6167a85cc5a7037e16121d7c055075e00ca663c5a9198d216e42d8878997316b465c4c9d84b64aa413e4c8984b64aa488c4c75993a322428b8c74a09f1b5c31c85ad0b2642e437d4fb5a09e16147da858aa6bf14a4063818ea37b162c8de81cea0d7197c835535d812a02c29adc2a326b318bc33f535784420acc3f1c1d905fe09bc3e887e2a6ab3c3c1208e26a38b1a448e253538b4e199a9a8c22f20210306060842ea69f185c2d8883510aa3d041fe8664a69b16c499dd1590e153c760ec8f1d26750cd63918334a69708642f351b98c76185c38585b123714d262d58c189b7f36fc5de5347844a18bc30953458d7a16c499853438bee1a443a5534186fa0dec144830523df47bc3335337868e4cda99fc6230d7a16c499891bb224d4cf62d8933c90a7185c2d4885326754cf61b49331229a1c2a3e9c7d32075268622989a0a24346dc83f9120a67716a460c533983520df28ebc2b1068e475a99bc2b1043e0cc43fa87f30f921f6c35e81c11bce0b341449333860a0de2998c3070db61bea948c5632521001e09f8006862f052418b51af8bb246ba7e8c52d1fa124ee2b1893a9f5f1c7c7d7532b8c324cc28d5c54b2355497609f925c821f04ec08751df88e2477a8d0c141234145be1ea916e9fd301547f448198c3620628fac6e123e94c860a49320a6270f449895307819a4c1a631c0fd18c54bae36a92eaa53f035494f527b8a764ac22cdc08d24f513362cd84cca3bb05148d351878c8e4772346c219230d17b62f6868c8f9b18fc3e6411580720452991c2b32665484e31d9212a613053c991412b827a04aa977c14126112d0e0288b42a5a7) (ReplayFast.packedGroup 6 0x4d7411a83409a0316ac0ec8e1099db21543fa4cc18446000c02e411da0260472657c0f92495327e1f588708b3f40e4911859e853f0a7c9ee4c9b8ad24f0a649c72126ed322e10293208b3703442cd4c8986b24f2a642c6df27d9165636e859498ff188c8934c798c5a446a0dbc1b722ed31de7fb8087009e10ba2f6c2910bd931ce3119127038233b2637c5ab197531769cd80e503212ee615993db11552e2e880876a8d1f0e0433f83190d1d2dfe1f0845896f317dc39b4b458dde4e5a03dc08300f523be32e90848c6318c49c845bf8b7e161a472c5b1167e476c470407b80f6116a470c63d087e1992468c36316a52336318911a917316c457548ab8566343a443c0f922d11fee08d8ad48f63088419847598c3641ba385c6f3280517ce1c3839a8af31b3445c45678b4e50022b2c43b08ae3df227dc43f0cd113c631d8664890f035483b43338c5e322208dcb7f02360ccc569834f89fe2a8a19bc6250c3e2a6a199c11b0a0a046c2808a968617169c2bc42d18a022b3a167c50114a90a36328911482372dfc08d8adf02362b2408d915a844704f472d41638b7647548e1411b86ca046c38588ad0eb622bc42688b110aa18ec16786db05662ee45bc82230d664cac30c91b70a060b440b28163065a13d427885650ace293c18585bb2796234446685a7146a1d4c33286670df24cec14693288617159c2b2856111c223943aa81a90f4a13ea168c22302360d9415986db1772140c30c870b115a1d6c8db8b79116220d445782cf0e464ba452786d1110e2a6c9e58a3484472de411b8bb906ca046c38588b116fe0b3c36d82b311e623bc111816502c60b44530830b15d24f2c5518a470c360fac8b18b45069e15942b3875886170d9438588af109a22c441a86db05661c8c2b086b523724d348d88f41167e2d8406f830b06120f24232805c85a3058c0b288ef11e60d9438588af109a1f843ed86db05660c1c35b934526620c0437e8ae90b4e16dc36686330b0a2a8c0df861b07d60b441668c5d22fa0cb445587830aca43da111c23706ca1c2c45687f1116220d45bf82cf05664ba41998337148e17ac11185f314c20d3c9e587fb15d21ec435a91b90b62121c2bd45f385660d9438588ad0fe20cdc2f992e9148e22bc42687e10cc21b6c39183070d6e4cc489282ff26d2169c23281d727f62b125bccbb916f22e2c5e0c50314352de65dc836502361c2c458863b16fe1c8c515821f0c3a224c0b2816303522de443883eb15452de65bf88ef11e615942b38b7897730d9408d870b115a1d6c4588855106a22bc31d82cf0db60acc3918c6f0d6618648db8bb914aa236c46c86d1110e2b2c2dd86cf0b4e0e648514bb9971628825bcc7530f4613ee0cd8d40823713ec08d896f959e19362818a9e89f7046c27d915b05660d94359850317160b3c50d82a30c5e363c36d81a922ce0e044b78305115e1f8442682ff0df6169c33d864d153a076451a44fb82362b24167916728120d245c586b3059e2884151936d27ea4f7427d496fa0764e7c90244fb860a1b6c46d8a5514760c6c9cf89a1115e1a044268fb28237046c5bf8af682372dfc56f8b7f059e0d9436d82b3023628ac151862f1b1e459c9fa8b7909f60c1481d88af0fc20bfc52381d9177113ee31782a31b1e2dfc16783650db60acc9fa8b79060a40ec45787e1109a0bfc52386db03b22bc4574864d0d6a4f9a08dcc6f16fe0b3c1b286db09f62f0445888ad0fe2459c4b78aa32646087c1b283eb0c52046c7d78ab518f22bc227dcb7f059e459c52386db05661c8c9cf92e9116222bc57485610d6a188c5b084fb16892f06315903b20aa191c4b78299178131be5bf8ad297834edc6c78c7297732bc451582a3276d25be5bc8c7912dd2ede3178d8e97170d2ca044887909a221a5a2c7230c92088443848878ac21ad44438b44970f1adc9984b7f859e47425a2cf41167e0e44260847c967f1ad48f44b39889a47323efc3dd09091eae17893b71fd9046e32388f511de23cc47883650566087c1a393f326d60cdc2b085630aca159c0b2816315d22bc400a81a9276e1f7c3d48789054e26840cd811b02423402347c31b134118de513834714b9122e1518255260a122a2f6c22504ad122e12b915f26b50b3e1a2848b281217b431b82cf1672143c63b908c859f0d141b282b30db6122c347884d0fc21f6c8b183070d6e4cc416782cd06020bfc37e81f9098a1eac3cb888a9263031c148865f22311eae0d890648c6f0d1424594090db60acc8b185350bda087c99191f50ff2190432388b5211a144c28787ab18fe2e1c9ea8c9a891717b41a286db0916502431b893117712cc61e8869a92630d14159916317160d6459f821f264647d43fc86410c8e22d46578c6f211a324c28c93d5190918de498834528121b6c15991630bda18dc0b08a470ebb06a49af46378bda122c1a2940912622dfc59c86db0566458c1b283330ff21d7445a870b2076423482a86370a122cc423384d123f62f041ac8b4496732edc1ac8b3896ff0d1499187f9116a4234284821f23ea190431d86371262502436d82b322c617b464f85191662119c26891fb12de3304063829900b64f4a598cb7f1662322a64fc345043e47d431b823728121b6c15991630bda2e1c64f8b31818e0a64226805b0cfd24c61a286db2812122c2f6893106ca)))) (q (q (q (ReplayFast.packedGroup 6 0x33cc6d94b93907a33225c7c5690ad62e4c5ca85a9171d2f1e300860b178d303e300860b0d5642a45e3c36f04fd2eee03486950d3a1c3c2b4856b283e37a25d5c5690ada2f4a5ccc5f920412d2665c85690ad62bd46378cc296272c4c1e883cf1b992c4e8a88dda9137226c6f449cd8ad615bc91649c99b6e15cc6a7489b9ae2163c6e4483d8ad215ac65f47199bd236f42b98d5880d315ac44d80690e1a15a438c90b307c620f41b8855c91372724034831d1b16182c2fc86950e6e095c4e6889b1b3d281665d94291789226e2b4889a939b182c355833a93931c6403485690ad642cc1f1883d0e1a26961ba855c91a323445d549878ad22e645e38c2905222d2238cc0690e1a17e434a871916a6261c19182a9286232c24c3c69d0c021824354856b00a2013c02a8a05086212ec4e4907d13991c6603485d9107a1c342b5856f043207ac30085f90cfe363c65e89a50e3215ac0288987140a250473281d9139a35ac68a84911ac91c6603485690ada176441e8601073617e433f845504321aa48058718934b18042b5856f043207ac305827e907b180441e860b0ad615bc10c81eb04fe26945f98569195601a42d383050d5617e434a831d06de0a445dd873706762d0415786bd196a2c4c6394b538ad215ac5a949a5934a20f25a9c3e3246926962b5856f043207ac300860b0ad209fc4d28299202520f6034870d0ad615bc10c81eb0ad20c741918d8b16a626941f190b3181e20f469b8db2907b15a45c7893d107a356269bc5690ad60f8c859867719e7099c6bc4cb18e6e46ba607c56b0ade08640f58d7096a71aac2b4856b196232ac5c68bf3177607646b08d4706c60704610911d16812696034831d1b161c3430586ab0ad217e434a8c0f06e20dd439b833b04ae367c44dd3971ab120f65a989410382485444d8b0c80d315ac2b485dd043250842f1808328620c9463c83e507b20ef4330942d0ade07ac300860b0d5617e49ad867f107a0dd4607833b00d20a6e51689a5152101a69228d371b2e36546a48d5f1b26051c06e804b03e601a414d8827081a112467991411b2126961a58afe90a331fc42891d692c325846ef89a4a86b0f94a19c2171ab535366a88cd707fe3532a18c6010bf20dbc33f509d8c0217e484e539796264e5c5e34b13962650be1a6834b175550b62b4856b043250b26c8ccdd1b220ffc6ca542d87be178a663c20d03d10a962b4856f0086083c15281d0941f28142d58a0e997f331c65f4b49a72e2d241a38d48a72f32fc0e08b48977f15a42b58bbea3430b1c8d04bc3807607f48fb4bbf977e16a45e14d1799a2346c1ff8d16998b01fc03e85e0997b15ac2b69396997315ac65c85b10b52331265cc5690ad632e465e542b8ad215bc125820f03a150a60e08b469bbf0ac435e821f0382379c6ef82cca84f0f74240542580164b3aa11c71307ca3c8a928c10724a148be9178d6ea78308749e0542187c6356aa0fcafd15d616ac579541d8bfe181c33d446f8da24e94237541b8a461d32a0cc0d5282f04fc0cb509787c2425a2cad07b20921652703ced31c0e08ec76b4f179e9e3c5c11d8e2aa82b0d3446254138a8e15147cb541189aa1c3a9bdc1a726f5176e2ec85db010d50362098f90a30f0fa48c3506f8c8e41ba648c5a91511149e293907499070f5c41984a9005e0eca63ecc7d0a2614646484c7d9906143c63e540980a2015425f5403891a124475d53fb815e02cc3178096a7eb04f48b2500f87aa403c22d841b0c254ca6296818ca5b30b6490751d580aa4b6273ed3f906ed15f615a91d485a722b43f888af0fb622c43e488350c46087c15883470d7a070463f902504860b3499482d30afa0f2c1018e7c990f191464353f38696087c1b393ed8c921a12818c21505550bfe1b182b3206222ac17f933385120d1499953e787aa0eda815c6e320554f7636e874697731b945dc497fa3ae3eec64245a58ad61bcc1d886570e161abc2d2810912fd4eb61f880c5086d1d661458758a2c315849d648418ac2187c4208fb89ab715ac2b485e28d0b356c342868722c11a1681d86851ab54f6e30c872c990f0d8c45581d9190e09ba41ec21303a108ce15d823320b917be7d3883d08ca14642f78d44a057190c81553d5831a026c0c853cb8da2010c02082ec93072fc44c153c38a1614445ef539f8a4a47e26e5c6d91b954cc631e9330a72f0f641da53778c8a16429b8c5250aad4da61a8837aa6bf3d2c2b98efca047408c835534d9f4e416a9a2c3690fa54cc62d89370a6570d9c8dc53298492035c1215321898210e42ae524b823629e28a6c6d5278a453459f47fd8dbe2b0a2f4c34b0bd11a2e15187fd249517c6522905b14ed10a63a287430be21a2a143c61108520a1a964c28905054afe11093888d1f18bc15183590d1d492e31793050cfd448e38f864707d221c43fa88b122460cc2902c63b0e8947a609f92c8a3b71b842f446738ce6184a5e7c369179d47561a8833ca39b191c28d873ea38714ac3a651598daa45649e2517789c645a63618712a24f0f5c1db511589c64412880c3e3257d43de32d9084989f14c462750a38a261b7c839508d8c9e4212837c6d50e7d41963668584a0270f8c8594fb388ce135425c4faf8a5e1d227a0c0c70861396e10481b904e6079a708d14d1a89350604480b69a1f054c7ff42358162) (ReplayFast.packedGroup 6 0x1bd44fe88271a6927f66de8bab162610cc68f8c3b1622133c68e8d53009200ec0ff869a904f15ac6988d271a2200ec0ff804900ba1224248896b1a5919f62fc824f247618246de8bab19922c4c2198e35008a18044fe867d042a03ac6c38cef028e36dc6e6805118de402c04983d319f210c46e1840d104d33be30085f91b7a2eac33e923b086634e46ed8c7b255233bc6ba8cf09bb7085471c4d87842a15ac2b78d351a62349c0a381ff1aea07ac6944d758076361a4fec24f247636f45d58cc9162610cc71a856b0ade35d469a8d311a4e27f40a3803b03fe0c7c0f58d291b0f012c8fb4d75849e48ec6de8bab199210cc71a8d1f063a27f2637c05118dd347e6de8bab162610cc022856f0ada376c68f814700a203fc69c8033012633ea127cdbd1756332458984331c6a011434e85690ad615bc2b686950e2a361c732824f1bba27f402880ff1a6a00cc0498cfb1a6e34e413090e31aea47c4917424f9b7a2eac30086ab0ad217e42b786950cfa438c174824f26c53996219869d19921a5438a88211b7a2eac71a83030246377c6eecddd2479377e0138bab0c02182c2b485f90ade19f405690e3238e48826eec9fd1a3f10cc6de856b1a42347c631848912d520864108dbc99531af46544cb99972346a6e4c3c323ed36de0a381391a3936ce026804b1ac9365e6e8840119d1361e0a381451b0d364601d803719ad34e602384331b7a15ac69b819904c21e8c3d489f522aa101c80a8d3910da00ec6a892d71a9d34e60f8902918f534de9c0925499ef037467b4d1f9a6a374469093751bb6494c6e34cf394d6046c5404c9185ea491a556c0fd044510ce2198d431b7a34e46c58aad0aa605fc67e4aad955a33f40bf8c90997f108c80a4c918bf2180433c8f291bd233cc6488adc886736f42198d1f0ad636f420390150d3a18043548d39197e34dc6c68477035205f425d8d909b1715a42b68d8a91db292c08d8a4c918f232c476811b118d351e1b28068910f04dc44347618c460d2c3b04d39975636f268fc56b080e40542b4856d1a7210345e98d3a8eef060c05244338eee36f42b4856d17a636f42198cc99b7a2ab61ef9004886702d43008609086610c46e386010ad217e42b58aaf19922ab2219c6010c1217e42b590150866347c33c8f2924651dde6de877717563752657c137195d34f6279849522c9235e2b4856b11ad34961e1931091af19dc7914777873a0f046de8d4711ae1dda66ad4270735235e304839d0c0202d421c84311b7a15a42fc856b0ada2ab455788d707362a4c1ef840119d233262d486791561235e304839d0c0202d421c843101d2209e5548a930166140c8968ab48eef182430080b5087210c42b4856d1a4a1ddc46b886719911dde06985690ada33541cd8089080202ac1ee87771a7a209c2a184449a8f18241ce8601016a10e42188d471b2e14045544d978c120e7430080b5087210c46cb4d478c120e7430080b5087210c46a38d971b3f140c5544d478782034c6a34d978bf21a543978ab4904315a42b6808307351d9e2228767104136463a585329b1b15a42b68cc99992362e1ee839a9a8f4c3496b49558c0215a42fc856b0bba50cc33f494f92aa253a69bcdcf081a3712679cdd51bca14f46ee48b7916e33cc246848f1a3133ce6e184951a39332635486950901330e86d8172997f103c2098dc0997748340b44cb98922318a65ac05100aa12ea490c2fd124132c613587d4994b0f842774c918ad215ac6524c6f81fe411a614c5690ad64902607c54715310d3e950834f15bd1fae19582fd14c91efe09d82f703b60c543df87ea97f72b4c2828a96978f14ec09c8198941f013c5074bc58ad615b49f34bbf841209dc814489191221be25ddc2190e1a50825cac36515112e4e06e8198971f094c8a04b49812602b20edc1f705ee076a5a3c20d284128162d585a915e920f62d3871080d301a46c68a7b1b660bcc2b5856f107a01a45028de9130f180430585690ad6261c13f82990bba284634e85690ad61a54a118710941f01042b7856d013604040194a0580d21a742fc86950b4e239c3888b48930f15ac2b78961841a07aa4adc7a3032d25065318aff06922a4248bcd151a42163c68c483d83de35c2034c0691bd22e3c4e680690c02182c2b485f90ad620f44a089170cf62d246618bfb063a07644ad8d4704ae281248bc941107a2e3c182860b0d5615ac144833b130e245c6618bfb184e1b94322836326ad245e10a8bbb02ba0c943558b8f0c160cec14486950bf21cdc03483050c0215a433c82a3055201ac1f0909313f2284448b942f12c1261e10a8b8f1776057403486010d5615a42fc856b0d2a0c749d28b490cf20aa41f09093141e27e24a0c83d171e2eec0ae80690c021aac2fc8695172608544c3831d274a2d2433c88e705520f844a08086930f1aac5c7860b0676085414486950bf21cdc5dd815d060a15a48ae8987064a2efc65d8b95184e2f1414883491bbe2d1a5dfc6950bf22e3c39b8bbb00d2180433c88e7055201ac1f089411fbd2e4e41e86950bf22e3c39b89cd00d2180430585690ade19ec5a48b93172a0c8418e8c0f03a62f146138257069228146a4483d99720c745df85690d2a17e45c78737107a182c355856b06762f1c1a48c9118492f1e6cf8b8f80d237a44e68bc706de01a484e8b8f1ae2)) (q (ReplayFast.packedGroup 6 0x84668808f19a603f404983a5124a3fea049c00d19c212542488ce719ca10942a58b7e811f01740068ce1070a283c0c28ccf19ce125402bd2d51115008606a80010eee490c0888ce9019e33345df8cd9001a33842c78057009e4944010405780ba15a42b5804313d215cc66b402181aa00043bb80cf199a2efc66c9243022233a40068ce10b1e017434e86010c161aac2b4856b004250ac66b857319be417454481870ea2351c5fa402199a62efc66c811119d2182c3558cdd0682008466f856b06562a242c780c501223382010cbbf19b20444674804f0ad6337c19588c91512411c2c78131178a3382000c77701ba018402e83910ad215ac2b78695007e438c0008cf7169235440278093177e36548238d6901ee00842b98dd100ae0cbc697816518de023c6838da90f160b243f681151b76061c6c2868d1bb10cbe2b7856921c635444338d07229608dc987416581ba000468d877719ee2efc6b48b491b2a182c3558d2f06821fac6d441198656299202bc0dd000215bc3bb856921c6354467b8bbf1ad2013c01f8093208e03dc5a480610f5a1ecc3c4808f1a36015c6d4408f9b2a00fc047402181ba15bc3bb856921c600046a88cf7177e35a4027803f0126411c07b8b491b2a01846d480210f5a1ecc3c480571a36023e6378d070592046202bc06105fa19c2010c1b100c6071411b92208003033c0008cfc801b108c048400180021a5402e8391009e219c35484848003013c01f8093208e1ddc5df81110ade15a4871805701961aac0108001019209841a1808f012205940068d5882cb03dc02e856b1a22344c68a8d19122e06c41c2919f151205943dd40918ad615b4978400d80ba023c2b98093019600040648777009e00fc8238bbf0d3a15a42b58c6f030e04c48868bc500d200346858d0301223412006c0930d3a032c064910d00d201742b9804f007e411c07b8bbf0ad215ac00682c9169236646af8d93012327742c78c96801b0184031856902321e0c3c4879b0f6649840e38d291ada00344ee8168811f1ddc0888de880030084027803f0126411c07b8777177e04442b7856921c6015c030806500c6017401e869d0c02157c20384250846200440a8dc71a4235bc69a8d5719960e1463781b11a1a1d446d780690e761cf441081190f061e24406879b0ea61ecc1d08091011e000493084930a3221c42bb816b065e21ca410cd0d0ade15a48718d57059228341b78d9a902b15bc3bb856921c6101c212842310422efc02e869d0c02182c355856b1a52349c69692750362163c40a875120ba34ac54487c100d20d9c8cf4821818e15bc3bb856921c6024c027803f208e03dc203842508461aac34e8bbf032a018402e83910c02182c3a8818d20ba01a463788211a0a35946a789c9116e1ecc3c4811924d20b2441b48b7a4c20b2416388379b260dbc6c14821809e00fc049904701ee1ddc5df856f0ad2438c02b8d7100ba0e142b5858f24ea2a2440781651a960d9c1b28b5c82cb017401e85690ad606c42b9875502ca325a400c6ab0eee2efc02b805d007a182c2b4856b1ada35546998dc51bc206c41c285730b1e49d464b880f0eaa41740b28c2282230f8c46b40218eee024c027803f208e03dc5df806100ca032c02e88010192101c2128423004235b46b28385092a208409440218d521aac092811101ee1ddc03080cb106e3fec09388b705ee008410a8d89092a360a41bc77700ca1e543c788130f4620dc6e2853b033520de092805d070a0e8493a8495116e37841f088d6904f0e141d048018ade1ddc2b490e30126013c01f90470d521aac0928111177e018c13088370f2e20043e08d291a4e209c96e483781ee1ddc5df804f00c2032c7fd812709122f1441b82fd05ee36946bf926b042a055484b8daa906f03dc6b08d6505ea49ac6ae8d6b042a0082400c77704c2024c056804f007e411c07b8bbf0ade15a4871806500c601743cb87910f1e1f043ce88070f4620044138d611abe0cac0cd816b02ce13fc0078392904f15bc2b490e3007e018c06582fd05ee352c6bf81b1042a2d4c0aa81dd010e36bc1ea858f1b49200640087c1106e209c6a592dd1ac120de6af92dd1a91209e195836a90431e5440983a08eef036c6bc4715a55619f64cb8785284a02aa02ecdbd1b160172223c0fb24b910ce1e2886c87bf1e1418bc7a50335093e3b18997258101766de8bab00b9074e2a2819880bb093c219819500ba074c67284010aba303a0e9c43300ba36f42b4856d07360ef471a814703a6132458887a71725074e219814700ba36f42b4856d049e0e6c1e983df077a02140418d8d1c6a15ac0e98dc71b2e2a741cf844683a71a7434a81d3040a07fc18b867d0e2a10046148aa08cfb15ac2b7923b03d631ea18bccd72476336a0e9c4890eee38d42b4856f0cfa00dc6c8923b03a6336c16086f7062d1dde9528e6a8cfb051c06e8e3510da20dc2678e35032a1574653405d9b7a15a42b6824f07360f4c1ef83bd00e236342198e35008a37346718dd11b82051c01b80d5009a19f4413805d092212344108d1b0eee373a413c20503fe361491d8d50904312442468d1b030e373a33ec10101fe32e4697424f886636f45d5824f255233da127c6a90d2a1204127923f10cd093e4108dbd1756332458984331c6a093c91d867d1a120c0c0918ddf1bba) (ReplayFast.packedGroup 6 0x18843a98dd7049218ec02189b50d6612648a685a7264a26aa2c5c6c3059a0924020804508fe1a2c2608753136a1b348a689aa859b140c46c424984920b342c1c50313a509262c58019117e187c45e8583049227447df889d1f4e416c4ba424980ea01cc03b8079282a087432482cd0e3e01d4039807700f23ee442088a5106a09241fd8fb7118909267dc889d1f4e416c45287c9059a087431282490382250a2c1c61f0032162c4e085830bd223ea2c1c61f059a162c4e086250c92160c4848991043a0d2c34245838b1627042c186b910c2232230fc2370c3e011436785828c3f00fc021861f068a222230fc91d1206192430f82cd0c4a1f4c36a86df0dc225a44be8041008a497a48ec6b90d762742481c019117d187e00c861f06ce22fa30fc019007e010c30f88831245187e1b489a712c50b3600c803f00860b3448e89b3124e251c481861f06ce26e230fc58b1356187c00c8927007e010c89089b9910626224d3c03f0086220a4a4c50112912596114825c923b0b340218045123a26e449f8583803227042c1834506b226a43c588fb1de608849f64583808200fc021888905ce160c47f491d859a0104021890f06b225ec1738583863a269a166c2cd0b0626ca342c3670d09160e2c580191382160c2f4c92f1246247435c85e88b07162c2c1476186961a122c1c9ab0ec22622166c6270032259437082cd126a255c1b486490d764f42166c0770032006c0f38043008a0b345de8583124e251c4d589af06d207040ec8eec859b0064021804513ae26d44a38fbf055e0c1c1a688a3113a1f6c4268fa7059a2e1c82d81c10b4e4c9449749d78d661aec4ac49d18b1625322dfc62b0b7d270602080430da20d447e445bf808601142df49b98c5e240a4d3c6d1008200fc02189a7023626a47e48901111226624d4c35906a224024d3c03f00862bd448883591111263e9ef8942931b1b448674971922618c448445e98dc217a24b6c63b0ccd241e3168dea901b010c022880c882301040218410920b2594281896c91bb075c5de48d7808a27cc2c18a0690530124657401980321cee6eb871b91ba236427f88ce85f700fc02180451e02386c11d8f3a8033006417d88d88033006447846218082011423384d109050bee28182fa803323ac46b80410032005c022807700f218c490385e708fe130438d8fcb0e66243c482890902e6188238dc07700f218c490385e711ae23ac17d8629008a0104364848508c611fc90386310032005c9f5873302e61c6c4e889d31292263435a82b123d51c6e26088e911c618862d8914d09e63b4217dc9b50c42235c021804505f626ac31893250b1626e42d389b30d6618ec24cc6d50082011423f868b0982269c37c8e1113510bee31086b50ac2235c36a8b130982134417d888f113a2cfc37e89b3060a3264903890313723efc433894685f7269c46b871f1f4e20a44d4875308ca12643a1886905f62592310c8cf141e28342b886210e76169c38d93ff13cd207e18382af05991c6e38d86210a0a275a39dca0d0ae21cec039807700f232642f38461007e01147178f8d07fe3e7239dc621141e283446b890512da046c4c690fd129231fc8dd8b868e37273c310ca0d0c42283c35a88d70daa158438f8017003a0fac27f8b1309821c6c39d83f313824534323906f0a06278445888af13c6194c3168871109a1c9410d86f90c2616ac2b589de8e3701d403c8a0d141e13fc58984ef08ce130431086b511ae1b542b8807716721be444b888f106a421c7d3857b0a06278c364871b13be15ac89586f30bce25c464c811b120e263c0e090dd12951c6e46b907b0e36207c2848801873a075c4004b398b4e16ac89589de96270104022847e941f2b744da89bf0a0a282a4dfc6c9137d283647186cd137d27f62d689e893cf274c2d889d093930d3497549bf80ea0104022807908fe46fc24248d791ae23da2c5c043008a1b34315858a88230d6c208491789fe279a45bc0750082011403c8691116d235e4108fe2916f1a7c37884ef0905219e02080450da24f2c41bc6ad090920860208045102b1a4434f8484901b1b048704801818e4c2c99a47eb848223f23ddc9910c62267a3d6c9750c6226023c5c61f0c4e24223bbc98112ba0c1c5054753934e14644d4473d8ac2412c3e18de68e771cec4e78515137d1cee287851b13811b1e63f8347191d1a2e020804509a211fa318c6c70c6119c607293a88be70f4c2f9460b82de0af489b4577806e011c912455f902e45b49344493a03644640f3448b81a64b6a239c13920f10e064c98196868711cc23c86ae8683492c57d432f8a1e2a0a0b2c1111509045654781118a022a0a062c2c71d1500865418021150a1b242808a8e80431a4401091c31521008601086c3151900863688a4d0d621b343648a87151e024c54080c515160084047c5b10c76187c36a808f20e503160d480c5167229fa062c1a901262a043668a870d922a3c30f86d50da2293446586b10d22191c822851d116222bc9758835109a0d141a6883f143218bc151868b0702114c22a8305053e122c37e86fb2162402c8bd84c10b4e2a2423f92850b41024e268939e811f22c49759159106a4132010c5191505003602e83910d521a5423e400180ca032c02e80d5019e1ddc0009243199a04445df8ce919b2003467083850b1e))) (q (q (ReplayFast.packedGroup 6 0x642f4908f03d2005c039865b019218c402080431c9a391c719826705920b1c7298e5d06de3962132c01d0c4226ca131c043008a01dc03c880d0c6617942c3401d8cb6235403980790c42196c22d8019007e010c03b8263126a10f400e82ab1e2e23ea00ec0190c42098c49a843d0c7a09bc49c862507d201cc03c865b08b617a4318801b008601dc00e85090b060994452881d10aa1054332839d0b4e15cc5a281e91266163c7774583808a3e2a132c6250d761cb420182648ae7006402180450b4e15cc9c1401d803218841318935087a01cc03c865b08b617a400e90d3076a160ca068f9a8b07006400b80730cb60324734426384c618841378583140d098e131841784de23c2131c43d0c3601cc03c86210cb6116c31880410086011438e86bb04c61cb413284031e220b2474a4265808200fc0218df70592382a131c43d0c36192c1f4807300f2188432d845b0bd2005c00c80c9003601dc452889d103a215433486650b4e099420b8cf5073a4ed45a2826303d2392a132c43d0c36006400d807704ca09a49da81e71acd196e32d85e88d0b0d8c890465b8cb648045ff86e9116d195637293568c6318c44a5826f12922572318c631006a470c4af46318c42255c00c8919006a257c00d807700f21bbc37481e912a625642f28feb128518862f488211379187e37789bc8bd300d447b45bf806a006449e85a70b564dbc499458b9e8a38641208efc8a470884643425d84ba27f21fdc6bd222d09be13783fb09331ba435f84118e9617dc397426f84de26fa1fdc03513b226ec137891685f70764815426f9bae18c4471801900ea01cc03b8079182223ac01a920704de282436491d127d616c4897834512be4f0448a426fa04220842fb852b0ea109762d885ab13f5092600c801b003a01e48f286550dde434c29183b321810316311873c806b09bc01a82cd018a23aa01ac8bd120600d4208825d05f609bc124821d0c4607041fd858a85f7255c14588fc84bb10444618073006a006403b82ab04de0104021825d1dfa3a1c1648f4506aa3bcc7a4425d806a09bc1248073003201dc15580431ac5092631888e2818b10441378631006a240c00c807500e600fc02180770dea03141928249055616fc1aa825d13da24244a6828b060e3ce477a82411c25097601a89030d6a097417d828b267a23f217dc07700ea1bd4192803f0086255c48781c1060e3bfc11e8e0884bb01cc01a801900ee0aac481905b115e213403a86f5064a0da436a91b912ae243c18382fa8493031408d890306d209bc124863506ba4db412e82890452187c8dc87ba818b09bc0628355093218d44b24499818a09bc12489030c92104436a8077006a01e431886f50bce0d5424c807300320aac2f487ad007e010c35a86170b623bec8f78e171e860b0c3f545e9806a25ea24cc03512f609bc144849912060a2c47f40c580ee00d403c826f0c621bd42f386d50822240c12480410086187c0628289051612644b8890111fa1ad42d883670bd24cec16182c51cf1187e01a88e8818b09bc31884110c3e0d744718077006a01e413786310dea179c36a89030c92010435a86170b6246e433391ef06ce21f44a2880b018a15ea30fc0351206092400c807300ee0aac30f89712656240230fc077006a01e413786310dea179c48182490c3e1eec4a683672771187e02185b123723bec1b381c112891046137803512061924124804100860d6c87889c105ce0c1420886d50b7e25ec3d688ff0d6a185c2d8828b23dd16fe01a890304920da408d8999120240b43dd441184de1044475435f808601149c885890c2a4d4a11fc6d11f9100d6137803506be240c124803f18f20fec11f823b1c420d542df81c10f760d9c71345bf920619244c78944847f0d7c01a83fb18f2240c10e803f00863834784823f06aa162c4a283671e1d162e0218f0906aa18c4481864911c623242c5836705621d042f486bf0da61f622c5c90311924eec47543fb807e010c8134035806a0fec1a2826f240631e403a80770b7e0c942c545bf8082010c16182c51cf5162e02080431e060b2474443fb806a09bc63c890306be00fc021894306d24d52137c24911e100d6481835f043a1984124858b04de00d446b89f30b7e0fec4ff45e98562458a1fdc24914161b544ae864913021ddc1b482af0fc500d6124826f0b16257445d890306be0874020803f006a010c0e08de70f8e202c7db8c7f07960fec77e8e7b1c1a0dbc1b98f031da60504102848687f7010c784426fa416240c324835f043a162c318824906aa0fec4a687bb06ce475c15887f522c61f4436a86dd04de27bc46e89e887f71c7c481864906be08742c58355007e010c02286230bd2230c0e0873d1c1a0fec78945e99206087432489471312379c1b387410f85162e63c890306be08743248249138226048fa899e85f71ad402182fb1dea15cc37d435f84920d7c905803f00862224489435f84920d7c489862f0b1601ac505458b849200fc021858b1106267a2c5c6d5068a240c124916305620d644ae435f86ba0d7c31683451206192447e835512020d9c11082b1111a458c3fa86d50dba1f444888dbf12150d7e1a289030c920d7c1ab8901044247d447f449986ba4db2062c2c301890b3635f912e8493233c12485030a0a273a124c041008a11fc26082cd0b16) (ReplayFast.packedGroup 6 0x22cc43b4953834e0dfa4a8cbe718d22f824a6c35b14b9252e5148a5f23ae2a324a4c64127b9251e9c2877a928b11447204943825a3f1495b493f885a0f8c8d6493d87c6118249cc5971fd924de0d381a3010d24d63908c9e871f23ac1c747c384864d343e142458c3a0912499c6ed09b23c12497c6e90e2524b6076845a92530f6c22d4927912a4124822492381d60aaa48ec1a9123314a42ab45e98a4a17a246ec36911b9091601b803b0489245e07e8166876b07b40f7808500620ed240dc6e3073e190c28b83ed08ca206c20a4017802e425a2edc0170bb5245600b91d48d07005c341468f802e1a3a489c01718ed0a3600b828c875f005c1d74911802e2682487c0171685242e00b92fa9213005c84a4905802e3f72481c0172429240600b90d891ff005c7e8446d802e11b247ec0172105029600b80a4853b005c14e48a9802e22a2435c01710d523ee00b89c69103005c4404899802e226247bc017212523c600b905891d7005c82f48e9802e4002472c0172005238e00b8ff68067005c0194087802e021a46ec1d911b908e611e82391bdd0fce710823b1e11028e05183f291bb40ac8248c8491b3005c1f0908a91af04ec09348d5881e14e42228fb1256d00fe1e6803e8cfb035433e447381fa11ca467c0d5178d23260268d248f7f07dc3df446f856a11ba462c401181d230e30b9330917f14d44c148bd8e424afa45dc623195109be21e826e8917011c24546c7843e1b1a45bc29726f50a1e32f8286914b0d8c5dc4889826e468a441c0fb249d209e1df8826803b0f5c00e467184ee19c2433c1f325b92186067925490bf1bc4a0d4841819a350241ec6d121c920ce36890dc85d31b4417442ef8da20bba175c6d105d520c631c8f1c90431af4639480d8e424e223f5c6b722491f8e36a933a8fb30f8c8d547d38d2e477a3e3c01707ca085c4e345818da216023ddc3ff08c51eb609b80f9092a195491b403f8a7a00fa3c5c34d14c517ae3ad87f1056246dc2f583308eef119c26a8572886317dc2fe84308ea7051c0a286fc8e83150c770455f8362157a176c6d105d9074e0a381d28e7b017466f83ff1b511cee00b8fde8e37005c880424f806e093a37fc0cf088d1a2e0678d368d0f2bec32dcaa10a062b4232ac77f102602e400783a0895b005c105814f139a014c0c7865503ce07ac80d86eb021204cc25884ad0d5e28bc15f85cb045e442232ac9cd029e082c01681bb261204cc25686ae8c63050416383108c43055485e4251824e4dcc1b54097a64e02bc12880968bd3119c37689508bc701fc03e85e48b7f1b6431e839f0b5a161e2c8858390be10522b9c6c30901118e06a92c0882f0f1c1e78f8486bf185c36c84c511c909be1f4863d0829099618a8263a57204b212ec6ed0d865042124c291223209f480c93048487187410e828b048501e6157830707f501de015802f02e501d6073917e80e70f241c9406b807644f2022c13d0251010e221843d1815010600b80f31fba4254388403f8286123c2648831111500d600b8051138500762548833005e0eda00dc2f5249900664198c830846041c20f818e802f00d41318041002e09944d14017802e010415693cb0da24e941b780770032006c0f3873b003a15c4131803f008601e484785e3008a0acc491899b13522a242d581d91a023bc411d8f1e808b241420b4041808201141378305003a105c01a8fb9114622744268fd70e3601ac858807300ea09244c24075808a007420b8fb9113a3f5c03588a3109a09bc18280770032006c0f386b911561b6c2df86fa80e7006449988ab12ed01ae39d8019126e22ac4be4045803a105c0358fb90083005c3688041008a0d1441b93a480d7005c13189630e76266c36d8019124600d44d1826f060a01dc00d81e7082e007435c85610e3a1b440208045114a228c843884d16c24d242318a8926de169c37f84c10905007613188c9002e00d400c807500e6010401f801b0086011403b80790b0601ac36789f906b200740f3897505ce22241448363060a0c749a589ed26de18fc32a89e880d7160c20b8017008601142b9825d127e24241a5897511561fd43fc8855114e161c4f7806b13da18fc145835e8b0f49b420b425d917a15cc00b8e0f04b90d7e00b89670d420c74368883d0ccd09be433801684bb105c1a585830032006c03b81e70b0e21ec12e835f06c622ac3fc88a70e5a1acc13789ee86bf25d4315897a84bb005c368803500ea01cc03b80790cc218fc145866706be169c4fc89ef26de09722c3c4170fe21d6c455872d0d6625f22c1c0170da200640218045125e24fc2c486cf0bee1854315892711f6006449a85a7006a24f403b80790b06229442a90851e0e24b42f288e1272624a22c1c4170696006401a893d002e3eac2828937222a24b22b9c417002e010c0228615127e1e2a137c043008a005c36885890b4e24fc31584170d0e1acc3d88af50fea1704843897b183227ea132c2b31309098e4e08016803b007400b406b84de01aa00ec35926d9005e00e85e90032098c2b98265002e249a2b9c043008a16249a18586802f098c00d8077003217a484781e90ae6005a131c5e9211e188400d804500ee01e42f085e504c63c1c2fb91bc8ae73e0c1368f3684cb17a48478265003a26bc2d489aa802f005c03980190cb60324730801b00ee)) (q (ReplayFast.packedGroup 6 0x1c3423e870d0e063f0c191835b057e1c94354928b08fd26465f58bed17c620645ef47c3982e2d9c5e587c31835263e4fd89e70562263c27f899093cf0ac44f34b01856227ea51fcec71d920ffc6ff49f38d7e138c8f149bf888626fa3b4cbb3174a0d9c5a742bf9f8640748e4802f0fa60d6c1c8805d06aa241c35f8725057e27cc38386eb0ed2048c8c64a0f93be3f0c1ad8a0f145e2dc42d48b4e945f0d8c1b38bdc941f3f0c1aa8a0f16c90b4e4ba82d306ca13fc5c44a0b9416283e7e1835b06aa0d1448382cd11a22834507898527823092507c9b306d24f045e84a0d93062c9a505c36306ce29ea4cfc26104fa05fc06387bf008610ec4cf4a0984c209f40bf898893bf3f0c1ad8355068a241c16689de940f0a2c29149138182244a4ffc21f0c524dac49a8c648f933f0c1ad8355175a311c3e48c0281cb039404349fd89fe2e824fdc345149625345268a6327fa28524efc1d5161e277c5d249f99f860d6c1aa86bf0e4a1bb4233825d132a0c8c4fc925f203a27ca4fcc4d508ce1bb4181928b1f6612ec2968cbc93e70e448e4805d1a4527be5428a8b150629948ec850f208241824f6c4d9273d27a611091f493bf277c5d849e7855e2f324f1c053041a021a4f0c0c72159254e47e8953010d12b613e84ad0311277e5d9863b27be2e724ecc63b0c922c2a4ebc465158d274e86684f0931f0ac44c749d1859a075458749b982ee0df2225c44f0896021a120ce911ece3c3412089b8939f146428d8aa6939b465c7cd44318a6605fc21849c7888610ec55849c395b62a6421e8aaa93830da450949bf887a2caa4ddcad515060d9453649b9859228524dac34714c60d9452549b3979e2daa468c8d1173526be03f8085055526ae45f89a98dda3eca4d3ce1f204e3d4a021c043181a3072021c043180610fc600491b9d863b343318ed085a7246c5b18b4b16b62d7c5aa82d3214508e611c8e43047637ca4d0c0c700b5267e4cd8c3509fe31aa4cdc36514d126163998c268f7f3cd47af8f150f7e3ada4c1cb0306d22c524bac983130921464288c2117e60d8c5c6485190a22da41b48bcc90a30d9c1b28b588b5316a43e4c1d506ca299a2d4cfc306aa29f2121c2cd04861ccc58f4243859a2c5c1b28363133d075612188ad03aa0b343f891d71435075616681d5147e2c7a0eac24303aa26a44588835147e2a244ba901d1809075680e81d50e6630120eac6eb048622c441a82c1059a070463f85a71f520c840ea8f0e8b3f1ccc6048fe516c9090e4cd82430f921ccc2d4859f189e30222cfc2cd0582195c2cf86eb0d7e0ac41a391d71fae268c6278c508b531f244cd8851056216a2428c733120e30246038a891fca2d94145821d203a2f244188c048b531f244cd89070d7e0d1c8eb8fd70b52315c62986e90c3a429c80e8c488b531f2412189070b52313c62c45a993361f241218c4f134216a442849a1a03a31423e4c2431336241c16687c905620d1c8eb8fd71342311430e89a720aa310a4d3c2c10d7e1bac32b90a70b3e31024d0d1d71fae0d1c15882c1120e0b3435f89a1187a143c4a48aed0dd6195c2cf8c4b1347188c853459f8dd6167a4d0c3470c764f7c4d047c99532241c3e486e113432f6c5eb850f24091f26483903d0e66301a121c99b048630ac3e48bd90dc24fbc61c47c9920e311430e86bf0e66311c60186e905620d1c8eb8fd7214e40746204243920e115c4cd86bf13420ac41a3821f23ae1fd47eb87c9134630c430e89a7186a3f943748b6f214e0a2c1218c2d037e40e42e08c2f190e2f524d3c907186218ec9ef8bd49347266c48384571342268c4d389a9920e2a7a4d3caa5087e18f47f289a71469167e2e0859e934f18748eb87f510aa40d24d0c90713421ccc603843f1ef9268e3238515240a1d1c3708bda93431ccc600499f96523f94582499b859a286a4ccc0fb01f23a7245fcbf1117d0afe0178031057d253e10f91d7204a2e8245fc94f117e32524c9c50f14d926465e482af1749263e5d382af179526267868f311eb63acc3dfc1b10f7d261658e83631619260e1b383651601260627f8c1a92fb1cec1bf490389fe2cea341c6bb0692476a0d6c1a3034e176a0d5c1ad0356240c2ed84eb0aa21a0a481c1ad0356240c2ed8453242d25ee22a84530e761c5c33b837e92ef1abc23e839100b925d62d48c7e82df0af40b7833c90171ad4405884d0af61bec0df830505d125c60f3820b041a1c424b4c4ff1955259e04190e68fbf1f7c24048d191a20d941b48b4c92cb03ec8d0496385d20adc0f3495f81da4d92095c04902560f0c84f419f85ea067c4c988d687ef186c42a83f710e1257636a850f0e7d20662b1839f103117ae1a485ea92af18ec6a2934f1161200e96183ff1005254607e8168929710042018f7b12523dda237c35108dd24ee4848c9c916703349c0884090ef0d9c89f474586f2083c17443018dc21bb426a899508ce097418285a70602049449d47438a1e22cc3a287428d831bac2e086c10e211d1628788b3240a14043a286e114e91fde1ea842325ed1d16459850f0e8a255c4a587f71166143c323874310ee1b7c4a849578fee143c459894910ee2fda4a5c7f70a1e22cc89a850112ae2ff23fbc62d0e5e1b4439a89070a1e22cc89a87f71f960d544a549598dd6172c3f742419c4a090478649578a1e) (q (ReplayFast.packedGroup 6 0x7542b2810f08ae3df44df8b3d08762cba087c1bd1fca3f0c1aa80c7021a1bac087829500b637aa0eac1bd1fca3f0c1aa890703aa197c063810d0dd60a1c0cec10f052a42b40ce808508c10436063865f1f860d6c1aa86bf0e4a0b4c2b58959270e04347d48b910b9a254a086c36f06e212b402d810c85a7031c32f8fe51f860d5408782951f520c848564287837a075414385091fca031c32f8fc306b60d5416686d30dd6043c14a8283215a067413e821b0c220c8405981d724463d041ce82d31e16388c11d8f4685a73f0c1aa8345120e0b4c5708499099a18ec3208cac899b29bc3a38fbb264512662ca8a8885a7277c4fc8fc306aa241c2218aed05a6305c6138c131292119484042d393be241c3e4856313be18a42af89490c8224d4458429586de0dcc14a82970e2e13a4273929d11fa0b8c0b993e0850f031c32f89f91f8610bc835861107de0a1c141900906de3ea438b84e7251107560ea81bd1fca27e47e1835b06aa241c22b8f7d008614cc4ef88bf1b5a29448eb87f5138e31c463689fe83ab06f47f289f91f860d14483840708ae075410f8f7d0a66277c45f8dad087618a48918ae083ab241c20384571f860d540ea41bd9f860d5448382d30ed2115c0de81d580863df20dec4cd05a606f448387691f860d6c24c81d5146e29448eb87f50fa22abc558887f14d10756483845713f23f0c1ad86dd0f621efc0ea8b4e8f7f190c2b1821f0e4618a41f4936b0eda1fd442791d70bbe2d423d8c90708ae1b7452041bda11e06f236ec21f0e463f0c1ad83450c961b743d8862907d210ec6d388710fea475c45589fc8f633f0c1ad8345120e07545ce8bb1175e4ff48478bb28dbb27e47e1835b068a241c36e81d5173a281c5d846dd8ac6192c10f87230c520fa49b5876d0fea213c8eb88ab0bbe2e7a24cc723120e0b4c26689f91f860d6c1a282cd0aca126450a86dd07d21ec4110888d0fea20749bc85df0c362cd23d8c4ff16111b763b482cd0dba2c1a3b4c2d3099a313c0de46dd85a6159426682cd0dba1cf627f8b188dbb3f0c1a282d3059a0d6c2b28499142a22343fa9087099a229460c83050b4e3ea437481bc8acb3f0c1ad89d08933126416984cd059a06f48478c4f1659126616984cd120e101c2b242d3899a3f0c1aa82cd05a6090c311849912e9188e27f8b2085a70b4c7e1835514fa126416984cd203a188c7e183551521188e7e1835b06aa23441a289071366070427f87c285a713344fc8fc306b60d5448382cd0dea188c62786dd0e7a4074169473d86ce094236ecfc306b60d5436e46238c461332383c08302461f7a311c21f13f23f0c1ad8355120e0b3437a862309fe1c1c80e908f15aa0d9c16947078e461c1c1b18be327862642383cb8516fa2dcc5ba881917051b7651787690b522dc2311ca3506c6299a266cfc306aa133424c8850899b133424c8ae0899b1ce426689f90bc32aec28c8ac8899b06f47e18355150a06f45708fc306b60d5448382cd1602288c7e18345043e0cc43fc88b5147a29bc3708876837b06f47e18355068a241c16689df099a240c27f89d916422c244f48b18899b277c7e18355099a13fc541855f9f860d6c1a28907129e1fe445a9205159d13364ef825189fe2b520dec9f91f860d541a28907059a09440de843195aa142c563425184a2143c2898b3284a32cec2858b36837b143c2898c7d099a4ff45f1410f9f860d6c15f89f30b4e241c087901d198a283c7e1835b057e40744f98907127a0b347e1835b23c2098415f89f3021e277c1218b0306e6241c1aa898f13ce0d1435f86f5037a10c438084e70bc2083413e817b02fe031c4d587bf13f6010c2d4821f18a230fc61a8c570c46324c4d141bd920e3f0c1ad82bf13e6043c4ef8243059a0d542d3898f068a044c4fd85a911763142087c9e7057e1afc08792f308f9043e0de82cd1f862c0c8a28373120e0d541ad85a7057e27cc4c789e713f21afc37a87250e0213a4273901d0bc2478403e81f1041a24f438382510246252c0878509117e40842fb85fd127e12143568fe8821f1cf47e18373120e1bd42af86dd08863dec7ac8f0b1d1e3cbc7588179058e266417b810e8dbb27e47e18355068a241c36e89ef13091b763d887c90ff21b7445a88768abf26240bc8a3f0abe110c52142d3923e0b4a4a5c27d018e22fc4cf8a0884a33f0c23586bf057e13a41ad87010e4a279c1668b03228a06f44f9901d120e139c2f0820d00fa24f42d391e10e0e094494584848f9313fc650455f9eb23c2c7478f471c463cbc11d855e8e7b241c4fc8fc306b60d5416686f51416247c16984ff16cd09464fc802f259a03dc2d38fc306b6241c16686f5130e1cf46c08d171b66282c16982f502760942383c2cd1f8645141b989f906b60d5448386bf0dea1c94099817b021209f491c80690e7a35344fd8a0b05a626cc0e08982837b0b347e18b0306e6279c1ad82bf13e627e41aa89070d7e1f2438381bd08634bcc24141bda28a27cc35f87250e02139c80e85e123c201bc03e820d127a1cbc24285f70bfe1ab4235846904fe3fa44288431129606f49d68032929722fc4a58e248dbb1b8436e86df17c91c1e7e1835b057e2c0c0a98b99024611ac08186bf0e4a1c1c23e4b0393ce0afc48386bf06fe2c0c34f870108f92c0e10b901d216e17824f3c2bf0d7e) (ReplayFast.packedGroup 6 0xf1c40140e5809e03923ddcec31c321eec7a5499f80a6021a4cdc2fd248d009624287df004a021a4ccc9991f3a0f147c84999879e0f047ca47758f061e244fa8775256e10f496f49919322035406e8e149323380c06c8ed4931f23c47ec4983930638f40668e02916704e44594989809e038404349878a8e3df24c2d0c71466394208ec13f023a065a4c1c0d5019e37c24c0c3e509dd25ee2a38f4e8dff395476b8e870dfe3b0a04fc231013e0a024bac0d11c7d25a602a83d3010d258607e922892b7009c099493580a624d22b8c5710be5254e0238e36929f034406b8dec92973cb41d9838d871a121249fc14f255924d6485803303660bba48fc0b913ea256a219c04d0865241e046816892070f4492441db8022076a47ec50115a92386473829900b52346289850b15a9232e09f92c7107122ee27784891133222c447d14322f921461eb84a902a213ba3a2c3190e8921164d3824290870d941b38b568f03103496b8781104d02ae06c87570d3627d43b992b7087602aa416cf2703ea3cfa40dc197140202da1a0c341151d1fd60a28bc28fa708149c747c9922a0f9486547ad830612d23b4c20903cd1b4e09b82f500364ae418846c7a1fe00ca35fc6f30975175615883470d8e4efc41045c188261eb22c5c3c108161eb22aac55508020ff471445559f16100c715449b9caa10347a643f383fa080477e43af8b160c8681383f285ab046c57c42b9808629da15ac50f1571059615a8165056a29f415a82958a062a0a050c2b50baa29940508a1306d22a4414a8a8f15061a848e1850115090a56350869906b62de43a540a1856a175414a8a8d01421acc0b2d3eb151d02862ea82b50d42028454291c327d62a3c4dd850314f902862ea82b501422a045328295151a1b6c35f8a8b0d4213140b28fe31522428c45785c1105a21349eb85a70dfa2a2417a849b219505962848513221a2a42050c2b50baa4fac54781650baa0ad414a8a8d27d62a3c35986bf1516186416a9063152218ec53288cb056e0ae435081a90a4a1da40508a890b5a4f5c369887d0aaa1992050c65921960ebc06180a106411da614487c915121da486547c9a7ae21f49b347698a4a06a41d783ab27aa04bc47e42d5856a17548318a91052a2a3435f8a8b1196169c16a83e50da62a3c1ad87c9150a1da42e093c48f93136c47e93388da71304548863b14ca1b6c30c86b30df2225c44788551f4e1994839853909a22a1216ac2b50baa1afc5458295151a418c548863b14ca1b6c46586990da62a3c30c86b305aa1d845424769a0c60cbc54842d58b4e1ab435081a90a4a4d0425c855b05aa04bc482901e8da7169c5458a8d0c76299436d835b119a1cdc53e8a870c2a1ad49a081a913dd1706458885523b229f214ac2b50baa1afc5458043151e18647f28a910c760c7446582b70d421a6438886c507ca0a5454285c1172223f22e0ca651fca2a443708043151e232c1bc837f068a068c0d385c113c62a1c9d086b914fe145490446bf8baa0ad43508a65137a2a441b48a130ed22a1463c8761151d175635086d31fc61b4c35f87d30d42470c4de8bff2732423c3a585f7223617543e4836314ee29ac53784c50f851f4e3508699219d1afe35086d317fe26f48e186bf1fca010c88285d50982135484787c306c61f268d98a3c8f8729a45378a7514d629b4539843f10351afe36986a1238626f42d38bff0e461afc3e18a6914de29d4518864b087e088422b8a670c360fa4470887b1ba63eb23e1c363148a290c51e8ff3146e28d430d88e110fa21349eb8dcb1482434451c45d789fe28d22eaca7906c6291a2e0c5d50b82175c4b093ab010d1efe95482548da74fac15a819d0da60d9415a8aff0f63140c4dd4769976a0b548b347618a0226ea3a3ca7914de1cf62808a6c8dbb13ac14a46d3a7d629e453682b50a06067235fc6a11fc50b6616c8ffc8c8303ac818462392f6114c22a88990e760a9c1bf45a982b203c438d459f844a15a431986128b2b087c3b045738c76157a2b2c62727e5157e10f834b23e9120e23384d30905005e02780168a0f141c422884310121e6c1c9800f02d106d60da81ce89db0f3455644cd870a4aba1d1c40d25ae1e041d140a18136028414144ad81da0f6c0a9914f264e48fc043802b03922f4a24cc0ed07b61162190c18f09620622169c14713950b36079867707c6116a15fc08127c50a5627688fd203d0a1e32f89e0848725d450641d5837607aa0ded35d01e906765338aa506ca29f2087c36314f5010e7e1835b0086407427189f3057e1f4c38b857306e242ac2ae802f17a5043675d82f51ec5010e4fc8fc306b60d5448381bd04c23f940ea901d048604340878533117e0674143829500863e6a14ac365133642d45374287850e0a5464086e717dd0a5627f8ae0850f0a1c4c08a84850f0a54166828713750b363e48cb2852b0ac41598ba2850f25a414a863d050e298a14ac4ff18e10a1e1f5821f0e4618a42b086bd13ae479a0cec9f91f860d6c483819d186e30d462c8bdd0b3e2ecc6288c3f08ca18f430e86e70e46087c15985610d7a0fb48f3419d9f860d6c1aa85a9174a0d945ce410d837a3f947e18355120e115c32f80c7021a1bac0ce424383aa3f0c12181bd1fca0d54166828712062d02143c28706ca1cf458d42878c462c8a0eac907059a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10da0c5ca0f01931c945cc89fe801f003c1bf80e9141e0d7405940a593862c6c7cd400f941e0324007847708f2135426986610e4a1cbc80e8b990bee17f47d789ff0de6128c25385e5085a253a007c0c9001e19841f092fd1472115c03680e70a5a062c25580ff0952029423c89ff0c1b180c30684368193283c330800f06fe069c462939909aa134c23387250d9240741aa93eb0e5e121440a85ff0be60e6c015874902fe1dd493980c90de6253e4f88b1b13863e623a4c4670d921214392901d27d62054269819309461d22462c4d308c1205626984ab08e11dd6364901d0e5e121494985f70be610b23a4c7250d9240749f584710909105e5148a190236285a1abc0f108bd0b8e0c484a5031d003e007817706fd003e00792cb06fd01de74c89cf1ec5003e50787250d92407439785f70bf217f403b800f0a5a10da007ca0f0d921cbc2fb84d70cc2115c007817502f21d243ba93eb1ffd01de23384a70be627fc242400f929e283c364872f0bf2407439284d509a6135c330845701ea01dc08084771ffe27fc1ab86f10de6128c25384ab02e617744a982e3145e25d420b81f1139623140078b1b1f0d01de2698a0f203a1b24233848507360d5403b4775963620547168e6d0eea27ca58fcf491d4e0bd479f43b58b320ed258ec4a309560642001c0031ff5145658e85150a1e2dd258ecb890a1a2dea58dcb1b163a2adc2878aa8963b143428a8ad496372b84555851b15912c1e7cd8e9724f63ae24a8c08d12a127ce74c917d1d75277e2a38b92939f0b1c78c48f99f3646247a948159d2e3df47b08c911d71179e9448387102915ee8e0857a8193179c2ee807d041a469406448c7918e23e2468c8d1139e2aa428e8ab891a32b1c56a8517156d17864f98b0684ff17dc2ff827e839307244ef44318c324baa15ac2b508622b8215ac5e111a20ad258cca6d02362a0a15bd17b03de0adc1744b17a36a19a258ac6170c3a2892589c16f0afa048a587c029015d1d2e7e790d7067d00963a5802525452c1e62a8c4c8fbf025408081728e971f7c23c874b004a198483a922b0e9e17dc3978b07161706a45074b0783224e6c58383e116152c360ec92909613034c06f8e54950345c40c549e981ae03647a747df804a4a8c01290750e9619843a686910d3e2a043ef89e913b24e6c584819093d306340c78b0d13d12a06012874d0d3e1a443a5815b03522a02586c5591617039c22d4b0981ce2c1e2ac8284960b470c3a786a12265260e30c861b1545253e4a78982941704fc09c8e70933304fc0a28e888e97443c012c52b004a1d2c0ab810102464fac507498594162612003c999000e10423a5c52b004a283c58280770d92407439785f70e961a7c66a8814960b14ac3938a0e93373d247538f2113363a1a581d2471d0d06e60dc81e6948f291c7aa4a0b94163a041618e76929f036c4a74b01944214045154a818fbe13ba331cebd1d4e198c75c4a479e42163c7a647738cc63e0a004c7730011291617e82f71eb928d675a8ea105e63ab2012c52b0049281e21e8d9e804b00944b3d1d1141d1f0e1748122804b281c51a866112ce0094298852b06de0dcc0ab84ef218a1304522818724b21f0a522d22b0311281e2958a06948711e44ff4a07941e009451a8157140e290c0bf93eb27b1290e0128a3508f2283c39785f7245614c4330896702ae13bc8628a0709824fac8568123064a47f43e149759c3238bc3318e2a8823291474340258a5628d4330802506e6259c2608531141e1b24397863512ea27a47f1836f0dde062433887c2804b28d452186c9203a1cbc2fb8a470a560a1450384110d3e2a04012441194861b242084a47948e0f7440a874a950305741bf4a478a9a462a4b3c3e10a96259c2774a459d36198c74b4a438a56283a520c5f91bd6283a51fd35f1ea928e61f084608d831b047f64a378b9a021a51ac4e31467010c5074a2f9dd63b5a509cfed03aa0bb2363d21d02de1b1a507c34f17f62b22506c90b05d5282e4c282c9058a3bd24a9c04912a528260ae8324940f02148ca49ff86860b6c4f749fd94ae2b7c1a48a8493f72bec546834914bd274610481d48f8719844e189d10f8527e62fe90f484b717dc12d48918d6e221444849f38b6216b462449f18cc227c24e1c6611386271c21f8a9293e3489c4f843b987ae0ee24f7c157214927a60a884ef24621f7a4f3d2ad03210cd610f833493c3185c35a91f3167d277e366919c930b3bdc79c82c71d0511c6238898507350e3e01681ee84d30e3c01940b7816e09a41358f2e93b3054495649918d764f6a2d7c99113b1105e2d784171f1e0efc7c44953809a254a4e5c9cb0272051475186631d55001620180049323036c4c849d99322037c06b8e0493af084419245b387ae415a20bc3c1082d16be2d985b70b5e32da4e8c9d11eb23ac417b8f2e93a3274475482f31d3d274617a82fd1e4911ce17a8472906f1a6441b49cb82720514754491f811a247a4c2c56d1a4525d64d782bf09dd15e6911857905e117962f285dd04264e523b9c0db13091976869865d215900264c280df12e900160048005001f00f434d877308064a6c00790ba800b1dcc00249bf87fa31024d9c0530412021a0e5c969039617ca4d5d2b722aa37f24d3c1831d851eb63d684ba934717fc11682252221240e10289029007) (ReplayFast.packedGroup 6 0x2d5e23f8481231a12d45aac6cd0be52d4e3c08f4e84b3016c12c4b5180aa069c0d188e3126e0f543404b4f902a3d24790826d1ca92d368c687ac93ef13544fb47819e9a39547a587811d8527be22c86808a2b09ac28a48e78bfe3232369c6d311ce3a1a462c599198d128e25189ee8a2b231428a8b810a362e32132c6f704c92d2e105849296930c0c4d44b4585ea1bdc95e4b398dae2fe2582c2f3049d2aae3949300946f04ec13246aba26e08bc13e88bd03a90eb690d86c7067e0eb498544b98d221a5c25c4259844a28dc12c418b8092062a132c2f504c9000e02487a30f4e1e3c001869a8bc71aac2cc85e2946f446480c827c8b97172c9b044dd89be137404345cb8b9628da452d171114a4d72542c0e7031129fe105901a93fb1524276492787aa4bf22b3c567124d278663384ff186525f62ec897c92373cf477c82c71d09239e48d8f3e8af7185c2bd445d88ca11721dbc031076d22f632c8282914b0a8473e42478c3a0a2c10e82468bab14ac8fc45cd8b622782116c5b10ba9079611681e483c31bac2e681e12505225e0f185cd26c1200635986f8829f053c08545918c7216b42c988010b211eae32983610c5e0894a07911925521eac12c48918a5606a4012855690e70ac44484517917a21ca137cb050a6209bc582872714fd09be5558abb160a2a14137851715b2481c4ed8add15be1acc1cf86430dc6158c3918ac914de11941599291110a076442e88e71479145e30f8b0484df2aac55d8adb168a2b6444b839f00862b74a03886315922a64427851704dd225e5a28abb160a2ce456d8ad91556225c7f288a51479225e56f86190c7a2b7435994070b5a217481990870eb621f444b872d0cce4ccc9be48a5950a1b0c497910514de0c144fe88a490b7216c9b3438b8716028a298c53125452d168478b049067435448088329687216c3324b418d421c4a3b3c0d30ecd2cfe7b88eaf091e3dca59ec6bb268903d61cf80f49677481c50749a1818e268423848e7853240ac44a81d70b4e09fc47346958d3a1a524bec1ad12f9173e32982990b9d2ce6582802515b6481c53f4b05960a2ce49088a0e960b28cc56e8a0f15c22c141aa8b39946617f2582cfe116092cde504837a966b1cbc31a80b296671b9c1598b60965f194c1499358885b0d9c216888c965b1a8408549e793ce063a595c57d064927163008bc5086d25ae375801c817b406c05e48f180b641c2134c8f104d100260048f48871b449c4b5838c92ef07dc1008f208d570f6493389e28d2b1a5435586a912ed07262f981c912d1174e10881ce8b3f167c11289c48ba3174c2e880869653022c0468df4964f02346584b238ca24ad45e947098a863df2381c7090e061aba590c0fb25c64dfa58cc951241a4552583c2f511ad2c1655d8ad715b62a644ab8ac894ff2b7c8ad8ac886ef1ca414890a906ee09544fc825b0b3e06da517ca0122a917f62fe8adc912718ec449469f81420baa23ec69f08f928465478a61068e28aa4e1ca8b15ee0d2c513468993861a2231bc6371515280e50c8365142d27fe30c861d14551e2e57f878b145927ce52e8af706922a2a481c0ed22e10a060a4890282cb0a6c27e89eb02c907960f282808373082c0dc49eb8696105a3bac34b069a293227eca8f0eea2bea22ec63b08ba13f24bcc5db0e1d1d064bc8740939f089c01949cd840621b24e5cf7f0a8a3b724e3d4131dce150c7714741939a1d0477249798a6e14ec29c8ede923f033c48f49758a8a3b6a16acaf515160b5453a4955949e13fc52a4953954213fc568494596322b4241bc11b14d90bc617893e91fd91dd69258afe8d13271c54f45fd95c21276537811b1509121630085f912aa19e2238c65327a50fe632980bf22310b8e17185fd07f110b67dd88768193191c314821f23ae448c3fc868920a1029644d89ea800f001c05285690ad619841b78a1113e2326a052ca0f0d921c9405284a3201a27fc2388836814b283c05289450d92119c269872f0eea17dc2fe80c9094e10b2052ca0f0e4a029424e84a30d92290c24284718d92134c251872506b60d5480e8470814b25148ff80a4929f0bd47444945800e0f84330919292370b1c77e48c58a2a2dda40aca0304ce09ac72746d39e7e3a9c74386d31e910e8e1e083a28ee72adc5598a7f023629a23a4c385077e0e9233ed1411fe2064a318c88b0caa1e52310c7a30f4a1e3c4cb928d0251179609c81968b5f03f47fd45a5819e066215bd0f3056d161e2958b0485c719444a242df82061882127c1fd0c61062e09e8cc080830f84020411d8a5a169207ac6430b0d023e06a824e806b1adc047400f9c0208ec760400b9c5a08ec78c40098ee63df2003c00f000e0dc416f8479060602640c684a30315001e00783710cc2003c3a4800700124aa42088a2f0b5e25d4465941712361e940c281810cfa100458340098cc2039c51c4007801e0dc42f28009000e0b8c26a800f0cc21d2404a8a2f08220474a0b82c10f4a1e1496780f702e60d4c9fc8ff0800f1794004800f09a603d44bc800b032200d40f88219145e23e429d80068017057426980f511d2135433084a500161d268c080b7a03a283a005c009145e10444ba941911761e8c3d289f50f0a19f49678401001639a405b8ea48bcb19845078467203a1b243978457090a17dc2fe852d0be6)) (q (ReplayFast.packedGroup 6 0x4224429885d058640ba17fc1d90c8a1b94291859310ba21943f8875f0fca0bfa291d2071f96289a221c6e50ac6178439192070086087c22185d70c8a07641b185270c52148c3e6855b0bea0fac567455b8ebe1f943fc82fe8a470d8c10f8af50516148c41883451fc22b9a293c1d9153e2a842c987cf10fd110e372906308862a5c54a906308ca23bc2f08723240e010c54f8aa11532009426285ad1f4215b42ee88cd149d110e83185e1043e156c55c92070bc22b3c903872320ea418c2938ac90a12010c0128443103214c45598457098a3e5a293d0750a12418c903852715722b3c40c8aa88ab718a483a850920c6087c1598723240e010c27f87270c86156c23288ef1575190e3218639156243dc56d455b87d6158c3b5855b0fd61ad49f5901d14b11c9e57a8ac315ba20642938ab28bc31c9c544872714ca1c9c010912f1432481c5458043151a16b48e893eb203a0d145268a87060e17823e5c5610b6240fa3dcc30714f5175e51d87cb0bae28f20edc2f5027636ec13687e70f1e1ee40ed88d68d7b45ec4b14615902a3d22128c25115c117de313872c8b9b1b2439785f7210a1b2439786350c2a3f0480e920709c61344260873306b606a42e68afd15f228b45758a91045a298a2e6c35b0d4a1af416a892d0b9a146445288d512ae2a1a2e6ca1f14a6173455e492d9442295456585cd8382173246ac11b12ae29c235ec71f15ea2b0c5148aa115ce2b445468a5f0c76158423283eb043e0ac435e91e6914b453454d489b87da1172352c0bd158e1b6457e46938d261a9424046c58c76272226fc6d10dda0c74362871109be176a44bc22b139d18263048a108cab034c206865484eb04f407c82751115043e4398a49021e2a42439c69d14ca0d9c518455b8ac62e2a175d22b05d501ee9cc852b0ab623bc298807b13ce026c981895b03191de622687788d531aa453e46e38c3618a4513409b81364c0a07ac6e301e9216e8c38acc803f0d441be40018002007a335c0010cd519b6000866c907b00044af47d780021f5a309c0010c2520de0008aaa89470004251414f8002053a419c0012149206e00088328ffb0004521410b8002042a04fc001013d025e0008096868700041a147f580024fea3e4c001201d0a36000828c8eeb00049a3427b800209ea3a8c00126310b5e00082d6895f00042574719800244c2084c001021111d60008474820b0004082470380024032357c0010d5d13c630c84f086370c6418d89108db71a7453b43a5870a0e92312c6190c4a2a7a36bc83715a11aa6533811b15411a761b289c08d2b1b543708a768cf317fc30386788b7f0fb42df437786a60ddc836467f8732074233dc3511079188e3138625143518263ba8a19069228520b8d21d02e1180636b85ad10b64dda2fcc00102aa42fc38145e1855e20822caca8d06ca29da2b6c5630b5a21ca058c0b326c601f40584377a1fa0d4c45283768ad70fa421e80f4817b1b543fe40b1a55202c4059827d005202f22b4c63b0c8e2ac224ec6991681117628c845c890b2c8c34044838356188a0cfc139033d029604280a48123100404843f987c2120a1bbc35306ed020e14983f880db020c03644358daa1b6a0f2c65903c90a9632c88968157011c055412b819e206a06cc13d02550296037893a8123036446a4071877a0e4a036c0850f9101a6313859480bb07f44b24001800201a2006c49d15b90006000805d0c0217e4006855100da19e4596856c80db1a542b585690bba00042a883e50909000600080699732283a000c001086a00342a5809100ba01a42018ceb086a00040068695146a17e4300806d00aa1824027854b086e01c422d80a50cf5024630080550c12013c21b86a90d3a502434a8a3500a2348467d8dc7183e3782034c6950ad215ac4db89b10b5626b2000c0010c02003421a854b07c217e42f08455089a19ec04884d109ca0a944d986010d3a1d44034805d072215a42b58de511361c644ee8c968bc3152c30483e100ba13442b6840319d624b495489c48adb1a542f08c9a8003350c21a8695168e15ac2b485dd0bf20034a1a8d8f012236cca1082130c022eec34e854b0ea214d426888d1000201746e28d551b120efc3fa4435801a15ac2b6843509a2449a21ac67f00ba18042fc84351a7e34ec1fe86790bc31a542b585690bc2312c5028c52886b000433f805d165a14d430085f90cf201741c88db90d2a15a42b58de91baa178434a805d0ad215ac1fe8b631896314c4118a05101210d46e3467f8d2a003430085690bf215aca1a867e96c70ff4224456f85820a02052c0530ad215bc87180a496bb03cc1f089088cff19fc2ee4b2d87fa3752052c05d072215a42b58719014929060128a9e8d471494915469594821a8c2718694946b01c40378d5a8ce707b40f3802d062511c602d84708477389c787823b1e9119b6336867292ef28d417a8b5c8faf1b44596428f84020a3c3eb831091d723ac240482d92ee20b2309c6510c26107433f4b6181e23fe200fc029003e009c115828c948b3ccc5228eb48a873dc42a18f6e96bf020c04283248e131c247bf45978b2e1772363c07d0102399a249cb0f092505c6363817100652a069548a80966b1b2459a4b3983f210ca36dc6db16712d7617e8f2696b708bc8484b598b5e3b12241c46707aa0f6c25a86910905) (ReplayFast.packedGroup 6 0x27d42608d7b1aee4b5c046868b22aa3d3424b81670c96088420383d71e5a0ecc417882b05663d2c1c18871110a0ff41e38575072901ae76b81391e9e277c3d480dd0ab20124092804f01c2089c7a48b1f05fa3c8410588e5115228247aa837d00d60b7477e43439dae04e418f8f4f13be1e8c3cd85351d86177470c89512552395218fc54b024a063213ac4f301164fd211ac545014a3b0c0838f4d078612445564195814a3b0a089c1470a8a03540cc87a5014e3d2c3c287a30f1e4c5474386a31d4e03f4631926b09123d34083c41f1e59029e1e4929e814b3f5421580a50a763d4c0c181851d4e395406780a71ffa3a1c07c91e8814f02944bd853b1ea6061472a80cf04ea060c75385351faa05746be86d11e9202843818ca5063e1c1438683430d5e11d47aa8e87133611a47a583cb10524a3c0ff856d1df9029613a842b1faa10cc05281830a9606147538f4f1caa04e44ef87a5132e1e1497088891c323a1c3ef809905b2437c11a40a59faa02947438099032a0df2052c1951faa10ac13a84330ab23d4c05381131d4e041c49f818122ea3d248ff8a4b0c864fe453180a50d39044e21583df1111029e09f811304ea0f847ea842b0da2127c49f8ea7110e222424a87851e9a1e940538e550846252a24fc6d11afa122424f44339afa295c13786d1091210cc743849f910e3a9c24f84ab1e920284357443382ba35f4080887505b20c4c23b868d264a28fc56b427588563f540ca8f510a8a10cc75384a31ea6155c2478a5704ea3a1c04c86cb141d128e2198ea71ea215140a3842b1faa06540c28e55019e06643d2878511123a1c04c837c88673d442a2842b032a35f42518f49091210cc36880a1095e3d341e18f510a8a060472a80cf05a510ce2b88a5688573f540ca82c11ffa3a1c09f842b1ea215140cd87a50f4e1e14588917d1d4e128c244847f21d21b3426483c30be63d32215c433019e39540c0842a8867184c2448fd505823ff4743813f0072065c3d187a90f1e222c75384a91e9a135432181f1043210cc7aa464394123f52309cfd5127e10ae2158ea68bf303740678f4f002e3952215cfd502ba0b047fe8e871e9210ac92682fd1e4217e406580dd11d20f847a745f99d0e176e09f8425832e10943d245718306155a251c1830aae09ba215c88f1d0d10963c2917c84d3105c5164227879a0f041e38f511e9a3d2c21584a11e59085e06781c7830e39520e2c3872291070e6be80ed0fe9025604a8cc325d9047e10c88e2814f14ec2d2408f842e023c7a584030341023e10b80a7023e11dc0478f5083434aa470c408f8a8a085c10c8f3f028a084c77e803b041a3c8402581f12552386406a8dc9011e15c47a6411f842e086479f814504263bf41068f210362021474380a725de205c3c282370f4a450470c80d508023d3c08f81a0814f083410b8f210096086479f82131dfa07c4040807d00de1ecc3da8789014e17440e184771d0e0b1c93488891d86060475341c3842e086479f814504263bf401d820d1e42012c0f8807d032a3d44212893d1e9e0f3406e8764814f1ecc3c487b71076051401d85f31e9a4bbc7438477014e3d440328545099212442468ea7030e3d4a047c21704323cfc0a282131dfa083479081b1009607c4040807d038a071c11b82c1058e45047438e191ffe023c761411f8a6a14ec97c8f52814f11dc7a885451b9100060b0821704323cfc0a282131dfa00ec1068f21009607c403e8195016a033c2fc80010166029a000c21704323cfc0a282131dfa083479081b11afa020403e806f046e070c29a85450a76000449e8f511ea6047c2ed8479094626020e1c1f12206066470c87a50d8e1ebc16081c28003085c6be807d00de14d42a2853b279a24f47a88f530c5e000423b8613083e089c13445f99caa3b0c0468e870dfe0b1c27f8b20814f38642018f4b08ee3d442a281d31b921e8c7a689f5070e17cc4d5840722dd023e06a81f1014e00dc23b8f510a8a37247a685f91e2e0f34200808e8bf3108c65f85c9125117a631f85ad16864f1a2f0c8b1115e2154426866526421be226cc6770ab9115626c86ed0bd225cc34b8cb50e2e1784340845308aa1cea2f0c4d90bd21c5c10a86ed12e61a5c65a8323122217822f4c9330dda008c8bb85f90be617a22fcc4670d861bb426c85f91219185e53c8aff158a2ad446e8af08beb138c2ae45e1934a1c5a2eec40102d915b67f681b320364e2a2b5c32b122d02ae07e82fd024d011e044804701aa00dc05591f68ab709ac095452f89ca138447b4527883e4bc222dc2090d7910962ae855707c6109422d452380a2317a28bc52f04dd110e012910486bf1bb44c542ff8dda1b0c23386ae8573423c9cc82b905fe14c455742ff80860ae45778abf0db2481c57685e10e462b34232901d15c61ad430b856105fe41d453985d70566145a17fc2b9240e2bb40218aef157e0bfc2958ad885ff0d7c80e8ae28573481c17f8a7527320bfc15c853114d10ae6221861d0c720ae42f0821f05fe158c3918a6b280e21747d683ed14d90ae617f82b888870bfc7e58a1685ff481c02186e508860bfc2eb8fe320ea418c3488509225e289c5148a1f0b5a286c291856b1439148e87b8a2309fe288217fc4430bc20acc903804306c60bfc57a8a2906ba44bc8788fe10d62297c4f88ae71832))) (q (q (ReplayFast.packedGroup 6 0x70e00983050385077623b8e86838701441bf41b1a77a004a0a3c0051e9d04660b0819280c33b0c04582168097147c00ecf4d0936102c0bf8f5280273cfc0308ed7002604647a780dd043200741088efd007601f4042808111d23c8402581f1003225ec8fb8147027e3d44743847708f23d2c51f8589137d046600980850032267479f80130156018476b807d010a006423084070422086451f8f4b003a3bf401d807d010a02044748f2100963d540f880190cc219445d48ff1061a45047618e5522aa1df440288110d3649d42de8139028e3d3437a8ea710a23d42055c0190932279432881c2803b3d5400c83cf07960f147a78f4b1e9a12644f283870909004e79f80611dae386406a82111dfa00ec03e8085010223a479081b1009608647aa81f11e92007472a80ab1d4e061c0c08f531d86022c0ee8f510592094c09f8e8708ee3d2c08c876f0f36004c10b42c9879e0f2c1e28f4f1e963d34211838709524aca129c0d51e42012c83b41dd828e0f4429f91f6815707c403e8085010223a410c82111dfa3c840d8803b00c23b5c70c8f49003a395406a8f5502720bf40ee8f5124ca1e5409680ab091e3b0c0c28f5283bb04e47a48e1901aa08647aa807d010a02044748f21042207c40ee84251d0d077677e803b009611dc7a583cb10da1d8c3ca87af01564c6c7618099075d046670c808b01aa4a6a00ec0d51e42012c7aa808904da49fc3be87bd2352077417e858d148e3a9c00e8f51028e2cc2030c0511d4e084477e807d010a02044748f2106e23fbc18c8f4505fa292c1648e871ffa3b0c5898118800b07c40288305000a386403092ed06f2094c1a987df0da5018618280051c3201840288ea71d8603f409d81f105ba049c3cb87ed06220b0436342dd860a014458f406180a23a9c7438b1f248d0016002803700a23a9c09d81f1010202140788049003201847aa821313c63bf479081b105ee0b7476180fd0116049c3cb87910fda1e743aa824f07063a1c2bf847b0e5e0d3e1a7816885bb0c140288ea702ee39547a486d303b60b046874061806e0c140288ea700c23b0c0bb8e55163e033458180511d4e012423b8d0f0ade3d42030c0511d4e01847a4406b89e62c82030c0fd168a2c1c7a8879108ee1e148be8e86800b3d2c0308f55079607c40288ea702760c1400280cd1caa05fc0bb8f53163e3b0c2798a6c80c3020404280f113c63c840288ea700c203f407c8ec31d0e05dc6878e551e920b040ed406180a23a9c040808501e2278c79082f704263bf40d88037027607c402481270f2e1e443e087ed10ce093c18882611d0e0b0468781231d86009c0458f490eaa09b41c28e5500ea3d32028c14d00d601447a780f102ea05f40bd8e551ea63a1c76180fb028602347a482170f3e1e843c3877f022e01840a0927f05ba3cfa0a1ce87077a0f841ed83d51ea23d2c7a68143070a104c24683a1101e1e1408b425b84263d5210bcec31ea6071e279816880a301ac74381c706e23cfc0a08f4902ea3b0c01c814d00a2069c0be817b1ea6016472a8b09081e45543be87e90fa63d5410b820d04263c845828efc842f021c7e688e307ca1e047a6848d1ea1071e0358e8702ea3b0c7a280fb1e920cac0bd817d1caa2c247a9808d081e251c8aa416b84aa096c4fc859e80d73d240ba8ec3060605f42be8f5309e648ac9cc89ba803301ac00c8f51028e06a476b406b89a200640d48ed700d63a9c09f8e8701fe04d409940a5814a3b5a00cc3df1dae06541ef8ed7042e3d4429a81c70a963d4c2798395086639547a48019018e11240cc87a30f36211c0b588430a41006629a83df1dae085c7a883950866006472a44499dae068606a81a08867033c51785a4872b101c10b8f51072a0066268806b1d4e085c7a883df038e152c7a984f300323d2407383e102a201440998027260623bc305837f0e3623a4523932f17d62e5463a4395880e085c7a881c70a963d4c0358ea71caa104c6418f4c838f0f7c76b82171ea201ac75385351e9e156406e89df094a1e8c3d287a913ea201c41281c7080e061c7a48e55093649549598f2d04c209b401883831e963c841fe848b078e0e5446284490b6a3d520e3c3df1dae3d3c4ef87a313ea03742ac806b1d4e45540e343df842e3d4426882171ea215347a985511e9e01ac75381751d8613cc1ef8e8701f605ec72a8b09011a103c215ccbb01710f7e035922b1d4d0d0e89b85d6842f06a40358ea70982155c10b86a31d0d0c7e1f189e2842f13040358ea70a6a0c7c76b8557042e497407d89a6863f0d0c7a9806b1d4e05d4761931501f613cc3c1879b02f60c7a1a1c06b02fa3a9a053c401014d0c7e4838e54861b03540678e192282395211ac5b9061a47ba035c1a900d504962039154822744e497040a7a5963862035ced7024a01ac2a580a71ea23d2c292823480d701ac2ae40a7807a049476b8139009214d42a58f510792044c72a80cf2562066416991f71d0e1e943d3849103e2029c5888f4d1c32316c02a83d501da02948058ec31e7e0c249314113824a152c7a88ed7030a3b0c08981a085bb23a479041259dae155c2ac80a5063d023e0478f5480d73b5c0ca8ed702723d3c2ac850901ba14d40b085dd24c60d0c70c84f709ea04940358e54824b037463192630dce122407e813913be1e9440387a30f36) (ReplayFast.packedGroup 6 0x5e476180fd02fe3954024800100a6005401f8031035e07940d982871dfa0eec01d8f4d09223d4400e8936807f014c0008937002a098400880511d4e000c7a981791d8605fc72a804900020ef401f8f5109223d341ea83d907a63d3c7aa8f4b161200f492a877d26264c7479f81ff14fe3bf44d18282807f000c7a9817f000205e47618e5507c20f741eb8f4f1e963d341c292d10745007604683e107ba3d3c7a592d7070a428200ac0151ea2056c02980031ea605fc72a81791d8600040f6858d034e24dc48a83e107ba3d347a78f4b070a0e8a00ac0031ea605e4761817f1caa02340288ea701fa3d2400a87950f422c1c79f83710ad63d1200ac0110912014475384911e9a004c7aa80031ea605fc000801d07aa3d3c5848014803b014c49b401387b223142cc83b68023000c7a981791d8605fc72a808d00a23a9c07e8f4900223d4402287950efe004c7a78b0925ae49fc92a80b91e9a3c841308407076a000c7a981791d86014475380fd00223d4402287950efe05fc72a80131e9e2c247a4808d24fe3c8492a82611eaa0056932917b1df9004e0288ea700063d4c0bc8ec301fa00447a880450f2a204c0bf8e55011a01240008013077a0f8c1ed83d51e963d3401e8385074a00542c68a47035e07aa009c0031ea603c47a4817f1caa00040d18937133e3c8413e826d118100460288ea700063d4c0bc8f4902fe3954000815b008e004c07880108027000c7a9817902fe011c000801300aa24da009c0031ea605fc7a78b0900a23a9c0bc8e551e9a2d4c00e83c10c620772001c0511d4e00040018f5102b6004c761803f1caa013c0718017122a021c7a78f4d07ba12547a592a7100a2124025404787c20f741eb8b52807f004c0288509016a064a009c0031ea2056c000801902ee39540098f4f081e00fc7438477014e14e47a5826f078e1224269809124de38647a6805524e100fe0bb8e5500263d3c58480031ea2014475380010b163d3402a83d7126d004e7a481771caa000c7a8815b00a23a9c00080f107c200464cf80871e4209f41368920800700640288ea700063b0c0028f4f01e2142424781a301fa01143cc883b027a00040094005891e14f4276400380a23a9c0bb8e550006018c033800502a605647438f3f105a170410283f31e9a3d540d99156800b001468780111e7e0fcc1728378802300146878177098214240288001003235f443a82d91dfa07fc0f98f551e42014c2d48f4f0a7a09bc25b89a925b219cc23885e280070144753848f00063cfc0d38159000a343c160887501323d240bb8e5500a23a9c247813d0092000401f8129025a004417e8f2111d20ef4023849325d9011e77e803b1c320ebc0668c60807f0144753848f027a142400080190f3220ec009c537098209bc2648523077a021a002cf4902ee39540288ea7091e130428480011d0e03e401f8f4f01e2050c043899f0a463c8413e826d1255000e7a480511d4e04f417a812d0f2e1fb418882c11a1e2c0a000c1f100260c140018ec300023d440a480051e9206c402881791d4e3d4c24786d304ca096a002c013060a0dfc00980011ea205240018ec3060a07c402881791a1e3a9c58f8f530582123c13183108003000c761800100260c1400c8d7d036205e41bc8f53008e3a1c3fe8005094e3d3c29c826e808f020400c81b100a23a9c00981f1010a03e402386f51175011e753813b060a3d2458f92bb160d000e000801300fa021400c80611caa013476b814500061164203841f1ea614ec21940039dae033c0a281f100fa02147a7806f008e000c203915513ea1e8c4ef40479dae011c70c40039e9e3b5c0a2808d015e00ac1d9848900063a9c25884a91ea63d443a09281164a1322001c0cf028a000c8ee404d80c2395402c8001002607c4040807d010a00646be80511d4e04ec07e804d1c324514057802b011e3d3c584806f016e0ecc24481290f2a4b6c8c18f4b1dfa084c0e440b79e9e2c2400980511d4e04ec72a8305080e2c7c8c8408f93aa267421087f4809b004c0a380cd006e004c0288ea7027600040f8806f0eae1e3c026406f80320f1c7a580b70be501860b08013255238640378ed700a205fc7538f4901fa2c1c3c8879d00c101be00080190fee3d3c9548e19002607c4040807d00de03642a08f53030e023a06cd2a9028a00643fb8e1913d200dc7a7816d0332237c1ff87a723ee1f4c7a584411eaa17cc2e88ada811f3a9c11392988003004c03e8085003235f47a681c31d86000476b80511d4e03f404787950efe036470c811902fe395496b8f4f13aa267432887f48233070c76180011dae014406c8e192552046206cc0131e9a000476b81c31d860144753813b01b23d4c0458d3c81b300dc0098f4d00023b5c0e18ec300a23a9c07e808f0f2a1dfc18281f102fe395458f80cd22aa4b5c06c84071e9e454c7a8408f80a23a9c026cb071e91000610b8e1901aa00dc0e18013028a3b0c7a681f100fa021400c804d1caa094c7a78459080e45ac8aa877d230a00047aa404d842e386406a81c31d86004c0268ea708e63d22026c2171c32035401b81c3002605147618f4d009a07c40c38f530a7641dc0b683c5011d094e4ef8a0125ad085e03e8b350032283a0e1cf4d00260c140e18ea70276029475392cb02ee05e470c8e55163e3d4c20984951285)) (q (ReplayFast.packedGroup 6 0x2a1a064c1a9019228b4531822d15d503261f4863d0c361b54064821f144a1ad42d885e1239a2882064c11b0e4618f43e58a70818b2a345148a5f15ce1c8c10f82b122c203143ee828923da0fea006c00d06b60d741aa82b9068a0b9458d825109fe25545108a8313760322172cd9f156a0b9437a82fd0ee6367c3998ab485fb367c15c8ab485bf281c21e8ab505be0b960218ab285bf10f455a82df0e721bd4399877285bf10f415c8ab685bb003456f42c98a022b420e6c1cd158a0b741648aba85bb0b7456082df211a2b1a16ec2dd15760b7c4488ac685bb073416e42df85be2b1454a85031571070635b85b1038215ea15dcab91576140456241cd85720aea0b1c16f02e1012e36781cd02c60e648e2860f00950b7e0218ac30e6633ca16ecac50593140455c42bb958e33cc0218ac2853b0a3457f4293954a0a362818ad484cb119c00c830316ad08961498225275d098e0218a5e84b733b4019407b835201ea127c651202d08ae47381c32839089e55182b91549005e1d88016809b0acc198404b809a012a10bc04d0a5d0816026846e83e7013426f41dd809a0c6a0b8c04d02e107260268b5c838701342d441b1809a23aa0d6c04d0b9506ae02684dc8343013449b419f809a25f20cbc04d103506560268978831f01344c74181809a1b720a3c04d0905050e02681aa825b01340d64129809a236208ec04d0f8d010602680408233013438d4105809a1a3a07fc04d0519039e026891081c3013448440d9809a49c2060c04d120902de0268900815f013447f40ab809a11b2053c04d05390296026886a8133013447d408f809a2202043c04d11ed0206026900a80e30134043406f809a1cea031c80b10f901864c38edc80ab18ec58b40539f3e500c7c940519e560bdc7ab404f887e3e72026c04d11ea013c15c8043118d013e026873311e9013646d850311a500ce31e84fa802f013c89583e520a608343798657270e119c3858151010e0304233870b02a244ac26a86f30cae4e1c1f29053041a021c2288017225246b430686cd07de0fc43578109009a00cc15d811c809f44ac1f29053041a1bcc32b938709b6112c489404d8da2242c357404b8da208ac44b81051419011e2c8903310fa031c023936704364b22023c5630c7216b42c8885d20663eb443e83e7204500fe536850314cd006625b84b908ce502c861400d80860ae4570800d0d9244bc511835524223f845378adb15ae00649438a568033010c99f8adc802b1a4423e401193ca19444ce400585c2488a001d08f077100060018ed7032a004472a80051e9e000c76b80151c3203540008f51007e3a9c09c801901fa1fdc7a6838124d5001600a804b132e00047a8803f1d4e004472a80031dae011c76187bb13fa001424484911ea6496c7a6404780023d441e680031dae152400a8e1901aa00fc75380111caa06147a9848f05a500560008f5100063b5c0238f4f0a920052023c0111caa011c0008f51007e3a9c2488f4d00321fda00ac019002a011e0268799107600047a880031dae00fc7538139008e3b0c4fe8f4f01563d2c1e48545099101360088e5501c200fc7538003009e3b5a025c03f1d4e004472a80031dae1e4402580e1009a013e2d791711d85013601f8ea70f4a00047a880031dae04e40088e55003212447a687f71e9e03742a4819880971e940018ed71c3203540018ed7007e179475340018096000c76b897b00063b5c01f8ea700223954000801702ae05747438f3f01f23d2458f801b0f2e1e443c787ed0f0a1e8c127924f28323bf47a28b8f1c31012e01f8ea700223954000804b1e9e005c0ab815d1d0e3cfc026801b1e91013601f8ea71d0e03e479f80111caa039c0018ed70f221e149278f45009a018c06a8e19009e20e4761404f807e3fd4369404d807e3a9c07c80031dae067c7a4404b807e3a9c0258e8701f2000c76b80dd24b9012e0018ed701ba00fc75380111caa00640258f53030a3b0c00a8c628097000c76b819502ae000c76b803f1d4e04e40258e1902da0ffc23b8f4a809700fc75380111caa000c76b800101c2262448a83dd1e9a3d2c24a92a7124a16ba01fc0111caa000c76b8001030e3d4c0258e87029600fc2fc80171e9e150402680e1131224541de83dd1e9a3d2c205838507fa1114411880900e101360088e55030e3d4c0c08ec30006012c743803f1dae052c00080171e9e150470c840108c6265c18b403f9ea2013c7a783cd009a004472a81871ea6000c76b853f003200fa027c04d002239540c38f5300063b5c29f804b1d0e052c027800101ce021c1de83d51e9a1234169404d8022395400184488097004472a80031dae06840258003282e3b5a025c7a5002239540c08ec300063b5c3c28838808f000c052403f802a0b4a008c0031dae00440ca4015891209ba008c015002209840b080b5000600046be8f49031209b4790803f01fe0b7c9e781ed25b20bfc8cd403f80060dfa00ac0031dae033c7438015003b1e143d29416802b3a1c00188391dad00460018ed710c227d43d180111d4e04e48d340118022000c76b886113ea1e8c0b080cf016a063c00a8f3f028a065a00ac0ff00063b5c9e784a503a63d42008c0031dae21844fa87a3019e505c743400380063d4c0bf8e551e920044790827d04da175a008c0110912014475380031ea6) (q (ReplayFast.packedGroup 6 0x1d47b780db1db600bc06780411d5e04e40448f7109423db42a383fd070a03da03ac0db09123b6c01780cf00ea01047578139009203b40408f6b007a02240758f7102ae134c03881f10eae1e3c4818b588103036c03a8081005e0426296849881d70f241df8f7109423db206dc075005e3b6c0758f7102ae11dc7b580db0a8e3dbc076810907960efc7ba87d91ed904260758f7102ae01d476d80db0a8e3dbc07683e100e207c423b8f6b007a033c0208eaf0272012434d877d01d63dc476d80db0a8e3dbc1f080cf00ea02049548903133a397c0928ec481d73b6c2a280db810209ba044c4c11db6033c03a80411d5e0e441e480891e8a03ac08480db1eae055409f811f02323db47d28491155a45c4762413f9eea07fc0fc8f091e560b842bc40db80ea07f4784824d26c5022676d80db021208040448f5682133b6c2a280411d5e3b6c09c804924ae1ea40cc4089840607ec0fa8f091e560b8408490aa80eb3b6c040807523a2020401784771ed63b6c710840300823abc0448ec501fa022c231876f0f360d3a044cedb01aa01047578139030a397c3b892de810300bc0208eaf1db604e429a80cf0102388404484770a963dac7b783c7253e4aaa044cedb019e14d428480411d5e04e47b8855d087202240c28ec518c605b4244849108063db4054c1071ed502260208eaf1db604e46d08d9d1cbe22cc04481990f461e944fa899701724b7c05483e90c96101410e876d109e10541e1849105a502060408f6f0aba11dc7b583fd09a2138476d80cf0a6a00bc0208eaf027203dc1c183851eda14a41d940f7878e0e4c40392aa81033b6c067853500823abc0408c6301ed0206017854b1ee203b40208eaf091212447b6810707aa3dac01e83c9010203de4818ec481033b6c067853500823abc09c804903a647dc93187a703e22c4404084cf06123d5a03acf710a8a0702017cedb1ee614ec0e080f709a23b6c07b80411d5e04e42ac813f00ea00bc080825f25663b1472f8407086501d607b813f0ab211dc7b581570082048c03a825f2566397c203844f15024c1c71040758ab201047578edb1ee604e401581451c42233c20187a502da265c76292df02e6397c9a88074828b00ac8a78558827f03dc2ac84771ed63b6c0678f7300823abc7b6849518c63b1448180411d5e3b6c09c8e21119e100c31040f78aae0702020c14d0256010407b8edb2456276409f8e8c8083051407b804109a2155a0a6c0f7028a01042ab41458256070209fcec5088e033e06a80cf04ce3882095c0f71db6010429d8f7281ef05d476280411ee613cc07b8f710a6e04ac0d48be91ed247fc64a836506d230548368b8082771b44861412b82ea3b1407b8f7100823dcc0bd8e5f011a48ac7628e8d01f64c5427992e281ef06a409583e1121e03c40ba8ec501ee12ac254814d00823dcc279820d1ed23db47ab8379023a26cc2d18f751e560bcc2c78bea825705d476280f709523db424480411ee63dbc1e0840b02f6397c32a884b0a3d03de0a6813302ea3b140958e21011603dc0208f7302f605bc72f80cd03820734288850b085504ae01381751d8a01047b9817b02de3da427992c514da2a0c12483630bad01060be8edb04ba01042a28f708083061c0c18ec51db6397c04680411eda0514746813f02563da42ad8f450392094c7b7412b80823db40c18ec51cbe05440958f688083097429a82dd1b462144361826d1eae04ec7a2896b0d86054412e8edb0082151c7b7426d8e0a053a12ec1831d8a051474680fb1db60b5c92e414585ba48aa095c08d1db63d5c0a2891f0256156c206826d1e8a3dbc12e8f2a85bf1e1498a42dd9db60b5c24484a51ee212c47b683c30a8a0b4a16bc0cf030e397a09dce5f1db605140c18ec5011a156c7b44135826a04ec0388f57041b08441064267a552397a106c20b1e560214047800100fa01bc7b482670bae09fc13e85ed02ee05fc8a0906d20ea0ebc13441b387860f247b683871ed504267ba8939036616041068da301ee042475782d708d61abc0ea917322ae16347b882651ed90b5e6d1893908d60b5a14ec4ab0e310a36018867e802303b41ed801113ca1a4c3fa4265a4d6249424887488133082404c425d841204a2128c6a105b620ca0e0cac922b60b720b5c5c504b9032616f82e5001a03240e082510c360a342818ad114da046c541872904ca28841a9829d21fa0ddc148906d259605aa14eca6d02362a0c11483530bae1a7482d85e9236222c45668acb02de2154319833b02e213c42d3921e84cb0b9416f800d01920704128828d0a062b44536811b15061414564863d0c36099487e85d720b641043ac426594aa0d34975850911a21344132428d85be0b9400680c903820a34128caff15a6186c31e8afb0daa146c8e688b110aa0fa440e8415073a230c57486650b5a2bc436685a70682432435086f3158a117488e8161145644dc3ac85d683830034064829d0382094429282510382138c889826484a3070427186c3001a0b9416f861b04a22b14822918711622bc442a86eb13a50946172850303820b7c12886eb10b62ae2128c5031572138c36190451162215486684f0845b14ac13741c1801a283a064c00d141e01ee3309399004a01ea006d1d1068a010c17283e90c7a0b7c15c835506ba0d6c006901d018a032450c8a4d0382) (ReplayFast.packedGroup 6 0x101c72f80031d1a00bc3184037802600647b8841f01b500be00980191ee2000c7468041005e3aba00dc0191ee2004c00d80da805f130c44c401b802600647b8817f12e9004e01580191ee2010475780031d1a03e409b804909122cfc2488f6d022e1e24009927924ae02a47b7401380823abc0018e8d01f204dc08b878d107600647b884911eda2cfc2448da300ce133c37a802f1db6006c7ab93a7040207dc1ec8f451e56109c00985e304e619b200dc1f100363dd410183751e89006e0ac80411d5e000c74680f9026e070c1ec8f6f02fe036401c40198032006c76d80cf0a6a00be0208eaf00064ac4746401b835200660208eaf00363dcc00c8f6f00063a3407c8137006e3b6c0ad811711321e0c3c48489092a1e3c7b683d709de00bc7ab8b071ed100de07c80dd0a82497200dc01b006d00e672f81131c4100de00c8f6f00063a3476280371db60374465403780323dbc76280411d5e000c74680f9026e045c923878313ea1e6c0bf8e5f1ed2023401b8363122d00de0699254803705e400d402f80823abc0018e8d026e00e4024808f0e1a00047ba80df079e273200dc0191ede3b6c2a381c08033006c76d80190006033c76288cb1d19006e0ad83e100823abc0018e8d11763da437a83e101e2056c038806f03e2010475780031d1a04dc7ab801b05ea4aea00cc019091200ae0018e8d008222647574019803200ac142920b147100ae7e18019803205e476d80cf00823abc00185db1d19007600e811680333dcc0208eaf00323db424a82ba8033000c00c8edb0a7609ba00cc3e102b6462c07880710d86179c4a5838d084207840d682a512e1000e0018f6f00563b1400c83e10101006600c8037005e00ac762826f02f23dcc29b8f70806f06a4017402b80823abc07e802f00063dbc0788019005600f48bc83e1026a01bc093803706f100f601780031ede03c40208eaf1ee201149358b3f1eda153c1ea841f08b100de0018f6f005e010475783e103920264028402b8f2e1fb40158f71005e000c7b780f102a60f8403881f100823abc09a801922f21bd40378f57062a0bd47b4402b8f221e740158e5f00823abc07e802f25523884045816909e605fc7b9402b80823abc07e802f00063dbc0788153011a00dc02f80cd01a238847a280c1007a3dac1ed914f00e24514363802b0b760e6a01ec0031ede00bc0a980c11eea1e5c3f6879100823abc01e8f2b00e63db41ea808f1eae0bdc64540738b1e099201ec02f00063dbc078815300823abc0248da3136608241ea8f6d070a09943aa858d035e07a413c8096806f02340208eaf027a1e543bf879101fa00bc0018f6f01e2054c024925504c200dc7a280c11eea4994784820f00e20f6c1ea8f6b1eda00f41c2826516721d542c68f2b035e07a201bc0411d5e04f43bf802f00063dbc07881530092166c795831f1eea0f44101926524ae15dc7848f6b095a3882001c01900ea3b1400180cb005e03bc00080e31cbe03a4710803701123dc41e68091080e01fc2068f6d076600c403e807324aa166c13081e71e5501ce017800301d2388400c80751d8a032c077800101c6397c01b80891ee20f340488407081a3db47968f6b07fe01fc1d983830efa2024039409180823abc07e91550efa1e4c98e926b040607d47b68f7520123caa044c0751d8a00bc00180e301d22ca47108e5f0872006423b8f6b0aaa45ac203840d10063db41c192b28007024472f80d300ea3b140208eaf00063dcc279840f1631000e044802f0a9a11dc7b583c70122397c06980751d8a010475780fd02a6000c8aa877d0f2620242668f691eda2c1c2d983d700de3d5a001c02f011215340488e5f0032101c206853300063db2048c089005e05fc7b9853900ea3b1427980411d5e03f423b8f6b078e0ff428340898872150c00c802f035209ba03ac02f02f23dcc29c8101005e343c21c801904de05dc42b8e5f08ee3dac1e38091012a388200cc02f003201d4044813b1a1d022600c8f6b00ea3dc41e480411d5e3b140448f7312c201d47b8808901b714dc7b9408980323dac03a8f710792022429a80da81133b140448f6d00823abc07e80191ed601d47b883c9091200bc0a982230a8603c41ea8b6100e205fc33082a703e2397c7b48b270001022676280191ed60e140208eaf01fa01d47b883c9027a12240178045044609943c887950f32201c409883b00e60e5c41384cb0b56101c21d8f751ede03c49e64081805e343c160815300823abc0788071063205dc7ab8f6906f2397c0ed80991e5501d623c8fc109a2283a00cc4770032010403a84b91f82283a00cc04100ea12dc1e98387005e368c0408e2101d2154c8a7914522be0e6c00c8029004e18cc07f87c88103010403a8f731ee21224757808104ea3b12040c02f02a6010403a84b70aa603c44b481f10a6a3dc42448eaf1a1e05dc8348e5f019a062c0e583d1238a070c7ba407580ea38847b88489005e02240208eaf01fa022c02287950efe00bc0a9817f1cbe3da4066884124fe09ac7958f4501de08244cf896907b63db493e8f6e80eb3dc403a808101b7122401780411d5e2ab4044c1791d89020629a81090a8501d601780e902a60ef41e683d1078606cc0388f6f1eea3db4293854f0b922792017cedb019e036c24480751ede00bc7b584771ee23e941e682d2805f))))) (q (q (q (ReplayFast.packedGroup 6 0x2d3c2eb40e99bf20b1c70640e3840228da04fc231013e09ec14140df96da23e457a40d781ae4b2c7e740dd952e2a94549889b153d036e493843708ad035e06b806281b327c47248af481af08a48e58255036e0cea069cffd2156040c19e40cf842e2cea066c4d709a6021a065c6a9154903060a381430be902ee06f80d71c5502a6546834b15f5029652780a9014a2982054c263004b026401240178762005c98b409981321ccc53040a58a06295204cca550a06293a012c02511da298a04bd18d090211fc5aa859c804b00942988a50804b025c04c8a5d004a02940e0822d23f1029652580a50bae025c52985110132297421f863d211e296c05483ed14a902a61cf858305f5029604b8a530a22026452e843f1fc61ba43778a5f14b616fc52a4099813202942eb8fe30d222954280885914c1029604c809714a614c45288a4b0c3e296c17d8863109e177c52740998c9e42140e0409790be070415c82cf14c1025655180c915ed02465338a1b154a4ff453e401b86c2006a045c31d01164264519408f91fa2bfa045c31d005e04b41bf40898e462cca040c00316a101fe34c825080eb1adc40f40738a56145a036c6a70fad01ae03f806c80cf005c8fd406386f2000c1bd40498a5a0eb2017c2a9054e00bc01ec4e709d201c2017c003005e1c5c33b89c705520a9c024803d04dd012605284d90e2d00be154806f0bb2012433c836f005e0cec35087ee805f0c741b782a3005d0126191836f054e039c4b3403d854e0a8c154804303e61bb40d5899506de01bc19185d9032a4b9434c803d07aa004430487ad067900f637682a9054e06ac4ca8323032a1a6403785d906de0a8c0f984550086000c33c833b0c123e940e0402f8086006a001c37300c60124001802f057201941b9806300924e640e6908f005e0dd40338a730a6229a41cf86d1007a29dc15c8a7905120a4415185d714ea1864300406780c60ae41b98049000600bc02f406380c600bc0d4874680c71ccc0178a7b00ce2994031887280cf00bc0218a7706e63f8453882892372482c53a4063805e29ec021869514ee0dcc7f08a7100060a2414c829114ea285c58a863b237216c44da86670142018a032ca6514f20d2c50b405f94ca292c1a48a7880af22e457e40518d82401a022c46709a60eac35f4041821a3e02017c02f02a606a41b980ef06ea01140e0800300ae01440ba8d0f006e396c4d9845b21aa0a4402082e91fda256400c405180ae0dcc00181a9008a0704017815306ea2c4c02f8065053601043a281a10032014408a836509ce1c2200cc4fd00320442020c04102c90196022802f02a606a41b98b1300be07041ba8291014e00e422d8037245605f42698f810a6e3dfa02fc05706e6000c017815306ea0c0c0918609006e00b4148876880af0dcc8e84053856a3e02028c0c102521c5a022d08f005e054c1b98375273248ac01b820903d627447f6802d0f8500de4bb8a44805f0dd401b804512ee05d41b980030d3e00bc024906d1f9e1a74399878a809343bc0bc913a805f0dd41b980370d3e0114001802f0092423c15c860905220a8c2eb89f306c600845268a89007a0b2c16281d9209e27ea024c37300720a6414886370c121b2439b85ff033a4cd40064045806e0dcc0018e5b008a0cec03280490073175c34e803880930dcc0018e5b008a0cec1ba80370d3e0a448e88608808b0dd41b98037005e1a7c07781a313660ef472d8209000606a435086ad037607543b4858d211e0a44036804502de05c419f8383074e05d40bc87ad056a3e4c02980571d75011634c8fc10c1100de1b98003034600bc07783751eba0b140228209006e05d40bc8eb51f02221c24784951efe24547bc4037808a00dc017837300060dd47ae82c503523b2c0e080fb11061e0c4fa879b00a23ad417c88870912019402f81931f0209dc289804880bf000c0bf8e63011a059c196805e80cb08241ba908f05723f9c50982910c11017e28481d7051214cc20380bb04c22284024405186ea3d741b9800311061e0c4fa81a903820b140a0817d02f63e04731808d1642142c286850f039a02ec9cc82610093116c5314045805e0dcc00183751eba0b140a08a4502ea05f40bd8ecb1f02398c046806a806f00bc1b9800306ea3d7416280ef0cf6487401b8a4502ea3f3c3a5932d26aa285201bc3750cf60dcc0b78171243a068c0d480ef0412396c3b48277006e07ac4d9833f06760a4487683a702ea05e435086ad14aa4bb40c78241097e2fc201ec6e9007a24ba020c49d0d321a8401ec11d0e2100be0178e9306ea0bcc744402f9cfe3a4c1b983750d3e00dc017403986c62a42017c373000600bc0ba8e7306560dd47448e5b067e0b9c73d82c3149900de8bd8291244500be7498e7106ea253a015cf5d1efe1bdc7c1401da5da1d2a00dc6090021006627e89eb0535004e06486a88023004c00180cf1db5000e00980190006006c72f80d3019a3dbc710801d0a9e004423f401d8026019400c8f7100823abc0018e8d01f204dc7b98b3f008a1e6441d85370991006e00c8f7100823abc0018e8d01f205dc762817f167e011416f879080270064009854300823abc0018e8d01f204dc00d801d1db5006e0098535003600ac7b683d5252900ae00c8f7100823abc248802a8037006c02080191ee23abc01b8f6d0922) (ReplayFast.packedGroup 6 0x3ac5a5917b161e0952002c0170012001c008800300024e64244802901d6002c8a2823d204e37ec91180050582221c6fc4017800e4e640048017010a068c00189b9165606a40e080191f9613f4164801d11f900660d480070012000c4dc81a32732005c0428b2b00220704042832527d6006200bc17f0006068c0d3807104221efc0d381a300e2084401480030cfa0ebc005ca2d003a28a2004c0431615001e1b889950352283c00481a1000e05fc2968509273200a400181a3034e0d741aa80eb001601140f6400b800203ac00581d7005a0b5400b803181922a8200bc0c9278a22c48438593008a2a72005c72b145a002c0168af90192089a005c5d705162be42e381ec8013001c0bf852d0012069c0d18003010a06a407589e313dd0026042800702fe05e429681a9038200a400181a3034e0d5c00580eb13c60024567850115ed0026075820700024e6424480090cc6226420880170172016c0f1807f20ca036489b8f9d087e1dca00bc5d7021e0a2c1a98b008017001c296834506ba0d549cc82d501920242003c1a900520dc44fb803b06aa07049cc8007096e002c04283a907560f641ea83d301021dcc84d82d501b2013a005c1a70346000c0d4802906e227dc01d835d000e4e641aa82690cfa01c400081c127321224018810f033a26ec3148721002e3aec7b1800b01c6084c5b640319f0208ec0188207006e29ea003c3552732001c90382d48077000c1b8802913ee06a40e093990076011c7ae804906a20264028850f14da0c1c568404989fa00c447e404793ee4e640248053021e13f404f871d0c4e005e0e09399163600c400b865f15fa2bcc4d08435008e2be2029d39903822c6c81b80510d3a264a028c08f038101261a9810f12622c6a020c0c915f100ee1b88029035201043a3402d84fa033c4704029800605ec075817b02fa06a400181a3034e01241b880b300a61b441ac8029245604cc036802d05da081c8bd90191fda074402881a100b622f49db85c31f8e184406d896907ba10dc45f80de805301240298175058205f41b8802902f606a400191070002016403580671cda3b3c7b18f1904d603440469255040200ec3ea877d0cc2001c7cf828111923e8c2f18f9280d705ec0be8003040e45ec0358fec80cf0124029910702ea15f436881a302fa02cc1b8802902f606a4001800100ee0b6c033810f04c2016c05c84710e320a742578fb50b2e036402c8fa11e363d947378ed11f2a0f0c0a4803b03f6034487c925480cf119c000920f00ce02e428a8cfe80ef0124029837100520284176406b80d60682029c1a302fa01240598371005205ec0ba81a90006069c052830300a603bc7f68077056a02ac03881df015e2c6a077c00302f606a40be8175005201241b881a301660c0c0298001034e078c32c88bd03421aac88c81b521ae01ac04f82b50015014e052917b021e175c077823300a502ce83a90d323fe02ca077c0ef04d6246a077ce571c620b1c72240cf863e23c205cc60327e101260be80b9019e012405c802902ea05f400181a701de079c105806281df45ec587823304aa2112024c0b902f605f40d481a3034e033c02493c90b320c7c2178b1a819f434c8798062809302e48bd817b0006069c0248255161e2d2c0314049817200a40bd817502fa06a400181a3034e012406788e880a707bc58d93a3056901268bd8b1b00a6029418182b50bae2614895804904d607bc1218b0f0471014e029912b056d02be098865f031e0a0c25484b3046202ba055c0850cba01ac1438b1a80d722f4307806a813f280c516406b80b619640f286f30756027c03580ab0969033e879931f09a6119c9fb405380da0baa018c50f128900a6001817b00a602e42eb81a7034605d430a8063041623a48bd81b903da079c98f833f006200a40168b0f03760954067872500860c4c49a8324819f36d400d831305dd02e603181a9038205ec0ba817d0006068c83a906d04fa016c10582490172006c18e8269025602a400e829a8173010c88d832480a705ec0be80030346014c8ff907521a602e4059c38f0265014e00181a902fa05d40bd8053060600047c08ecb1cc63a4c58d80d1011a03ec20391550ef61e740e3405386e205ec0be8003034602cc03680530e9e41d491582ed203202e630a85d680a706a4059817d00a502ce0ba857d0da20dc40d4939906be17f40be8f8106e21b441af939906b20d6c0ba857d02f606a400181a7163613f420380011d96398c04680d101721dec4cb80b31c4e141496f407d804200d44739010806b0084067855d138e0702010c06303ba259a009c01305a9007637a873902b200d40018371002203bc052801d0e6218b41158fd30042046c1a389d704ae285a00ec7390dea00d40ac81a9000603bc1b88001060a0c949fc8b5f0422082c03e82d501e200741908a2680fb029435b80030e6a000431a827f228a1184190807d0d3a285a077c3711fc2000488d90f118f24a1c134914505aa0ebc145900704fe175a03ec0090b4e1f8a01ac1a9000607041b88001002203bc03e8211063200d4078801d204e2c02078cfcf25964b4a01ac0a50432084437a83410c120d2414f802113e6467493b832f006903be37a81a902b2000c19280ef0682070428286a881df15f487e90d502ee175c0dc8b4e81db032455240eb84fa)) (q (ReplayFast.packedGroup 6 0x2c06785eb014a0d6499c40b180d601342eb83670dbe192481d88ad0016033c2f580a5014214d4458885500720a2415182d50c3225b42d385bb10aa192430c866912da0f3c1b387d104e2088439180b122c246e420483f514ee1d9c97440b194e2046c57340a1838201ac06f85010dad013600580cf007201ac02680a10382144c07180a506b2092488f817f1f01028602680390dbe002c0358723126201043b982d50a3a411407188af014a3224050811b05662b44573846521f5028603d8a76809b01340e080df00161d82026c0390016010416a807b0b2901060d482910ca60ccc08280a0807301ac058804101ca02ec1a58627007222b43ad872d0d66023201cc0b100720134020800b208a1dca05dc0b10082002c134404d81ca013404780b1089a039400482c10cc200e436f806b0aca0d2c2eb829901b60004340811b0d66169c2fb88a3109a200437d84c1098e1574147914501750396058804101bf002c06740b18162016c0588059012201ac047803900a2087c064807f0a32474c2948de281630144077803900d618ec2af806914ce002c3d8404d9436140c51040418182023a01cc00b14f6002c516805301ae023c0208af901822bf435985f7113a3f5c035821f00720132020c08f00821984035800b145a087c06b8053011e2bf435980e50bee175c44e8fd714f621bc0b0875d000d00e60d4800b00720a645da91670162013c18c81dd0aba1a0445b801a8083002c0d484e30bea155c0a38aa50a52010206dc44d05321a0432d802302861c042ae40318dd6008a005c06b01ee036c00586e91fc6175c887807305a2122430c8443014a1a1439e400b81ee036c2988489006200ec0e08457001613142828a411f2d036e3279085011d020e0e080f100fd008e060802300d600bc07d80fd0106073488380db0c5e2cbc3ba80df1ae617ec178940e81b7030407d80fd00d6020c0e69107014a173c02489db00a601dc1b2807d009e4cda041c9db00a601dc1b281c10a26020c052898d0b4e171403389491162421c44a80db00c9020e4ed805300ee0d9401780db00ca25fc03e94010106067a07ec9db00a601dc370802f038201ac2eb808b014a03f40e68513085a21dc06288b10c5e421c6b9806701a2093c60c40fd93b6014c03b83650dc20acc03f850f10ee22bc0b587e10602019a07dc9db01f6030447e81c081f703040e0806b0e7a1a0c04580a4819713449b8406b81f601aa03dc0cb0dea1984003807b011d032e07e86f50a62032c2818a6d0ff62a0a07ec661012a1bd429880ce81f303e41a480fb852a29f207cc6f5019e03de03f803b038203c627f805a81cb08dc06b805315221acc2fb889d1fae22ac53d40e38bd622b41a4842920fe3ef2028ca21178201f2013c0270516175a019c6db15f9009e11b803300c6014433080270c3a00044d782bf2062085432080e527f2435457e85d714ee02a40428ad1043618ec1b488b11b62389c73183f7101a45aa019c02700660d14013861d06a22bf42eb8a7701021a5452f863b167902a62f88afc80a3009c019cafd14ee02042b98a8c804f00cc1938051043a0a2c0138add0c3a14c453b80a915660d8c12d804c80670144013853115ba2784145861d006621ec3ad8081151a3efc071819714bd01460138add2366014204dc0e3137900ee477802790be14ac3a690f70352155c2ac80270076279a013c09b26060634013929681df2b3c326805881c703bc04788ef011e43dc37786e90de214ac2ea908d035201ec88589d914ea4e6c9fc80e281df161c04740e386fe3f9c01b40df8ca618bc597883d0449036606c81c081b700bc06389a10b8a238200cc6cd0031036647e805280e3083c12581cf0466013a00dc3e502ba01c2004c009003502a600480a881af002414d405f8012017a04ac009012903460048616819f002427e40c58012182205cc0090f1502ce0048940815f00241a040ab8012260a050c0090f55027e00489c2812300244ff408f8012283a046c0090d0d02160048ca28103002457d407f80122b4a03ec009145501de0048a7880db0024562406b80122a3a033c00915e101960048ab480b70024551405980122bda02bc00911e5014e0048afe80a300245cb404f80120d82024c00915d1011e1058a08808b139427080a680870d4403e403b82a20642018c03115e900b655b8af3073e2b1a014c1510215009638f8fa721d621a200ed1690e2e0c2c00a4019909a1f6c5c390b900e9005e9b4801f040a0c640728b1c8027000c06b400da1fa003403240098e660022006d0fd0013005c00480430d510026364901d00321ccc8978859002e0034009856915622b9454580090dc6289c1f491d1068a00944a640198e66006400b87390086007200cc013002e00a40e087390c7600642d8940523b221e47d3895d0e6626ea00cc013002e1ccc00c40298b9a2472012c21f0562158435b86d50e3e0cd48f3887109f2410a00ec85905a90066543811b14e1005e80e873305722a4400993eb004a005c02180191f9628b200ccaeb00ae0ac41a387b91041005e364885905722be2009c0430026254c56e4013a3a20d14021920715ea40749f587330d9244bc15c8aa115fa18ec56883eb0189002e34481c080132a5c0648ace800f004c07682d4800b001c03180070006069c00b80050492) (ReplayFast.packedGroup 6 0x2c1178041067e0d1482e8699046614a406485090a6a012c305804d002600a404880c3030e450402a805f06de46645af85d3000201a413f91a500c201442c28e07001e27c4505816d1c5d01a602381b080bf0dfc13b803680ab29ec53b939d00ed01360058041045e417435086990e5201342ae87130e1e053c1918a8502310136305917509d606040c480bf00dd01060bc8018807b43f4005402d8016182c09981a502a2155c014c00b045e1ca400c905d271a062434c86a1060600a4833402181222b5403f8ad10d8a288200cc0190aba14ac26880210a5200040b080410011008600c852b02c2061429480410016004c144802f0aba00d40de801a8033058429a80730a521494020803d0e52149400c8289030a152c2a78095005e00841be804d0672463423f802d020e025c04690f301d5006621c85350a12058403985290a4a00f402f801300321a94048805515aa2adc56383ed0c7a12f490c405f800214a429a80730a96000c1b782cd0e2d013e019872c809b3ff4687837e802f002499c40078096001c00193388027012c0038013002d0116561806d08622b1a020c0c9013e2a52003c359000d00f62a7854b0099001e1a98006807345d42ab401980120002008c023019d001e00580070a4a023a003c0a500160044027803927320d1400c85d70082001c5a484d513da070401e83f90e82070201ec9ed052224c43a08089007a02fc12c4007801600440528345009e4e6402080190bae24c400340418032175c0208023019e1aec03592a114da476c56a401980d60984087888d0ff2229c45a805f008a008c067806b04c2043c44687f9116a229c3f980a91f724eec00c8aea8047008c005405f9322014c909807680230044035800b014a0d249cc80b3014e1424296852500ca01fc0e0806901f210fc040805f0dda0fb432383650e86213c23384d50d8610541ce84bb06061202034c03900d2028405740a780160294035834901f202045a4877680471bb401140a38ef203ba020c04101dd008e01180ee814303f40774043808603ba04fc66101b9027606080ee8043008407740078cc2001a04dc45501dd026644f80ee8013002407740978cd603ba04acb5b01dd023697380ee81170b8c07740898cc2463a043c661057d020e330867080f750740774069907e03ba031d3b701dd00be01780ee80c31984857405ba5ea03ba022c62f01dd00fe31580ee807b198422f403b889a03ba01ac68101dd00ce35986bb14bd00be004901e80270d4c009402186a2008200dc219003500ae06a8714802f000c1be400d8096000e0318215005600bc0ae80030542436c053803d16bd000e00480330022018c017815d042a04a400181c100c200ac00682ab135e005c18e80a501721a7401a401782ba13bc00b93f8806b285c1a680768067018c017815d042a04a40158163001a002400180cb008a17d48e78923165600440b0803308ee0a3404a823f01060262019c55501ba2a52017c02b001a018c0048003005e07042ae80f3206244748a382d920cd00be29a89668057003403180030016032c0e0810f00c207244e5400d80c6002414b8291005601ac0058011018a027c06b800d220e18ec20b8069015d00ae0b1816f21524d4423490ab0d32419c38380e0801b004403580c5013e035c19583291126003200ec69d002b00fc03b400985460a6401782a70552000c004836f011e00ec10b855d0cee19d433780e70056155c2eb80150306057a00ac55d0aae14242268035068a04840278837003a00b400a937101a2188c14993b10cb500ae004808f054e000c10b855d01ce1134337867505460a6401581210296013c3948751031100ae14c80030546002404782170aba19bc15380e70bae155c284844d0cee00ec1b78345005e057c23f918d038a16749b880d10c4600ac01993b1052500ae015808c806b114c2ae400980f6016c01a800301160224043812f2652027419f82a30011022601a802f0111022e03d805b006a00bc0018189025e021c044cb5f00c501ee03d800306f6016c01a80cd05463ff40048163070e11fa03dc05b00060dec0668467006a3ff45a6405b806a0a8c14c8003014a175c005809b00b601ec83389670676157430380b70cee113404b80d10022020e1a6805080f700d401782a700062cda02dc0350016034c0314035800600d202cc5f525fe4262026d3710015012e01d808e8073001400540158c0a4b9c2d0801509ca26ca016c41d0712028a00ec41b0715002e0e6800b003a012c57e802d00f62be2016c00b003a014c0258afd0d661224352803900d60a8c0268bb7156e01642eb8ad508ca0fb453d8ab70c9608840298723056600b49db8aeb066e4f92016cab70c962bcc0168b0c80b300e4020804d803a002c06c4019803229ea025c00b003a03640d480c10016007457c80ed0063138c48c401d803a00c404a806b003a012c2eb82210062016402d80ab00fe14648e984ff1bc614a40e0404b926200e2018c01d009a00e400582a30062012c5db80828097019c24480d100ca159c2eb401d807e01340358683014a022c312896f009a01ac34180a5063a00e41ac83650dbe18ec81e88b1115e20d442a804b01122b2c35c808f09c60072044c4650a062a6c2b086b901110136035804d0bae0284058803906ce1b7c324903b115a))) (q (q (ReplayFast.packedGroup 4 0x1e00785d70352001c76e83690029001e014800b003e004c00780010352001c294855700a2175c31f804b0d4a0244013828906a2029401084c10d6e0d14015866910fa21ec426875b0f8a1be43a9804f048e09142db8057090d00ae0038439239d008635b82348003003c014800b0026000200fc1a90062001a007c0070052002c00781a90a52182c01c93b2801f007c014800b21fa003a00fc007005214240d480c7005a4eca003c029001606a4003800d86a2003400f40078052002c02588d10352013400980c90a6a02940208345001e009c000836f010e008400c8071000e0c0c4ad8187015a00dc0158ebf1db239d4769830700b900ae0cd89990f4a265c015403781d23872015d2df02da38ea003c1a9003200a400580130122012c0c4800700a90086014800b0026021c01380a5019214d47748c5d1ec60c0c4ad830f1d3202b40158e2c801f00a40058041068a004c02580a5004202140d480910d4a14d41938261001e378c7c08ee903361e8c3ff836d06d618ec39f8045115e22b4232875b0fd6013c04040078096001c0c3800100060dbc04180368003175c000828b00a101360648029009606a47ed800f000e175c50d828b0002000c1b780588083003499c403d800a140406581c08053024c0474027804e28a2007c03d0352) (ReplayFast.packedGroup 3 0x42001c08f00060014005801300a1000e0008005001600bc1828003002e0d1400781a9008600cc05e8627009e228c44e884d1f4e001c55c8ad1208a003437e40078002000c002800b002e0d140d480430c4e003c027889d1f4e228c426802f060a00cc05e91cd002a2b0c55380070df900567d380050016000c23285190bde351401281610c920ab41a1400f80020272006caa9000f13040514005807a0004002800714da0034052800f0136023a007c00100262b445108fbf069a228c3ed884d00f201d45c38acb037e169c01f9064800f000c00080231289000e02582928003023c02580010006012c003829300a5)) (q (ReplayFast.packedGroup 2 0x2d400e8418800b023c000809d0352010c01793f90b4e000c047807f000e01941f681a90002010c052804b00a6024c0368519005e0c1400b83450012001403e801b0aba10e407a806700ee018c15788210091001e000808f005e06a400485290076028c045801b0069001600080130016016c00180130002) (q (ReplayFast.packedGroup 1 0x417415e90ab20cd001e000808f0012001401a843900f6000c03f800700ca0fb404e81a90086012c029809300da146405e802f0a96057402389e70132) (ReplayFast.packedGroup 0 0x258003000200440008009011e06a40178043000a01ec00385570032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29759 : (runProg 6 (evenMask 217) (s29759,get4 s29759 0) p29759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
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
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h79 h91 h95 h96 h102 h106 h109 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29759 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3611,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z987 4),Z4704,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u46 Z1939 46),(R Z5521 u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2742 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3830,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1178,(R (R Z4817 u14 14) u78 78),Z1178,Z1178⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5795 u109 109),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z2910 u128 128),Z7107,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4134,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1364,(R Z5058 u91 91),Z1364,Z1364⟩,⟨(R u46 Z2351 46),Z6109,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3086,Z7514,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z742 79),(R Z4362 u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5285 u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2601,Z6502,Z2601,Z2601⟩,⟨Z3390,(R (R (R Z7795 u64 64) u95 95) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2009,Z5571,Z2009,Z2009⟩,⟨(R u53 Z2759 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3875,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1222 96),(R (R (R Z4846 u14 14) u78 78) u102 102),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2220,(R Z5834 u109 109),Z2220,Z2220⟩,⟨(R u121 Z2938 121),(R (R Z7226 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4196 u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1438 96),(R Z5107 u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2425 u15 15),Z6226,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7577 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4416,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1787,(R (R Z5319 u91 91) u109 109),Z1787,Z1787⟩,⟨Z2662,(R (R Z6567 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3446,(R (R Z7848 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3739,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,(R (R Z4779 u14 14) u78 78),Z1093,Z1093⟩,⟨Z2042,(R Z5687 u102 102),Z2042,Z2042⟩,⟨(R u53 Z2817 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z3984 u14 14) u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1288,(R (R Z4872 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2242,Z5864,Z2242,Z2242⟩,⟨(R u121 Z2974 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4252,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1498,Z5177,Z1498,Z1498⟩,⟨Z2463,(R (R Z6345 u64 64) u128 128),Z2463,Z2463⟩,⟨(R Z3233 u64 64),Z7649,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z882,Z4526,Z882,Z882⟩,⟨(R u4 Z1825 4),Z5410,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2694,Z6630,Z2694,Z2694⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3789,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1129,(R (R Z4797 u14 14) u78 78),Z1129,Z1129⟩,⟨(R Z2082 u102 102),Z5723,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2859,(R Z7007 u95 95),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4025 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,(R (R Z4888 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u106 Z2279 106),Z6002,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3012 57),Z7476,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z599,Z4312,Z599,Z599⟩,⟨(R Z1551 u78 78),(R Z5220 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6414 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,(R (R Z7722 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z947,Z4658,Z947,Z947⟩,⟨(R u68 Z1862 68),(R Z5462 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2715,Z6702,Z2715,Z2715⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),Z4718,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1981,(R Z5531 u102 102),Z1981,Z1981⟩,⟨(R u117 Z2747 117),Z6795,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3839,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,(R (R Z4821 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2189,Z5810,Z2189,Z2189⟩,⟨(R u57 Z2920 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4166,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1403,(R Z5065 u109 109),Z1403,Z1403⟩,⟨Z2401,Z6150,Z2401,Z2401⟩,⟨Z3093,(R (R Z7530 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4374 u102 102),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u65 Z1692 65),(R Z5291 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z6522,Z2610,Z2610⟩,⟨Z3417,Z7806,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),(R (R Z4765 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2016,Z5586,Z2016,Z2016⟩,⟨(R u53 Z2763 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3880,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1228 96),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2224,Z5841,Z2224,Z2224⟩,⟨(R u121 Z2942 121),Z7242,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4210,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1449,(R Z5137 u102 102),Z1449,Z1449⟩,⟨(R u79 Z2436 79),Z6242,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7588 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4482 u102 102) u109 109),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1796,Z5334,Z1796,Z1796⟩,⟨Z2667,(R Z6578 u95 95),Z2667,Z2667⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3753,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R (R Z4783 u14 14) u78 78),Z1101,Z1101⟩,⟨Z2056,(R Z5693 u102 102),Z2056,Z2056⟩,⟨(R u53 Z2821 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z330,(R (R Z3994 u14 14) u78 78),Z330,Z330⟩,⟨Z1305,(R (R (R Z4876 u14 14) u78 78) u109 109),Z1305,Z1305⟩,⟨(R Z2264 u42 42),Z5871,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7364 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4282 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1507,Z5192,Z1507,Z1507⟩,⟨Z2472,Z6362,Z2472,Z2472⟩,⟨(R Z3258 u128 128),(R (R (R Z7659 u64 64) u95 95) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z903,Z4552,Z903,Z903⟩,⟨(R u4 Z1833 4),(R (R Z5419 u91 91) u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2699,(R (R Z6650 u64 64) u128 128),Z2699,Z2699⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3797,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5730 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2883 u64 64),(R (R Z7026 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4034 u14 14) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,(R (R Z4892 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u106 Z2284 106),Z6022,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3026 121),(R (R Z7487 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4334 u91 91),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1571,Z5228,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6426,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3355,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z966,Z4674,Z966,Z966⟩,⟨(R u53 Z1874 53),(R (R Z5481 u91 91) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),Z4732,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1988,Z5552,Z1988,Z1988⟩,⟨(R u117 Z2751 117),Z6816,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3859,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u96 Z1210 96),(R (R Z4825 u14 14) u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2198,(R Z5819 u109 109),Z2198,Z2198⟩,⟨(R u121 Z2930 121),(R Z7142 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z436,Z4178,Z436,Z436⟩,⟨(R Z1415 u32 32),Z5082,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2406,Z6170,Z2406,Z2406⟩,⟨(R Z3100 u128 128),Z7540,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4398,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1712,Z5305,Z1712,Z1712⟩,⟨Z2634,Z6538,Z2634,Z2634⟩,⟨Z3424,(R (R Z7822 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2026,(R Z5659 u102 102),Z2026,Z2026⟩,⟨(R u117 Z2784 117),Z6898,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3884,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R u57 Z1242 57),(R (R Z4855 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,Z5846,Z2233,Z2233⟩,⟨Z2946,(R Z7259 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z532 79),Z4232,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1469,Z5146,Z1469,Z1469⟩,⟨(R u79 Z2447 79),Z6274,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R Z3206 u128 128),(R Z7602 u95 95),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4496 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R Z5359 u102 102),Z1808,Z1808⟩,⟨Z2677,(R (R (R Z6597 u64 64) u95 95) u128 128),Z2677,Z2677⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1118,(R (R Z4788 u14 14) u78 78),Z1118,Z1118⟩,⟨Z2066,(R Z5697 u102 102),Z2066,Z2066⟩,⟨(R u117 Z2835 117),Z6976,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4003 u14 14) u78 78) u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1312,(R (R (R Z4880 u14 14) u78 78) u109 109),Z1312,Z1312⟩,⟨(R u106 Z2269 106),Z5962,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7397 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4292,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1527 96),Z5199,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2498,Z6378,Z2498,Z2498⟩,⟨(R Z3263 u95 95),(R (R Z7681 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z913,(R Z4626 u109 109),Z913,Z913⟩,⟨(R u4 Z1838 4),(R Z5427 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2704,Z6666,Z2704,Z2704⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,(R (R (R Z4807 u14 14) u78 78) u91 91),Z1153,Z1153⟩,⟨(R u106 Z2164 106),Z5737,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2897,(R (R Z7052 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4042 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1340,(R (R Z4896 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u46 Z2297 46),Z6050,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u121 Z3037 121),Z7499,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4342 u91 91),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1644 96),(R Z5257 u102 102),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2560,(R (R Z6446 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3373,(R (R Z7762 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z970,Z4683,Z970,Z970⟩,⟨(R u117 Z1913 117),(R Z5492 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2729 53),Z6719,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),(R (R Z4754 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2001,(R Z5564 u109 109),Z2001,Z2001⟩,⟨(R u53 Z2755 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3866,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1217 96),(R (R (R Z4842 u14 14) u78 78) u102 102),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2212,(R Z5826 u109 109),Z2212,Z2212⟩,⟨(R u121 Z2934 121),(R (R Z7171 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4190,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1431 96),(R (R Z5094 u91 91) u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2413,Z6206,Z2413,Z2413⟩,⟨(R Z3104 u128 128),(R (R Z7565 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4406,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u106 Z1746 106),Z5312,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2649,Z6558,Z2649,Z2649⟩,⟨Z3430,Z7840,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3730,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1087,(R (R Z4775 u14 14) u78 78),Z1087,Z1087⟩,⟨Z2030,(R (R Z5680 u102 102) u109 109),Z2030,Z2030⟩,⟨(R u53 Z2807 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3963,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1271 121),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2238,Z5856,Z2238,Z2238⟩,⟨(R u57 Z2951 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4246,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1481,(R Z5170 u109 109),Z1481,Z1481⟩,⟨(R u46 Z2456 46),Z6322,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3211,Z7633,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R Z4506 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,Z5401,Z1816,Z1816⟩,⟨Z2684,Z6606,Z2684,Z2684⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3783,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1125,(R (R Z4793 u14 14) u78 78),Z1125,Z1125⟩,⟨(R Z2078 u102 102),(R Z5704 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u117 Z2845 117),Z6990,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1317,(R (R Z4884 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2274,Z5978,Z2274,Z2274⟩,⟨(R u57 Z3002 57),(R (R Z7443 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4302,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1537 96),(R Z5215 u91 91),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6398 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3325,(R Z7699 u95 95),Z3325,Z3325⟩⟩,⟨⟨Z935,(R Z4646 u109 109),Z935,Z935⟩,⟨(R u68 Z1854 68),(R (R Z5447 u91 91) u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2709,Z6678,Z2709,Z2709⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3826,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1162,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1162,Z1162⟩,⟨(R u106 Z2178 106),Z5752,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2906 u128 128),Z7093,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4048 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1351,(R (R Z4900 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2308,Z6082,Z2308,Z2308⟩,⟨(R Z3073 u64 64),Z7509,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4352 u91 91),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5266,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2581,(R (R Z6490 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3382,(R (R (R Z7781 u64 64) u95 95) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z980 4),Z4692,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u46 Z1929 46),(R Z5502 u91 91),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2738 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z989 4),Z4706,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u46 Z1942 46),(R Z5525 u102 102),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2743 117),Z6781,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3833,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1179 u95 95),(R (R (R Z4818 u14 14) u78 78) u109 109),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2186 106),Z5798,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2911 u128 128),Z7108,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4142 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1367,Z5059,Z1367,Z1367⟩,⟨(R u46 Z2356 46),Z6118,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3087,(R (R Z7521 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z744 79),(R Z4364 u91 91),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1659,(R Z5287 u109 109),Z1659,Z1659⟩,⟨Z2607,Z6506,Z2607,Z2607⟩,⟨Z3412,(R (R (R Z7796 u64 64) u95 95) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1041 53),(R (R Z4761 u14 14) u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2010,Z5572,Z2010,Z2010⟩,⟨(R u53 Z2760 53),(R Z6850 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3876,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1223 96),(R (R (R Z4847 u14 14) u78 78) u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2221,(R Z5837 u109 109),Z2221,Z2221⟩,⟨(R u121 Z2939 121),Z7227,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4198,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1439 96),Z5108,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2433,(R (R Z6232 u64 64) u128 128),Z2433,Z2433⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7579 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4418,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1788,(R Z5326 u91 91),Z1788,Z1788⟩,⟨Z2663,(R (R Z6568 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3469,(R (R Z7852 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3742,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,(R (R Z4780 u14 14) u78 78),Z1098,Z1098⟩,⟨Z2044,(R Z5688 u102 102),Z2044,Z2044⟩,⟨(R u53 Z2818 53),Z6949,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z3986 u14 14) u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1299,(R (R Z4873 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2247,Z5865,Z2247,Z2247⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7342 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4254 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1499 u95 95),Z5181,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u46 Z2465 46),(R (R Z6346 u64 64) u128 128),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R Z3234 u64 64),Z7650,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z885,Z4532,Z885,Z885⟩,⟨(R u4 Z1827 4),Z5411,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2695,Z6634,Z2695,Z2695⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3791,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1130,(R (R Z4798 u14 14) u78 78),Z1130,Z1130⟩,⟨Z2083,Z5724,Z2083,Z2083⟩,⟨Z2878,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4026 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1329,(R (R Z4889 u14 14) u78 78),Z1329,Z1329⟩,⟨(R u106 Z2280 106),Z6006,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3013 57),(R (R Z7478 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z618,(R Z4314 u91 91),Z618,Z618⟩,⟨Z1564,(R Z5221 u91 91),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6416 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,(R (R Z7731 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z950,Z4666,Z950,Z950⟩,⟨(R u68 Z1863 68),(R (R Z5473 u91 91) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2716,(R (R Z6705 u64 64) u128 128),Z2716,Z2716⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),Z4722,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1982,Z5535,Z1982,Z1982⟩,⟨(R u117 Z2748 117),Z6800,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3841,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1186,(R (R Z4822 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2193,Z5812,Z2193,Z2193⟩,⟨(R u57 Z2922 57),Z7135,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4170,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1404,Z5069,Z1404,Z1404⟩,⟨Z2402,Z6158,Z2402,Z2402⟩,⟨Z3094,(R Z7533 u95 95),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z753 79),Z4378,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u65 Z1698 65),Z5296,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6526,Z2611,Z2611⟩,⟨Z3418,(R (R Z7807 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),(R (R Z4766 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2021,(R Z5656 u102 102),Z2021,Z2021⟩,⟨(R u117 Z2780 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3881,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1231,(R (R Z4852 u14 14) u78 78),Z1231,Z1231⟩,⟨Z2225,Z5842,Z2225,Z2225⟩,⟨(R u121 Z2943 121),Z7246,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z517,Z4220,Z517,Z517⟩,⟨Z1450,Z5141,Z1450,Z1450⟩,⟨(R u79 Z2437 79),(R Z6258 u95 95),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3158,(R (R Z7596 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u96 Z803 96),(R Z4490 u102 102),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1799,Z5339,Z1799,Z1799⟩,⟨Z2668,(R Z6582 u95 95),Z2668,Z2668⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3754,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1113,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1113,Z1113⟩,⟨Z2061,(R Z5694 u102 102),Z2061,Z2061⟩,⟨(R u53 Z2822 53),Z6965,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,(R (R Z3996 u14 14) u78 78),Z334,Z334⟩,⟨Z1307,(R (R (R Z4877 u14 14) u78 78) u109 109),Z1307,Z1307⟩,⟨(R Z2266 u42 42),Z5947,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2979 121),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4286,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1509,(R Z5193 u91 91),Z1509,Z1509⟩,⟨Z2485,(R Z6366 u95 95),Z2485,Z2485⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z7666 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z905,Z4616,Z905,Z905⟩,⟨(R u4 Z1834 4),(R (R Z5423 u91 91) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2700,(R (R Z6652 u64 64) u128 128),Z2700,Z2700⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3801,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1137,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1137,Z1137⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5731 u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2891,(R (R Z7030 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4038 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,(R (R Z4893 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2285,(R (R Z6026 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u121 Z3027 121),(R (R Z7488 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4336 u91 91),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5229,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6430,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3357,(R (R Z7747 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z967 u91 91),Z4676,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1879 53),(R (R Z5483 u91 91) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),(R (R Z4751 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1995,Z5555,Z1995,Z1995⟩,⟨(R u117 Z2752 117),Z6818,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3860,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1212,(R (R (R Z4838 u14 14) u78 78) u102 102),Z1212,Z1212⟩,⟨Z2200,(R Z5821 u109 109),Z2200,Z2200⟩,⟨(R u121 Z2931 121),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z440,Z4182,Z440,Z440⟩,⟨Z1418,Z5087,Z1418,Z1418⟩,⟨Z2407,Z6178,Z2407,Z2407⟩,⟨(R Z3101 u128 128),(R (R Z7545 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4400,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1734 u42 42),Z5306,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2635,Z6542,Z2635,Z2635⟩,⟨Z3425,(R (R Z7831 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R Z4770 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2027,(R Z5660 u102 102),Z2027,Z2027⟩,⟨(R u117 Z2786 117),Z6899,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3885,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R u57 Z1248 57),(R (R Z4856 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,Z5849,Z2235,Z2235⟩,⟨(R u57 Z2947 57),(R Z7262 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4234,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1470,(R Z5157 u109 109),Z1470,Z1470⟩,⟨(R Z2448 u109 109),Z6282,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R (R Z7604 u64 64) u95 95) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4498 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,(R Z5362 u102 102),Z1813,Z1813⟩,⟨Z2678,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2678,Z2678⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1119,(R (R Z4790 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2073,(R Z5698 u102 102),Z2073,Z2073⟩,⟨(R u117 Z2836 117),Z6980,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4004 u14 14) u78 78) u102 102),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1313,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1313,Z1313⟩,⟨(R u106 Z2270 106),Z5966,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2999,(R (R Z7410 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z583 68),Z4294,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1528 96),Z5207,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6382,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3317,(R (R Z7686 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z914,(R Z4634 u109 109),Z914,Z914⟩,⟨(R u68 Z1848 68),(R Z5429 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2705,(R (R Z6669 u64 64) u128 128),Z2705,Z2705⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3808,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1156,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1156,Z1156⟩,⟨(R u106 Z2166 106),Z5745,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2898,(R (R Z7067 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4043 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1346,(R (R Z4897 u14 14) u78 78),Z1346,Z1346⟩,⟨(R u46 Z2299 46),Z6062,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z3039 121),(R (R Z7500 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4344 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1646 96),Z5259,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2576,(R (R Z6448 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3375,(R (R Z7767 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z973 4),Z4686,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5493 u91 91),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u53 Z2732 53),Z6721,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z4756 u14 14) u78 78) u102 102),Z1023,Z1023⟩,⟨Z2004,(R Z5565 u109 109),Z2004,Z2004⟩,⟨(R u53 Z2756 53),Z6831,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3868,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1218,(R (R (R Z4843 u14 14) u78 78) u102 102),Z1218,Z1218⟩,⟨Z2214,(R Z5830 u109 109),Z2214,Z2214⟩,⟨(R u121 Z2935 121),(R (R Z7172 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4193 u91 91),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u96 Z1432 96),(R Z5095 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2415,Z6210,Z2415,Z2415⟩,⟨Z3105,(R (R Z7566 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4410,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R Z1761 u102 102),(R Z5313 u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2659,Z6562,Z2659,Z2659⟩,⟨Z3441,(R (R Z7841 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3732,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R (R (R Z4776 u14 14) u78 78) u109 109),Z1088,Z1088⟩,⟨Z2032,(R (R Z5681 u102 102) u109 109),Z2032,Z2032⟩,⟨(R u53 Z2808 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3967,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u121 Z1279 121),(R (R Z4869 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z5859,Z2239,Z2239⟩,⟨(R u57 Z2953 57),(R (R Z7291 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4248,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1495 u95 95),(R Z5171 u109 109),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u46 Z2458 46),Z6326,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3230,Z7635,Z3230,Z3230⟩⟩,⟨⟨(R u65 Z851 65),(R Z4510 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,Z5402,Z1817,Z1817⟩,⟨Z2690,Z6622,Z2690,Z2690⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3784,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1126,(R (R Z4794 u14 14) u78 78),Z1126,Z1126⟩,⟨(R Z2079 u102 102),(R Z5717 u109 109),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u117 Z2846 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1320,(R (R Z4885 u14 14) u78 78),Z1320,Z1320⟩,⟨Z2275,Z5986,Z2275,Z2275⟩,⟨(R u57 Z3003 57),(R (R Z7452 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4303,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1539 96),(R Z5216 u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2505 u128 128),(R (R Z6400 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3331,(R Z7702 u95 95),Z3331,Z3331⟩⟩,⟨⟨Z938,Z4650,Z938,Z938⟩,⟨(R u68 Z1857 68),(R (R Z5450 u91 91) u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2710,Z6682,Z2710,Z2710⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3827,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1174,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1174,Z1174⟩,⟨(R u106 Z2182 106),(R Z5789 u109 109),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2907 u128 128),(R (R Z7094 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4122,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1353,(R (R Z4901 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2313,Z6094,Z2313,Z2313⟩,⟨(R Z3074 u64 64),Z7510,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4354 u91 91),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5267,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2582,(R (R Z6491 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3384,(R Z7784 u95 95),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z982 4),Z4694,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1931,(R Z5505 u91 91),Z1931,Z1931⟩,⟨(R u117 Z2739 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z990 4),Z4708,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u46 Z1944 46),(R Z5526 u102 102),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u117 Z2744 117),Z6787,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3835,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1180 u95 95),(R (R Z4819 u14 14) u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5800,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z2914 57),Z7115,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4158 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R Z5061 u102 102),Z1394,Z1394⟩,⟨(R u46 Z2362 46),Z6142,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3088,(R Z7522 u95 95),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z746 79),(R Z4366 u91 91),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u1 Z1663 1),(R Z5288 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,Z6510,Z2608,Z2608⟩,⟨Z3413,Z7801,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1053 117),(R (R Z4762 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2012,Z5576,Z2012,Z2012⟩,⟨(R u53 Z2761 53),(R Z6853 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,Z3877,Z225,Z225⟩,⟨Z1224,(R (R (R Z4848 u14 14) u78 78) u102 102),Z1224,Z1224⟩,⟨Z2222,Z5838,Z2222,Z2222⟩,⟨(R u121 Z2940 121),Z7232,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z493,Z4199,Z493,Z493⟩,⟨(R Z1444 u91 91),Z5109,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u79 Z2434 79),Z6234,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7582,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z791 79),Z4420,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1789,(R Z5328 u102 102),Z1789,Z1789⟩,⟨Z2665,(R Z6574 u95 95),Z2665,Z2665⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3745,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1099,(R (R Z4781 u14 14) u78 78),Z1099,Z1099⟩,⟨Z2052,(R Z5689 u102 102),Z2052,Z2052⟩,⟨(R u53 Z2819 53),Z6956,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z3988 u14 14) u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1300,(R (R Z4874 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2248,Z5867,Z2248,Z2248⟩,⟨(R u121 Z2976 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4258,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1500,Z5185,Z1500,Z1500⟩,⟨(R u46 Z2467 46),(R (R Z6348 u64 64) u128 128),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R Z3235 u64 64),(R (R Z7651 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z887,Z4543,Z887,Z887⟩,⟨(R u4 Z1828 4),Z5414,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2697,Z6642,Z2697,Z2697⟩,Z3528⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3792,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1132,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1132,Z1132⟩,⟨(R u57 Z2095 57),(R Z5725 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2880 u64 64),(R (R Z7015 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4027 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1331,(R (R Z4890 u14 14) u78 78),Z1331,Z1331⟩,⟨(R u106 Z2281 106),Z6010,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3014 57),Z7480,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z619,(R (R Z4322 u91 91) u102 102),Z619,Z619⟩,⟨Z1566,(R Z5223 u102 102),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6422,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3352,(R (R Z7732 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z956,Z4668,Z956,Z956⟩,⟨(R u68 Z1864 68),(R Z5476 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2717,(R (R Z6706 u64 64) u128 128),Z2717,Z2717⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),Z4727,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,Z5538,Z1984,Z1984⟩,⟨(R u117 Z2749 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3854,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1189,(R (R Z4823 u14 14) u78 78),Z1189,Z1189⟩,⟨Z2194,Z5816,Z2194,Z2194⟩,⟨(R u57 Z2927 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4172,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1409,Z5072,Z1409,Z1409⟩,⟨Z2403,Z6162,Z2403,Z2403⟩,⟨Z3098,(R Z7536 u95 95),Z3098,Z3098⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4390 u109 109),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u65 Z1700 65),Z5297,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R (R Z6530 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3420,(R (R Z7817 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R (R Z4767 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2024,(R Z5657 u102 102),Z2024,Z2024⟩,⟨(R u117 Z2781 117),(R (R Z6882 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3882,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1235,(R (R Z4853 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2228,Z5843,Z2228,Z2228⟩,⟨(R u121 Z2944 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4226,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1455,Z5143,Z1455,Z1455⟩,⟨(R u79 Z2445 79),Z6266,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R Z3180 u64 64),(R Z7597 u95 95),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4492 u102 102),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1802,(R Z5356 u102 102),Z1802,Z1802⟩,⟨Z2671,(R Z6589 u95 95),Z2671,Z2671⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,(R (R Z4785 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2064,(R Z5695 u102 102),Z2064,Z2064⟩,⟨(R u117 Z2833 117),Z6969,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4001 u14 14) u78 78) u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1310,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1310,Z1310⟩,⟨Z2267,Z5954,Z2267,Z2267⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7387 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4290,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1518,Z5194,Z1518,Z1518⟩,⟨Z2487,Z6370,Z2487,Z2487⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7672 u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z908,Z4620,Z908,Z908⟩,⟨(R u4 Z1836 4),(R Z5424 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2701,Z6654,Z2701,Z2701⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3803,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1146,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z1146,Z1146⟩,⟨(R u121 Z2123 121),Z5734,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2892,(R (R Z7035 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4040 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,(R (R Z4894 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2287,(R (R Z6028 u64 64) u128 128),Z2287,Z2287⟩,⟨(R u121 Z3028 121),(R Z7492 u95 95),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4338 u91 91) u109 109),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5233,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6438,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3359,(R (R Z7753 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z968 u91 91),Z4678,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1885 53),(R (R Z5484 u91 91) u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2726 53),Z6716,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R (R Z4752 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1998,(R Z5559 u109 109),Z1998,Z1998⟩,⟨Z2753,Z6823,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z206 65),Z3861,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1213 96),(R (R (R Z4840 u14 14) u78 78) u102 102),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2207,(R Z5822 u109 109),Z2207,Z2207⟩,⟨(R u121 Z2932 121),Z7146,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4186,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1419 u32 32),(R Z5088 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2409,Z6182,Z2409,Z2409⟩,⟨Z3102,Z7554,Z3102,Z3102⟩⟩,⟨⟨Z758,Z4402,Z758,Z758⟩,⟨Z1735,Z5309,Z1735,Z1735⟩,⟨Z2639,Z6546,Z2639,Z2639⟩,⟨Z3427,(R (R Z7832 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3727,Z35,Z35⟩,⟨(R u117 Z1069 117),(R (R (R Z4772 u14 14) u78 78) u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2028,(R Z5662 u102 102),Z2028,Z2028⟩,⟨(R u117 Z2788 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z281,Z3886,Z281,Z281⟩,⟨(R u121 Z1268 121),(R (R Z4857 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2236,Z5852,Z2236,Z2236⟩,⟨(R u57 Z2948 57),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z546,Z4238,Z546,Z546⟩,⟨Z1472,Z5161,Z1472,Z1472⟩,⟨Z2454,Z6286,Z2454,Z2454⟩,⟨(R (R Z3208 u110 110) u128 128),Z7620,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4502 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z5371,Z1814,Z1814⟩,⟨Z2679,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2679,Z2679⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1123,(R (R (R Z4791 u14 14) u78 78) u109 109),Z1123,Z1123⟩,⟨Z2076,(R Z5699 u102 102),Z2076,Z2076⟩,⟨(R u117 Z2843 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4006 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1315,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1315,Z1315⟩,⟨(R u106 Z2271 106),Z5970,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3000 57),Z7428,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4296,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1530 96),(R Z5213 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2502 u110 110),Z6390,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3319,(R (R Z7687 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z916,(R Z4639 u109 109),Z916,Z916⟩,⟨(R u68 Z1851 68),(R (R Z5443 u91 91) u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2706,(R (R Z6670 u64 64) u128 128),Z2706,Z2706⟩,Z3545⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3809,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1158,(R (R (R Z4809 u14 14) u78 78) u91 91),Z1158,Z1158⟩,⟨(R u106 Z2176 106),Z5746,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2901,(R (R Z7081 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z384,(R (R Z4044 u14 14) u78 78),Z384,Z384⟩,⟨Z1347,(R (R Z4898 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u46 Z2302 46),Z6077,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3052,Z7501,Z3052,Z3052⟩⟩,⟨⟨(R u79 Z732 79),(R Z4346 u91 91),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u96 Z1649 96),(R Z5260 u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2577,Z6486,Z2577,Z2577⟩,⟨Z3376,(R (R Z7768 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z976 4),Z4688,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u46 Z1926 46),(R Z5494 u91 91),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2736 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),(R (R Z4757 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2005,Z5568,Z2005,Z2005⟩,⟨(R u53 Z2757 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3873,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1219 96),(R (R (R Z4844 u14 14) u78 78) u102 102),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2216,(R Z5831 u109 109),Z2216,Z2216⟩,⟨(R u121 Z2936 121),(R Z7179 u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4194 u91 91),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u96 Z1433 96),(R Z5101 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2418,Z6214,Z2418,Z2418⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7569 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4411,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1765,(R (R Z5315 u91 91) u102 102),Z1765,Z1765⟩,⟨Z2660,(R (R Z6565 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3443,(R (R Z7842 u64 64) u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3733,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,(R (R Z4777 u14 14) u78 78),Z1090,Z1090⟩,⟨Z2033,(R (R Z5683 u102 102) u109 109),Z2033,Z2033⟩,⟨(R u53 Z2809 53),Z6934,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z310,(R (R Z3978 u14 14) u78 78),Z310,Z310⟩,⟨(R u121 Z1280 121),(R (R Z4870 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,Z5861,Z2240,Z2240⟩,⟨(R u57 Z2955 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4250,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1496 u95 95),Z5174,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2459,Z6330,Z2459,Z2459⟩,⟨Z3231,Z7640,Z3231,Z3231⟩⟩,⟨⟨Z859,Z4520,Z859,Z859⟩,⟨Z1818,Z5406,Z1818,Z1818⟩,⟨Z2692,(R (R Z6626 u64 64) u128 128),Z2692,Z2692⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3786,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1127,(R (R Z4795 u14 14) u78 78),Z1127,Z1127⟩,⟨(R Z2080 u102 102),Z5718,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u117 Z2847 117),Z6999,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4022 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1325,(R (R Z4886 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2276,Z5990,Z2276,Z2276⟩,⟨(R u57 Z3010 57),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4306,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1541 96),(R Z5217 u91 91),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6406,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3337,(R (R (R Z7704 u64 64) u95 95) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z940,Z4652,Z940,Z940⟩,⟨(R u68 Z1859 68),(R (R Z5453 u91 91) u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2713,(R (R Z6686 u64 64) u128 128),Z2713,Z2713⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3828,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1176 u95 95),(R (R (R Z4814 u14 14) u78 78) u102 102),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5792 u109 109),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z2908,(R Z7098 u95 95),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z398 1),Z4126,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z4902 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2321,(R (R Z6098 u64 64) u128 128),Z2321,Z2321⟩,⟨(R Z3075 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4358 u91 91),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5277 u109 109),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2585,(R (R Z6492 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3385,(R (R (R Z7786 u64 64) u95 95) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z984 4),Z4699,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u46 Z1935 46),(R Z5506 u91 91),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2740 117),Z6767,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z999 68),Z4714,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1977,(R Z5528 u102 102),Z1977,Z1977⟩,⟨(R u117 Z2745 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3837,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1181 u95 95),(R (R Z4820 u14 14) u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R u106 Z2188 106) u110 110),Z5801,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z2918 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4162,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,Z5062,Z1398,Z1398⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),Z6146,(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,⟨Z3092,Z7528,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z749 79),(R Z4368 u91 91),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1689 65),(R Z5290 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,Z6514,Z2609,Z2609⟩,⟨Z3415,Z7805,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),(R (R Z4764 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2014,Z5583,Z2014,Z2014⟩,⟨(R u53 Z2762 53),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,Z3879,Z228,Z228⟩,⟨(R u96 Z1226 96),(R (R Z4850 u14 14) u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2223,Z5839,Z2223,Z2223⟩,⟨(R u121 Z2941 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4206 u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1447,Z5114,Z1447,Z1447⟩,⟨Z2435,Z6238,Z2435,Z2435⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7587 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4478 u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1794,(R Z5332 u109 109),Z1794,Z1794⟩,⟨Z2666,(R Z6577 u95 95),Z2666,Z2666⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3750,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,(R (R Z4782 u14 14) u78 78),Z1100,Z1100⟩,⟨Z2055,(R Z5692 u102 102),Z2055,Z2055⟩,⟨(R u53 Z2820 53),Z6957,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z327 79),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1302,(R (R Z4875 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2252,Z5868,Z2252,Z2252⟩,⟨(R u121 Z2977 121),(R Z7362 u95 95),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4266 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1505,Z5189,Z1505,Z1505⟩,⟨(R u46 Z2469 46),Z6350,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3237,(R Z7654 u95 95),Z3237,Z3237⟩⟩,⟨⟨Z888,Z4548,Z888,Z888⟩,⟨(R u4 Z1831 4),Z5417,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2698,Z6646,Z2698,Z2698⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3795,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1134,(R (R (R (R Z4801 u14 14) u78 78) u91 91) u102 102),Z1134,Z1134⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5729 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2881 u64 64),(R (R Z7021 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4028 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1335,(R (R Z4891 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u106 Z2282 106),Z6018,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3015 57),(R (R Z7482 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4328 u91 91),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1568,(R Z5227 u109 109),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6425,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3353,(R Z7738 u95 95),Z3353,Z3353⟩⟩,⟨⟨(R Z964 u91 91),Z4670,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1871,(R Z5479 u91 91),Z1871,Z1871⟩,⟨Z2718,(R (R Z6708 u64 64) u128 128),Z2718,Z2718⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),Z4728,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1986,(R Z5551 u109 109),Z1986,Z1986⟩,⟨(R u117 Z2750 117),(R Z6809 u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3858,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R Z1207 u32 32),(R (R Z4824 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2196,(R Z5817 u109 109),Z2196,Z2196⟩,⟨(R u57 Z2929 57),(R Z7139 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4174,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1410,(R Z5076 u102 102),Z1410,Z1410⟩,⟨Z2404,(R (R Z6168 u64 64) u128 128),Z2404,Z2404⟩,⟨(R Z3099 u128 128),(R (R (R Z7538 u64 64) u95 95) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4394,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1706,Z5302,Z1706,Z1706⟩,⟨Z2623,(R (R Z6532 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3422,Z7821,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R (R Z4768 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2025,(R Z5658 u102 102),Z2025,Z2025⟩,⟨(R u117 Z2783 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3883,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u57 Z1239 57),(R (R Z4854 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,Z5845,Z2230,Z2230⟩,⟨(R u121 Z2945 121),(R (R Z7256 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4230,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1459,Z5144,Z1459,Z1459⟩,⟨(R u79 Z2446 79),Z6270,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7599 u95 95),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z811,(R Z4494 u102 102),Z811,Z811⟩,⟨Z1805,(R Z5358 u102 102),Z1805,Z1805⟩,⟨Z2672,(R Z6594 u95 95),Z2672,Z2672⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1116,(R (R (R Z4787 u14 14) u78 78) u102 102),Z1116,Z1116⟩,⟨Z2065,(R Z5696 u102 102),Z2065,Z2065⟩,⟨(R u117 Z2834 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4002 u14 14) u78 78) u102 102),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1311,(R (R (R Z4879 u14 14) u78 78) u109 109),Z1311,Z1311⟩,⟨(R Z2268 u42 42),Z5958,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2981 121),(R (R Z7396 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4291,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5196 u102 102),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2489,Z6374,Z2489,Z2489⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z7677 u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z911,(R Z4622 u109 109),Z911,Z911⟩,⟨(R u4 Z1837 4),(R Z5425 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2703,Z6662,Z2703,Z2703⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3805,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,(R (R (R Z4806 u14 14) u78 78) u91 91),Z1151,Z1151⟩,⟨(R u121 Z2125 121),Z5736,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2895,(R (R Z7036 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4041 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1339,(R (R Z4895 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2293,Z6046,Z2293,Z2293⟩,⟨(R u121 Z3036 121),Z7495,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4340 u91 91) u109 109),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1643 96),(R Z5247 u102 102),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6442,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3372,(R (R Z7758 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R Z969 u91 91),Z4682,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1909 117),(R (R Z5487 u91 91) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2728 53),Z6717,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2000,(R Z5562 u109 109),Z2000,Z2000⟩,⟨(R u53 Z2754 53),Z6827,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3862,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1216 96),(R (R (R (R Z4841 u14 14) u78 78) u102 102) u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2210,(R Z5823 u109 109),Z2210,Z2210⟩,⟨(R u121 Z2933 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4188,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1420 u32 32),(R (R Z5090 u91 91) u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2412,Z6202,Z2412,Z2412⟩,⟨(R Z3103 u128 128),(R (R Z7556 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4404,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1736 u42 42),Z5310,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2648,Z6550,Z2648,Z2648⟩,⟨Z3428,(R (R Z7836 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R (R Z4773 u14 14) u78 78),Z1076,Z1076⟩,⟨Z2029,(R Z5679 u102 102),Z2029,Z2029⟩,⟨Z2806,Z6910,Z2806,Z2806⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z3895 u14 14) u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1270 121),(R (R Z4858 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2237,Z5854,Z2237,Z2237⟩,⟨(R u57 Z2950 57),Z7280,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4242,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1473,Z5164,Z1473,Z1473⟩,⟨(R u46 Z2455 46),Z6310,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R Z3209 u110 110),(R (R Z7632 u64 64) u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4504 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,(R Z5395 u109 109),Z1815,Z1815⟩,⟨Z2683,Z6602,Z2683,Z2683⟩,Z3496⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3780,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1124,(R (R Z4792 u14 14) u78 78),Z1124,Z1124⟩,⟨(R Z2077 u102 102),(R Z5701 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u117 Z2844 117),Z6989,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4008 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1316,(R (R Z4883 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u106 Z2272 106),Z5974,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3001 57),(R (R Z7433 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4298,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1533,(R (R Z5214 u91 91) u109 109),Z1533,Z1533⟩,⟨(R (R Z2503 u110 110) u128 128),Z6394,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3323,(R (R Z7696 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z917,(R Z4642 u109 109),Z917,Z917⟩,⟨(R u68 Z1853 68),(R (R (R Z5446 u91 91) u102 102) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2707,(R (R Z6672 u64 64) u128 128),Z2707,Z2707⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3823,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1161,(R (R (R Z4810 u14 14) u78 78) u91 91),Z1161,Z1161⟩,⟨(R u106 Z2177 106),Z5748,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2904,Z7083,Z2904,Z2904⟩⟩,⟨⟨Z387,(R (R Z4046 u14 14) u78 78),Z387,Z387⟩,⟨Z1349,(R (R Z4899 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u46 Z2304 46),Z6078,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3072,Z7502,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z733 79),(R Z4350 u91 91),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5261,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2580,(R (R Z6489 u64 64) u128 128),Z2580,Z2580⟩,⟨Z3380,(R Z7773 u95 95),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z978 4),Z4690,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1928,(R Z5501 u91 91),Z1928,Z1928⟩,⟨(R u117 Z2737 117),Z6742,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R Z4759 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2008,Z5570,Z2008,Z2008⟩,⟨(R u53 Z2758 53),Z6845,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3874,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1221,(R (R (R Z4845 u14 14) u78 78) u102 102),Z1221,Z1221⟩,⟨Z2219,(R Z5833 u109 109),Z2219,Z2219⟩,⟨(R u121 Z2937 121),Z7221,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4195 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1435,(R Z5103 u102 102),Z1435,Z1435⟩,⟨(R Z2423 u15 15),Z6222,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7576,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4414,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1782,(R Z5318 u91 91),Z1782,Z1782⟩,⟨Z2661,(R (R Z6566 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3445,(R (R Z7847 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3735,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1092,(R (R Z4778 u14 14) u78 78),Z1092,Z1092⟩,⟨Z2038,(R (R Z5686 u102 102) u109 109),Z2038,Z2038⟩,⟨(R u53 Z2810 53),Z6940,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z3982 u14 14) u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R Z1282 u91 91),(R (R Z4871 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2241,Z5862,Z2241,Z2241⟩,⟨(R u121 Z2973 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4251,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1497 u95 95),Z5176,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2461,Z6342,Z2461,Z2461⟩,⟨(R Z3232 u64 64),(R (R Z7642 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z864,(R Z4522 u109 109),Z864,Z864⟩,⟨(R u4 Z1822 4),Z5407,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2693,(R (R Z6628 u64 64) u128 128),Z2693,Z2693⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3787,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1128,(R (R Z4796 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2081,Z5719,Z2081,Z2081⟩,⟨(R u117 Z2848 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4023 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1326,(R (R Z4887 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2278,(R Z5994 u95 95),Z2278,Z2278⟩,⟨(R u57 Z3011 57),Z7474,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z595,Z4310,Z595,Z595⟩,⟨Z1544,(R Z5218 u91 91),Z1544,Z1544⟩,⟨Z2507,Z6410,Z2507,Z2507⟩,⟨Z3339,Z7720,Z3339,Z3339⟩⟩,⟨⟨Z944,Z4654,Z944,Z944⟩,⟨(R u68 Z1860 68),(R (R Z5456 u91 91) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2714,(R (R Z6688 u64 64) u128 128),Z2714,Z2714⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3829,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1177 u95 95),(R (R Z4815 u14 14) u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5794 u109 109),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z2909 u128 128),(R (R Z7106 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4130 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1363,(R (R Z4903 u14 14) u78 78),Z1363,Z1363⟩,⟨(R u46 Z2350 46),(R (R Z6100 u64 64) u128 128),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3076,Z7512,Z3076,Z3076⟩⟩,⟨⟨(R u79 Z740 79),(R Z4359 u91 91),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5283,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2598,(R Z6498 u95 95),Z2598,Z2598⟩,⟨Z3386,(R (R (R Z7790 u64 64) u95 95) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z986 4),Z4702,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,(R Z5508 u91 91),Z1937,Z1937⟩,⟨(R u117 Z2741 117),(R Z6770 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3606⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29759 ok29759)
