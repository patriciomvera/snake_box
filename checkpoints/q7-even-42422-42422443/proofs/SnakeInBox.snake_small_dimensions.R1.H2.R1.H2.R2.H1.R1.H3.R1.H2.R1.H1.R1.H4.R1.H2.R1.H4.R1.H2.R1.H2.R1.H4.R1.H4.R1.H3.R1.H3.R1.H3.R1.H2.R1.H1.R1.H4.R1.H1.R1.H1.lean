import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s33247 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 105014032031887) (lf 1117004865827602460) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091067) (lf 124807723647008) (lf 16980091067) (lf 16980091067)) (node (lf 123709890977997) (lf 828744798566613014) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 1812062219) (lf 3391803) (lf 1812062219) (lf 1812062219)) (node (lf 3825606697) (lf 100067101294636) (lf 3825606697) (lf 3825606697)) (node (lf 1026932878448541828) (lf 138001863278660) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003056068993060733092) (lf 91264834125856) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812111379) (lf 3309929) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155307) (lf 8265105227498765598796) (lf 105015240155307) (lf 105015240155307)) (node (lf 990904631520952460) (lf 7969822179145682452492) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2072813) (lf 855780692532379696) (lf 2072813) (lf 2072813))) (node (node (lf 50031738707987) (lf 112159246417996) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772698647) (lf 137998104789004) (lf 31339772698647) (lf 31339772698647)) (node (lf 972895731106496662) (lf 7305793436785970806798) (lf 972895731106496662) (lf 972895731106496662)) (lf 2072821))) (node (node (node (lf 1335435) (lf 3195157) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 1008926169741606940) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309471) (lf 1022421580158320678) (lf 105015911309471) (lf 105015911309471)) (node (lf 52232909938719) (lf 828744801116946454) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 81000833945388945089052676) (lf 3440973) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3020251147) (lf 138550008840236) (lf 3020251147) (lf 3020251147)) (node (lf 8486466157489704943750) (lf 5682263784414951669772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757367775272) (lf 990893079265738784) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10182981044251920580612) (lf 3375481) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1450033) (lf 117661569302606) (lf 1450033) (lf 1450033)) (node (lf 130855776895174) (lf 8560145011103226118156) (lf 130855776895174) (lf 130855776895174)) (node (lf 16040911055) (lf 855787289602146364) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143888236557) (lf 14362402902) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802505322647) (lf 1022418280012775438) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930391) (lf 693635708623208468) (lf 136904298930391) (lf 136904298930391)) (lf 8121147497))) (node (node (node (lf 319495) (lf 3522847) (lf 319495) (lf 319495)) (node (lf 15369314469) (lf 9297942726354516951070) (lf 15369314469) (lf 15369314469)) (node (lf 4094107681) (lf 1022424879901212728) (lf 4094107681) (lf 4094107681)) (node (lf 53332555800609) (lf 891797393312579610) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 81605370723245044590043142) (lf 3490133) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 33538393350157) (lf 112162400469046) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638143177) (lf 8117243009348296425484) (lf 15638143177) (lf 15638143177)) (node (lf 16712016041) (lf 108857020432416) (lf 16712016041) (lf 16712016041))) (node (node (lf 6715326495144419672198) (lf 94560953008133) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959840787) (lf 15435874388) (lf 3959840787) (lf 3959840787)) (node (lf 6107603027) (lf 675618011578810382) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 1044939574134685758) (lf 974899) (lf 974899))) (node (node (lf 51129237020685) (lf 15436144742) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622825) (lf 137998642053140) (lf 16711622825) (lf 16711622825)) (node (lf 104576584816600607743361050) (lf 81370168950804) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 9187586568371679461560))) (node (node (node (lf 1384583) (lf 3391789) (lf 1384583) (lf 1384583)) (node (lf 127005338427555) (lf 1134993975838146590) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624729795) (lf 138001326407740) (lf 13624729795) (lf 13624729795)) (node (lf 811043) (lf 7231979445490303877146) (lf 811043) (lf 811043))) (node (node (lf 1140973581) (lf 3162463) (lf 1140973581) (lf 1140973581)) (node (lf 130304812916909) (lf 117660227125306) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679437) (lf 76971182915596) (lf 1679437) (lf 1679437)) (node (lf 1958115) (lf 8117360117232259432486) (lf 1958115) (lf 1958115))) (node (node (lf 10268893333) (lf 981879282806915077) (lf 10268893333) (lf 10268893333)) (node (lf 16443220153) (lf 136354072559706) (lf 16443220153) (lf 16443220153)) (node (lf 102762974726246480931749908) (lf 891790796242812942) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056371)) (node (node (lf 52229017165839) (lf 94563637493788) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224227824150620029082) (lf 1130506870898262042) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294605) (lf 855765298430066708) (lf 51133398294605) (lf 51133398294605)) (lf 1139548161054572732)))) (node (node (node (node (lf 286731) (lf 3211529) (lf 286731) (lf 286731)) (node (lf 104464276209806) (lf 981897974504865820) (lf 104464276209806) (lf 104464276209806)) (node (lf 1564735) (lf 124809065988128) (lf 1564735) (lf 1564735)) (node (lf 123160135155916) (lf 82468741054486) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 13624254603) (lf 3522875) (lf 13624254603) (lf 13624254603)) (node (lf 12416524455) (lf 112161729380396) (lf 12416524455) (lf 12416524455)) (node (lf 98530627489893313900199942) (lf 138001997611078) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 1044926379994693664) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403094675) (lf 3441003) (lf 10403094675) (lf 10403094675)) (node (lf 105015240155279) (lf 119860458373196) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062970472097415308) (lf 7010609501709550452748) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906676941) (lf 990888681353740336) (lf 15906676941) (lf 15906676941))) (node (node (lf 102815008776331) (lf 13691314252) (lf 102815008776331) (lf 102815008776331)) (node (lf 93696104730989123407855654) (lf 1022421578413490188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 891790797853736974) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8121147479))) (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 1035951066443415580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015844192414) (lf 137999850012710) (lf 105015844192414) (lf 105015844192414)) (node (lf 12913153249393756454942) (lf 8117423158830949711894) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 112709673787531) (lf 3440975) (lf 112709673787531) (lf 112709673787531)) (node (lf 11611234467) (lf 112161863598126) (lf 11611234467) (lf 11611234467)) (node (lf 5973286983) (lf 6789068428839538032652) (lf 5973286983) (lf 5973286983)) (node (lf 128108608659625) (lf 972880879511109664) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 47832447049751) (lf 3473785) (lf 47832447049751) (lf 47832447049751)) (node (lf 11215841098488869093392) (lf 125358150811726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071970524325265550) (lf 8117459182130410602508) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 15906709681) (lf 972880879511273532) (lf 15906709681) (lf 15906709681))) (node (node (lf 33537051025429) (lf 14630469639) (lf 33537051025429) (lf 33537051025429)) (node (lf 9076626847213796245654) (lf 1022424877082640398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 7010456383720266088468) (lf 136904298930377) (lf 136904298930377)) (lf 8120901689))) (node (node (node (lf 1368199) (lf 3277089) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 100066161770526) (lf 56628540153895) (lf 56628540153895)) (node (lf 499745) (lf 138001057972280) (lf 499745) (lf 499745)) (node (lf 53332287299617) (lf 84668703834138) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 113810124972175) (lf 3473751) (lf 113810124972175) (lf 113810124972175)) (node (lf 90673421238059478307651596) (lf 117659958689846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107537483) (lf 6493947545257412608012) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 120952453726240) (lf 893003) (lf 893003))) (node (node (lf 7896026205551422750854) (lf 125351036682245) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466515) (lf 119861129461846) (lf 1466515) (lf 1466515)) (node (lf 14698602707) (lf 8117243010447808053262) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 990900775847329862) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85837127663781805736280076) (lf 16644104312) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665770) (lf 137998775877654) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733373595) (lf 8117315071340380995604) (lf 121510733373595) (lf 121510733373595)) (lf 1024123))) (node (node (node (lf 1384581) (lf 3522861) (lf 1384581) (lf 1384581)) (node (lf 8486285992611741450374) (lf 117658348077086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 1022438074309378108) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 8117450182627737239578) (lf 1859747) (lf 1859747))) (node (node (lf 2214731789) (lf 3375457) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 9298167921729048674362) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458639373) (lf 8117306059743079727116) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 7231979452087373643814) (lf 1859787) (lf 1859787))) (node (node (lf 14563877013) (lf 11543830572) (lf 14563877013) (lf 14563877013)) (node (lf 12684927125) (lf 126458870415456) (lf 12684927125) (lf 12684927125)) (node (lf 48934106488855) (lf 78071634067470) (lf 48934106488855) (lf 48934106488855)) (lf 9224480056518695862450)) (node (node (lf 52228882915351) (lf 11543085084) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548349) (lf 1130524463084568602) (lf 1548349) (lf 1548349)) (node (lf 51133398229021) (lf 8117459186528457113620) (lf 51133398229021) (lf 51133398229021)) (lf 1024121)))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 1138821) (lf 1138821)) (node (lf 53328528793629) (lf 119852807913500) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228309039) (lf 16845094944) (lf 4228309039) (lf 4228309039)) (node (lf 138553499295948) (lf 1044917583901622294) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 11476885643) (lf 3473729) (lf 11476885643) (lf 11476885643)) (node (lf 15637749925) (lf 117659287601196) (lf 15637749925) (lf 15637749925)) (node (lf 118211393151171) (lf 1130524467245318232) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608413863) (lf 96762392346656) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 105015105872015) (lf 125358016593996) (lf 105015105872015) (lf 105015105872015)) (node (lf 61029271347279) (lf 7969840193544191967244) (lf 61029271347279) (lf 61029271347279)) (node (lf 15906480301) (lf 8117423177522647384120) (lf 15906480301) (lf 15906480301))) (node (node (lf 120409073868939) (lf 13825531982) (lf 120409073868939) (lf 120409073868939)) (node (lf 101717107957911) (lf 972854491970469900) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 1044913185855619086) (lf 48934106603545) (lf 48934106603545)) (lf 7986667575))) (node (node (node (lf 303109) (lf 3326231) (lf 303109) (lf 303109)) (node (lf 10773096719422698307588) (lf 15301640220) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 516157) (lf 1022418282294476848) (lf 516157) (lf 516157)) (node (lf 6510338141) (lf 990874387702579222) (lf 6510338141) (lf 6510338141))) (node (node (lf 918813498284261508) (lf 3211601) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550791339) (lf 117659421818926) (lf 12550791339) (lf 12550791339)) (node (lf 7047028805) (lf 666609716033650700) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915977) (lf 891817184522125344) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 84023517546408279848181766) (lf 3391869) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879686313) (lf 1135024762163740756) (lf 11879686313) (lf 11879686313)) (node (lf 12396644407632502292552) (lf 990868890144440332) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15973843120) (lf 990895278423507004) (lf 15973843120) (lf 15973843120))) (node (node (lf 51131384569883) (lf 15033171975) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639543) (lf 1130522263255973902) (lf 8120639543) (lf 8120639543)) (node (lf 1117015867454570648) (lf 693635712783958036) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 136905775325369))) (node (node (node (lf 598021) (lf 3227941) (lf 598021) (lf 598021)) (node (lf 88859811120682653817520134) (lf 8265060166213724373022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 401441) (lf 138001058086968) (lf 401441) (lf 401441)) (node (lf 15101296856) (lf 7231916395095520575514) (lf 15101296856) (lf 15101296856))) (node (node (lf 113811198697611) (lf 3277145) (lf 113811198697611) (lf 113811198697611)) (node (lf 103915728511147) (lf 126456051843126) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698520779) (lf 693631313797922828) (lf 14698520779) (lf 14698520779)) (node (lf 811051) (lf 120952588042272) (lf 811051) (lf 811051))) (node (node (lf 3825410071) (lf 1105948) (lf 3825410071) (lf 3825410071)) (node (lf 12550824099) (lf 126458199326806) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 7010456380421731205134) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 118753564754000) (lf 2007251) (lf 2007251))) (node (node (lf 18144022454295) (lf 16912539772) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124557991190806554) (lf 1130507970141470742) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020867820175514) (lf 7969822183543728963604) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2056411))) (node (node (node (lf 1646737) (lf 3522863) (lf 1646737) (lf 1646737)) (node (lf 1384489) (lf 123155906297886) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 138001460625470) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 990876586725834778) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5436088337) (lf 3424613) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488486540) (lf 136351925076026) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849541) (lf 6936768482219049484300) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224444023323630321834) (lf 972868785286086694) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 32437673631771) (lf 11678048302) (lf 32437673631771) (lf 32437673631771)) (node (lf 1098981675520901268) (lf 136354743648356) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 103367511405016791359471638) (lf 828740403070435342) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8121131093)) (node (node (lf 34636696838159) (lf 1008908577555300380) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064438813) (lf 124805710135328) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555767837) (lf 6493947550754970746902) (lf 53332555767837) (lf 53332555767837)) (lf 3195139)))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 1138823) (lf 1138823)) (node (lf 87046200935750735069642768) (lf 138546787287068) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638576148511) (lf 1044959919126413348) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690001999) (lf 8117360108436166410262) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 24740957888523) (lf 3342661) (lf 24740957888523) (lf 24740957888523)) (node (lf 1400875) (lf 123156845821996) (lf 1400875) (lf 1400875)) (node (lf 7896134315035445444742) (lf 639588115048153100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076843046387410583718) (lf 846777889042399264) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 981897974504915022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465414) (lf 855760900383555596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 7231979464182001549372) (lf 7449731119) (lf 7449731119))) (node (node (lf 981886983952621706) (lf 1089620) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 135802102669479) (lf 1130488178395004942) (lf 135802102669479) (lf 135802102669479)) (node (lf 103971162662587912732344344) (lf 675621313334919188) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16577781975))) (node (node (node (lf 1351813) (lf 3473693) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 7527046288075924013086) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228259873) (lf 1022420481854636088) (lf 4228259873) (lf 4228259873)) (node (lf 6510338129) (lf 828746997589868570) (lf 6510338129) (lf 6510338129))) (node (node (lf 43433863553039) (lf 3342673) (lf 43433863553039) (lf 43433863553039)) (node (lf 6862972516324592599178) (lf 126455514972206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270279) (lf 675616912067182604) (lf 14564270279) (lf 14564270279)) (node (lf 15638241449) (lf 104459913379872) (lf 15638241449) (lf 15638241449))) (node (node (lf 100615985488019) (lf 3506557) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 14630469716) (lf 3959873587) (lf 3959873587)) (node (lf 12396644407632502259728) (lf 666610815545278478) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958547) (lf 972881979022901310) (lf 958547) (lf 958547))) (node (node (lf 33537319477261) (lf 15301927012) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416639129) (lf 1022418280415428628) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 855765297221861396) (lf 1794139) (lf 1794139)) (lf 136904835801273))) (node (node (node (lf 79791760605869320014184452) (lf 3227943) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 100617059377319) (lf 113260301500446) (lf 100617059377319) (lf 100617059377319)) (node (lf 97322144410151951708749891) (lf 1022424880169648188) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1843416) (lf 828747000140202010) (lf 1843416) (lf 1843416))) (node (node (lf 7600842263877932630150) (lf 3440987) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915460059277) (lf 112162668904506) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 828739301008474124) (lf 13893197963) (lf 13893197963)) (node (lf 1941731) (lf 8117360116132747804708) (lf 1941731) (lf 1941731))) (node (node (lf 5972893717) (lf 10604306462) (lf 5972893717) (lf 5972893717)) (node (lf 12416606357) (lf 9298167939321234718810) (lf 12416606357) (lf 12416606357)) (node (lf 51132995510293) (lf 792711602964267022) (lf 51132995510293) (lf 51132995510293)) (lf 2023635)) (node (node (lf 18144022421519) (lf 783720896249823260) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399583387) (lf 137998776270870) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555817045) (lf 846758099175309332) (lf 53332555817045) (lf 53332555817045)) (lf 139104664395965))) (node (node (node (lf 7379454317793767374980) (lf 3522871) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7046766631) (lf 136350046027806) (lf 7046766631) (lf 7046766631)) (node (lf 125907840344261) (lf 138001460740158) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705812644037) (lf 90166262005792) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11879456909) (lf 3408231) (lf 11879456909) (lf 11879456909)) (node (lf 25841409253391) (lf 1008918473160163404) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 6936804511016068513804) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 8117396151526836600880) (lf 8389501005) (lf 8389501005))) (node (node (lf 50031738724379) (lf 12483338298) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 138555109113976) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 7305766415188206534670) (lf 135804250415303) (lf 135804250415303)) (lf 16980582645)) (node (node (lf 86441664369572614550798358) (lf 112155823800348) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107757) (lf 124807186710560) (lf 8389107757) (lf 8389107757)) (node (lf 68725718556749) (lf 7231817313704694988822) (lf 68725718556749) (lf 68725718556749)) (lf 3326211))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 105014031999119) (lf 1135019264605519900) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100906021037) (lf 138001997414432) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103322218715) (lf 846759197344530454) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 9597722763) (lf 3440955) (lf 9597722763) (lf 9597722763)) (node (lf 7046897705) (lf 8264979109117012951084) (lf 7046897705) (lf 7046897705)) (node (lf 1026932878649892996) (lf 1130522266879852612) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074083391570215076) (lf 972868784883023904) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812127763) (lf 3342697) (lf 1812127763) (lf 1812127763)) (node (lf 97318524510351) (lf 117661435084876) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062962225558880396) (lf 8117396131735627300876) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941709) (lf 8117450194722365145136) (lf 1941709) (lf 1941709))) (node (node (lf 85232590957989897410068490) (lf 1026932871938015237) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307680295) (lf 792710506875322380) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108004270019068054) (lf 882783597659455502) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2007269))) (node (node (node (lf 1597579) (lf 3227925) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 1135026961187029020) (lf 11476983971) (lf 11476983971)) (node (lf 105015911243935) (lf 1130507971215212582) (lf 105015911243935) (lf 105015911243935)) (node (lf 52232909873183) (lf 7010609507207108591638) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959808043) (lf 9297978763947629002798) (lf 3959808043) (lf 3959808043)) (node (lf 1646665) (lf 666609712812425228) (lf 1646665) (lf 1646665)) (node (lf 13282196222757233557544) (lf 101161378447392) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10182981046451145187332) (lf 3408249) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 3288719405) (lf 9298140911126400680014) (lf 3288719405) (lf 3288719405)) (node (lf 1071970524325265550) (lf 7305793435686459179020) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911023) (lf 8117450201319434911804) (lf 16040911023) (lf 16040911023))) (node (node (lf 33537319477275) (lf 1026940568519524357) (lf 33537319477275) (lf 33537319477275)) (node (lf 7010591510958326464662) (lf 1130504671069667342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 6493947549655459119124) (lf 123709622509721) (lf 123709622509721)) (lf 8121147481))) (node (node (node (lf 581639) (lf 3178785) (lf 581639) (lf 581639)) (node (lf 15369347237) (lf 95668115193886) (lf 15369347237) (lf 15369347237)) (node (lf 499769) (lf 1022425979412856888) (lf 499769) (lf 499769)) (node (lf 6510321745) (lf 84667764310042) (lf 6510321745) (lf 6510321745))) (node (node (lf 87420906365067) (lf 3359063) (lf 87420906365067) (lf 87420906365067)) (node (lf 33538124849165) (lf 113261912113206) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 675616916227932172) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 990900775847247904) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7895918115861830975622) (lf 94567060045852) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499315) (lf 1135043453861691476) (lf 1499315) (lf 1499315)) (node (lf 6107619411) (lf 6789077437138304417806) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 891820483728162884) (lf 811091) (lf 811091))) (node (node (lf 51131384569877) (lf 16643981317) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622809) (lf 1130524462681915412) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825607806998102042) (lf 7231862348601457147924) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1121531562716496056))) (node (node (node (lf 1646727) (lf 3440941) (lf 1646727) (lf 1646727)) (node (lf 127005875298467) (lf 10603888670) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161600707) (lf 1022435875286089788) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 855768596964950042) (lf 1876195) (lf 1876195))) (node (node (lf 2214731791) (lf 3244383) (lf 2214731791) (lf 2214731791)) (node (lf 130304007577741) (lf 8265123232001670463546) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140421) (lf 972854491231813644) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056431) (lf 7010591501604692099110) (lf 2056431) (lf 2056431))) (node (node (lf 12416393367) (lf 11543085061) (lf 12416393367) (lf 12416393367)) (node (lf 12416491669) (lf 138553095848026) (lf 12416491669) (lf 12416491669)) (node (lf 102762974726248130400518164) (lf 78070694543374) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1859795)) (node (node (lf 52231030448159) (lf 981879282806915100) (lf 52231030448159) (lf 52231030448159)) (node (lf 9224227824150619963546) (lf 1130507970409906202) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605909) (lf 8117423157731438084116) (lf 68725718605909) (lf 68725718605909)) (lf 1139548160517701820)))) (node (node (node (node (lf 548875) (lf 3227913) (lf 548875) (lf 548875)) (node (lf 104464276177038) (lf 1008919572671741980) (lf 104464276177038) (lf 104464276177038)) (node (lf 4228341815) (lf 138003205521440) (lf 4228341815) (lf 4228341815)) (node (lf 138553499295962) (lf 972859988789952534) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 10403045515) (lf 3350935) (lf 10403045515) (lf 10403045515)) (node (lf 15637749927) (lf 113261241024556) (lf 15637749927) (lf 15637749927)) (node (lf 118210990497987) (lf 124809065988176) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563297027211302) (lf 828759092217905184) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013707411) (lf 3457387) (lf 12013707411) (lf 12013707411)) (node (lf 131404458762415) (lf 8486511192379956658252) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 7231970430594467725324) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 7010609525898806263864) (lf 15906676909) (lf 15906676909))) (node (node (lf 120407194820747) (lf 963883579015348302) (lf 120407194820747) (lf 120407194820747)) (node (lf 93696104730989123407855638) (lf 1130507969470382092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 990869989521752078) (lf 1777753) (lf 1777753)) (lf 8121147447))) (node (node (node (lf 7158066364012550996100) (lf 3227927) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1135030259721961500) (lf 1351717) (lf 1351717)) (node (lf 105015844126878) (lf 1022435873809694758) (lf 105015844126878) (lf 105015844126878)) (node (lf 12913153249393488019486) (lf 855766398881218582) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 112711552835723) (lf 3457359) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550774955) (lf 113261375242286) (lf 12550774955) (lf 12550774955)) (node (lf 7047028807) (lf 6936642381429482881036) (lf 7047028807) (lf 7047028807)) (node (lf 16712016103) (lf 990895278289027104) (lf 16712016103) (lf 16712016103))) (node (node (lf 84022336846697872777953286) (lf 3187075) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702701) (lf 126457662455886) (lf 11879702701) (lf 11879702701)) (node (lf 44535523156041) (lf 990868890010124300) (lf 44535523156041) (lf 44535523156041)) (node (lf 15973843176) (lf 990895278289190972) (lf 15973843176) (lf 15973843176))) (node (node (lf 51129237069845) (lf 14630838362) (lf 51129237069845) (lf 51129237069845)) (node (lf 9076653869361651826838) (lf 1130511268139532302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930329) (lf 7305604288900155785236) (lf 136904298930329) (lf 136904298930329)) (lf 113643491687329514818043960))) (node (node (node (lf 1630343) (lf 3326241) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 7527109338470707314718) (lf 56628540203047) (lf 56628540203047)) (node (lf 3825606689) (lf 972878681226281016) (lf 3825606689) (lf 3825606689)) (node (lf 6510288929) (lf 8117315074638915878938) (lf 6510288929) (lf 6510288929))) (node (node (lf 113811198713999) (lf 3490135) (lf 113811198713999) (lf 113811198713999)) (node (lf 90673421238057828838834188) (lf 119858981978166) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107553867) (lf 6789095450437302304780) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 6308888608) (lf 892971) (lf 892971))) (node (node (lf 1253401) (lf 125353251864604) (lf 1253401) (lf 1253401)) (node (lf 12550856883) (lf 8486511197877514797142) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 675618015739559950) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 972886377472131142) (lf 2023669) (lf 2023669))) (node (node (lf 85837127663780156267462668) (lf 16912449541) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665754) (lf 1022420479572934678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 7231916391796985692180) (lf 120410684874907) (lf 120410684874907)) (lf 1007707))) (node (node (node (lf 1646725) (lf 3359023) (lf 1646725) (lf 1646725)) (node (lf 8486322021408760414342) (lf 8265123216608507674654) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412128323) (lf 1130524465366270012) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876069) (lf 8117459189826991996954) (lf 1876069) (lf 1876069))) (node (node (lf 3288473613) (lf 3473761) (lf 3288473613) (lf 3288473613)) (node (lf 130304812884109) (lf 123157785346106) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 6494001588452941152268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859755) (lf 855775194974240806) (lf 1859755) (lf 1859755))) (node (node (lf 14564139161) (lf 1135002772669693998) (lf 14564139161) (lf 14564139161)) (node (lf 16443220133) (lf 136354475212896) (lf 16443220133) (lf 16443220133)) (node (lf 52232641372183) (lf 1044913185855111182) (lf 52232641372183) (lf 52232641372183)) (lf 2007157)) (node (node (lf 34636696870927) (lf 11677319196) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094124077) (lf 124804905287706) (lf 4094124077) (lf 4094124077)) (node (lf 68725718605853) (lf 990873288056635412) (lf 68725718605853) (lf 68725718605853)) (lf 1024097)))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (node (lf 6509830175) (lf 123151745450012) (lf 6509830175) (lf 6509830175)) (node (lf 4228309023) (lf 127558583386144) (lf 4228309023) (lf 4228309023)) (node (lf 53332690034775) (lf 7305658333195195957270) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 13624369291) (lf 3522881) (lf 13624369291) (lf 13624369291)) (node (lf 12416589993) (lf 119858310889516) (lf 12416589993) (lf 12416589993)) (node (lf 127007486173379) (lf 124809334472796) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394310) (lf 972874282441244704) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 131403384938639) (lf 126457528238156) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232238784527) (lf 8117414146134136815628) (lf 52232238784527) (lf 52232238784527)) (node (lf 1957999) (lf 855785090578890808) (lf 1957999) (lf 1957999))) (node (node (lf 837756402512576650) (lf 119852807913477) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015777091751) (lf 1130524462145044492) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 675621310113693716) (lf 66526963769431) (lf 66526963769431)) (lf 16712130791))) (node (node (node (lf 565253) (lf 3162395) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 15435874332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228325425) (lf 1130504673351368752) (lf 4228325425) (lf 4228325425)) (node (lf 53332690018385) (lf 1044917583902130198) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 918828891447050372) (lf 3244369) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745452171) (lf 119858445107246) (lf 11745452171) (lf 11745452171)) (node (lf 5973352521) (lf 8117234002149041668108) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915945) (lf 104458973855776) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 84023517546408279781031942) (lf 3416479) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879686289) (lf 14362001492) (lf 11879686289) (lf 11879686289)) (node (lf 101553310987325458780586000) (lf 5682263785514463297550) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15973810352) (lf 882809986878046270) (lf 15973810352) (lf 15973810352))) (node (node (lf 18143888187405) (lf 15033491552) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639529) (lf 137998239514638) (lf 8120639529) (lf 8120639529)) (node (lf 1117012018962432152) (lf 792714901499150356) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 136905641238745))) (node (node (node (lf 598033) (lf 3309861) (lf 598033) (lf 598033)) (node (lf 88859811120685952419553286) (lf 8486421095098641645598) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 11806195463340117327904) (lf 1044959920468590648) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 15101296856) (lf 8117360110635189665818) (lf 15101296856) (lf 15101296856))) (node (node (lf 113811198828687) (lf 3293529) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318390292621) (lf 136351656640566) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 8117261023746805940236) (lf 13758980235) (lf 13758980235)) (node (lf 614443) (lf 127550328913952) (lf 614443) (lf 614443))) (node (node (lf 5972893719) (lf 1008893187010068510) (lf 5972893719) (lf 5972893719)) (node (lf 12550824083) (lf 9298276023513268551766) (lf 12550824083) (lf 12550824083)) (node (lf 981902380672499858) (lf 7231817309306648477710) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007219) (lf 120952588042320) (lf 2007219) (lf 2007219))) (node (node (lf 18144022454287) (lf 1008893184392282140) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559979) (lf 1022424877619511318) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224362949183415074970) (lf 8117396136133673811988) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2056379))) (node (node (node (lf 1384601) (lf 3309873) (lf 1384601) (lf 1384601)) (node (lf 2751782949) (lf 9298185920734395400222) (lf 2751782949) (lf 2751782949)) (node (lf 55531042086981) (lf 1130522266477199422) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 747687700647411744) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5436219409) (lf 3457381) (lf 5436219409) (lf 5436219409)) (node (lf 8707709974640019669132) (lf 138550948364346) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 7010555458514021908492) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501029) (lf 990883183795601446) (lf 8389501029) (lf 8389501029))) (node (node (lf 50029859676187) (lf 927841587856785462) (lf 50029859676187) (lf 50029859676187)) (node (lf 1098979476094877844) (lf 138553766936676) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 103367511432038389123694614) (lf 7010609502809062080526) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8389566565)) (node (node (lf 52228882882575) (lf 1135009369000722460) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860077) (lf 124806381305888) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057741) (lf 6789095455934860443670) (lf 68725987057741) (lf 68725987057741)) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 688156) (lf 1335331) (lf 1335331)) (node (lf 34638576082975) (lf 1022418281623388198) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332690001951) (lf 792716004097916950) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 24740957921293) (lf 3227975) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154485291) (lf 125355869110316) (lf 3154485291) (lf 3154485291)) (node (lf 8486430125394151096454) (lf 7010402336126691033100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 855785088431357984) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651726) (lf 1135020364117213262) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644899552838074382) (lf 7969849200743446724620) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958119) (lf 855787288662622268) (lf 1958119) (lf 1958119))) (node (node (lf 981886983751221386) (lf 1106004) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015642841239) (lf 124804099473422) (lf 105015642841239) (lf 105015642841239)) (node (lf 103972048137830297584074776) (lf 8117243013746342936596) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 16577781943))) (node (node (node (lf 1613957) (lf 3490077) (lf 1613957) (lf 1613957)) (node (lf 15369281699) (lf 94568603549726) (lf 15369281699) (lf 15369281699)) (node (lf 516145) (lf 1130506872911527992) (lf 516145) (lf 516145)) (node (lf 53332689952801) (lf 846761396367786010) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 43433863667727) (lf 3375445) (lf 43433863667727) (lf 43433863667727)) (node (lf 1417261) (lf 136351119769646) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 7010438364923710062604) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 1044939574134423584) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 118208171532435) (lf 3539325) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691405347) (lf 1135030259721961556) (lf 3691405347) (lf 3691405347)) (node (lf 12396644407632368042000) (lf 8117234003248553295886) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958515) (lf 104459913527358) (lf 958515) (lf 958515))) (node (node (lf 51129505521677) (lf 1135033558995271782) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622839) (lf 1022420479438716948) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961290) (lf 81369229426708) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1121531563521933528))) (node (node (node (lf 1106053) (lf 3260711) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 963857187447930910) (lf 127005338443943) (lf 127005338443943)) (node (lf 13356277955) (lf 1022425979681292348) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 7010609509406131847194) (lf 827491) (lf 827491))) (node (node (lf 7600842271574581174406) (lf 3473755) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103915728511141) (lf 113262180548666) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 846753699786391564) (lf 14698504387) (lf 14698504387)) (node (lf 2056429) (lf 8117396144929766834212) (lf 2056429) (lf 2056429))) (node (node (lf 3825475609) (lf 837764092583575557) (lf 3825475609) (lf 3825475609)) (node (lf 12685041829) (lf 123159932829786) (lf 12685041829) (lf 12685041829)) (node (lf 102762974726248130400632900) (lf 828740400520101902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023603)) (node (node (lf 34636831121431) (lf 837764092583575580) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015911276699) (lf 1044959918186889238) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555817037) (lf 8117414150532183326740) (lf 53332555817037) (lf 53332555817037)) (lf 139104127525053))) (node (node (node (lf 1138699) (lf 3227961) (lf 1138699) (lf 1138699)) (node (lf 3288670245) (lf 138549069316126) (lf 3288670245) (lf 3288670245)) (node (lf 918844288368394372) (lf 1044959920871243838) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108474179749) (lf 1044925280483049504) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 96766755192972) (lf 3457383) (lf 96766755192972) (lf 96766755192972)) (node (lf 91277957943850287122169894) (lf 1117004865827668044) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 7010591487311040937996) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389500973) (lf 828759094768107568) (lf 8389500973) (lf 8389500973))) (node (node (lf 32437673615379) (lf 12482723847) (lf 32437673615379) (lf 32437673615379)) (node (lf 31339772796967) (lf 1130481581190922252) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 855761999895183374) (lf 119311441649815) (lf 119311441649815)) (lf 16712114405)) (node (node (lf 86441664369572614550798350) (lf 981896874993221660) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389107741) (lf 138001326243872) (lf 8389107741) (lf 8389107741)) (node (lf 51132995575837) (lf 8117261029244364079126) (lf 51132995575837) (lf 51132995575837)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 87421510402190) (lf 13690830876) (lf 87421510402190) (lf 87421510402190)) (node (lf 16980091053) (lf 15234367520) (lf 16980091053) (lf 16980091053)) (node (lf 139103053766861) (lf 855766396733489174) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 10403029131) (lf 3473723) (lf 10403029131) (lf 10403029131)) (node (lf 11342766245) (lf 9297996777246626889772) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 138001997496390) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 990883183660941344) (lf 1892455) (lf 1892455))) (node (node (lf 3422740499) (lf 3359083) (lf 3422740499) (lf 3422740499)) (node (lf 105015240155303) (lf 8265123241897275113548) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062970472097464460) (lf 828739303558807564) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941677) (lf 990888681219424304) (lf 1941677) (lf 1941677))) (node (node (lf 102815008776339) (lf 13690830853) (lf 102815008776339) (lf 102815008776339)) (node (lf 30239992635415) (lf 1022418279878557708) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 882783598598979598) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2023543))) (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 14630469660) (lf 12013854883) (lf 12013854883)) (node (lf 105015642808479) (lf 1022424878693253158) (lf 105015642808479) (lf 105015642808479)) (node (lf 52232641437727) (lf 8117414151631694954518) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 81000834017453136398098436) (lf 3490125) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3959775243) (lf 100067235512366) (lf 3959775243) (lf 3959775243)) (node (lf 4899528773) (lf 6051198665889813790732) (lf 4899528773) (lf 4899528773)) (node (lf 15638257893) (lf 855787287454646304) (lf 15638257893) (lf 15638257893))) (node (node (lf 83572884127876) (lf 3424633) (lf 83572884127876) (lf 83572884127876)) (node (lf 3288703017) (lf 119860592590926) (lf 3288703017) (lf 3288703017)) (node (lf 130855776895118) (lf 8117450174931155845132) (lf 130855776895118) (lf 130855776895118)) (node (lf 16040714415) (lf 8117459208518689669180) (lf 16040714415) (lf 16040714415))) (node (node (lf 51129505521691) (lf 14630469637) (lf 51129505521691) (lf 51129505521691)) (node (lf 9076653869361651925158) (lf 1130506870092955662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043081) (lf 6789095454835348815892) (lf 136903762043081) (lf 136903762043081)) (lf 8121032793))) (node (node (node (lf 1171591) (lf 3211553) (lf 1171591) (lf 1171591)) (node (lf 8412490009117514285188) (lf 7527091324072197799966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094042145) (lf 1130512370469748792) (lf 4094042145) (lf 4094042145)) (node (lf 6510321697) (lf 972862187813208090) (lf 6510321697) (lf 6510321697))) (node (node (lf 96216999387275) (lf 3408215) (lf 96216999387275) (lf 96216999387275)) (node (lf 90671650296583557193433100) (lf 12214501430) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5302231115) (lf 8559964867118130970636) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 108857959956512) (lf 909421) (lf 909421))) (node (node (lf 7896026202252887867526) (lf 5637373957) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1532083) (lf 16643981396) (lf 1532083) (lf 1532083)) (node (lf 6107586627) (lf 6936651389728249266190) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 891820484667686980) (lf 811059) (lf 811059))) (node (node (lf 51131384569869) (lf 16644087928) (lf 51131384569869) (lf 51131384569869)) (node (lf 1116994424628641944) (lf 1044959918052671508) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 121510733439179) (lf 8117306064141126238228) (lf 121510733439179) (lf 121510733439179)) (lf 1121530463204868280))) (node (node (node (lf 1187973) (lf 3457325) (lf 1187973) (lf 1187973)) (node (lf 127005875364007) (lf 9150548917749667250206) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161633475) (lf 1130522266342981692) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 8117423161029972967450) (lf 1892579) (lf 1892579))) (node (node (lf 3288473615) (lf 3318163) (lf 3288473615) (lf 3288473615)) (node (lf 103915460010125) (lf 119859250413626) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 990868890009731084) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 7231970444888118886438) (lf 1958091) (lf 1958091))) (node (node (lf 14563877015) (lf 11543814188) (lf 14563877015) (lf 14563877015)) (node (lf 16443187365) (lf 8486529217773582450784) (lf 16443187365) (lf 16443187365)) (node (lf 1761367) (lf 972855590743441422) (lf 1761367) (lf 1761367)) (lf 1859763)) (node (node (lf 17044242358287) (lf 1008900880973791260) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224218816401005428890) (lf 137999044706330) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 51133398294557) (lf 855765299369590804) (lf 51133398294557) (lf 51133398294557)) (lf 9335178535360133824700)))) (node (node (node (node (lf 286739) (lf 3260681) (lf 286739) (lf 286739)) (node (lf 855771350710796430) (lf 1135020364117164060) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228341807) (lf 138003473989664) (lf 4228341807) (lf 4228341807)) (node (lf 1135030266232520908) (lf 990874387567869974) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 11476787339) (lf 3375425) (lf 11476787339) (lf 11476787339)) (node (lf 11879653541) (lf 11543412780) (lf 11879653541) (lf 11879653541)) (node (lf 118211393167559) (lf 138003205521488) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777095) (lf 846773490995822624) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161191059) (lf 3506539) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221903) (lf 9298167931624653324364) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232238784583) (lf 7305757406889440149516) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484301) (lf 8117414170323392626744) (lf 16980484301) (lf 16980484301))) (node (node (lf 120409073901723) (lf 1135020364855738446) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091763) (lf 1022424876948422668) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348821) (lf 972855591146553358) (lf 53332287348821) (lf 53332287348821)) (lf 7986798679))) (node (node (node (lf 106501) (lf 3277079) (lf 106501) (lf 106501)) (node (lf 55528357404707) (lf 15033171996) (lf 55528357404707) (lf 55528357404707)) (node (lf 105015575691422) (lf 124805710594086) (lf 105015575691422) (lf 105015575691422)) (node (lf 1843297) (lf 8560145016600784257046) (lf 1843297) (lf 1843297))) (node (node (lf 112711552868493) (lf 3490127) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234443) (lf 11677630510) (lf 11611234443) (lf 11611234443)) (node (lf 5436416069) (lf 7010429357724455305228) (lf 5436416069) (lf 5436416069)) (node (lf 15638257865) (lf 103360401735712) (lf 15638257865) (lf 15638257865))) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702697) (lf 136353267253326) (lf 11879702697) (lf 11879702697)) (node (lf 53331750412365) (lf 8117540246923703418892) (lf 53331750412365) (lf 53331750412365)) (node (lf 130857723297968) (lf 103360401899580) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 33537051025421) (lf 15033171973) (lf 33537051025421) (lf 33537051025421)) (node (lf 9076653868811560468630) (lf 137998239399950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 693635711844433940) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775456473))) (node (node (node (lf 204805) (lf 3178789) (lf 204805) (lf 204805)) (node (lf 88858040197222780681601030) (lf 8264979101420431556638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 466993) (lf 1130524465097834552) (lf 466993) (lf 466993)) (node (lf 6510223393) (lf 6789194537325686030362) (lf 6510223393) (lf 6510223393))) (node (node (lf 96217938911371) (lf 3178841) (lf 96217938911371) (lf 96217938911371)) (node (lf 90673421238059478307602444) (lf 123157516910646) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893214411) (lf 6936669403027247153164) (lf 13893214411) (lf 13893214411)) (node (lf 909355) (lf 990910671452045344) (lf 909355) (lf 909355))) (node (node (lf 1677910037) (lf 229381) (lf 1677910037) (lf 1677910037)) (node (lf 12282388643) (lf 123159664394326) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 8559964868217642598414) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 990900775981645894) (lf 2056437) (lf 2056437))) (node (node (lf 85837127663781805736230924) (lf 16912523388) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550600218) (lf 1130506870629826582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020867820241098) (lf 8117360107336654782484) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1007675))) (node (node (node (lf 1253521) (lf 3408175) (lf 1253521) (lf 1253521)) (node (lf 8486322024707362447494) (lf 119857371365406) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 55530505150531) (lf 1044959920737026108) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139018789) (lf 990876586591518746) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435957261) (lf 3514795) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 125356808634426) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 8117315066942334484492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056395) (lf 8117450189224807006246) (lf 2056395) (lf 2056395))) (node (node (lf 972878684850667668) (lf 11677319173) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 846777896962130068) (lf 138553498501216) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 103367511432038939215151174) (lf 7969786151448175050766) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8389599349)) (node (node (lf 52228882915343) (lf 1008906378532012060) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094124061) (lf 137999044821018) (lf 4094124061) (lf 4094124061)) (node (lf 53332555767885) (lf 990873288190951444) (lf 53332555767885) (lf 53332555767885)) (lf 991329)))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1335429) (lf 1335429)) (node (lf 2214830105) (lf 126450682986524) (lf 2214830105) (lf 2214830105)) (node (lf 4228243487) (lf 1022408385884373028) (lf 4228243487) (lf 4228243487)) (node (lf 53332690034767) (lf 8117315072439892623382) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637815465) (lf 8486511174787770613804) (lf 15637815465) (lf 15637815465)) (node (lf 127008023044291) (lf 138003474006108) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 990888681219162144) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013756563) (lf 3359091) (lf 12013756563) (lf 12013756563)) (node (lf 131404458745999) (lf 136353133035596) (lf 131404458745999) (lf 131404458745999)) (node (lf 43435743043599) (lf 846753702068322316) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927759) (lf 8560145035292481929272) (lf 7449927759) (lf 7449927759))) (node (node (lf 981871590588432522) (lf 138547525812308) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015777091735) (lf 1044959917515800588) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 6789077440436839301140) (lf 66526963769429) (lf 66526963769429)) (lf 16712130775))) (node (node (node (lf 1155205) (lf 3375389) (lf 1155205) (lf 1155205)) (node (lf 10773348921001831055364) (lf 16643981340) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4228325409) (lf 1022420481317765168) (lf 4228325409) (lf 4228325409)) (node (lf 6510338137) (lf 738675003700281370) (lf 6510338137) (lf 6510338137))) (node (node (lf 918828891648401540) (lf 3260753) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550758563) (lf 123156980039726) (lf 12550758563) (lf 12550758563)) (node (lf 7047094345) (lf 666609716973174796) (lf 7047094345) (lf 7047094345)) (node (lf 16712016101) (lf 972881979022753824) (lf 16712016101) (lf 16712016101))) (node (node (lf 100615985504407) (lf 3441021) (lf 100615985504407) (lf 100615985504407)) (node (lf 797232803100295312) (lf 1008926169741606996) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396576851988690042896) (lf 666610812324053006) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15839592624) (lf 891817185193279550) (lf 15839592624) (lf 15839592624))) (node (node (lf 33537319477269) (lf 15301640197) (lf 33537319477269) (lf 33537319477269)) (node (lf 11511308765289750265880) (lf 1044959917650018318) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9150593986187843141784) (lf 828743699054985236) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 136905641238713))) (node (node (node (lf 598041) (lf 3162407) (lf 598041) (lf 598041)) (node (lf 88859811120685952352403462) (lf 9298077834343338311710) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1597507) (lf 1022421581634715708) (lf 1597507) (lf 1597507)) (node (lf 15101296856) (lf 792718203121172506) (lf 15101296856) (lf 15101296856))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915460059301) (lf 138550679928886) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198019) (lf 693631314737446924) (lf 13893198019) (lf 13893198019)) (node (lf 109412288176133264657432618) (lf 7010510435711887654948) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214797333) (lf 1134993976576671774) (lf 2214797333) (lf 2214797333)) (node (lf 12685090995) (lf 136353804124246) (lf 12685090995) (lf 12685090995)) (node (lf 51133264076869) (lf 8117261024846317568014) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056439) (lf 990910671586295896) (lf 2056439) (lf 2056439))) (node (node (lf 34636831121435) (lf 1134993975837704220) (lf 34636831121435) (lf 34636831121435)) (node (lf 105016045559963) (lf 1130512368188047382) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126020317460381850) (lf 828743701605318676) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2072701))) (node (node (node (lf 1646745) (lf 3408183) (lf 1646745) (lf 1646745)) (node (lf 3288670247) (lf 125354929586206) (lf 3288670247) (lf 3288670247)) (node (lf 97926090784102505085681668) (lf 1130524465500487742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132933) (lf 855774093314916384) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9731956877) (lf 3506533) (lf 9731956877) (lf 9731956877)) (node (lf 1433647) (lf 113263388508236) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 7231916387398939181068) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 6936804530807277813808) (lf 7315693645) (lf 7315693645))) (node (node (lf 32437539397651) (lf 12214902838) (lf 32437539397651) (lf 32437539397651)) (node (lf 1098981675118133396) (lf 136354877866086) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 119311441748167) (lf 8117414147233648443406) (lf 119311441748167) (lf 119311441748167)) (lf 8389566549)) (node (node (lf 52231030431767) (lf 12482723868) (lf 52231030431767) (lf 52231030431767)) (node (lf 68723570860061) (lf 124806918242336) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555702301) (lf 6936669408524805292054) (lf 53332555702301) (lf 53332555702301)) (lf 3260675)))) (node (node (node (node (lf 1597575) (lf 3260687) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 1008923970718318620) (lf 2617548835) (lf 2617548835)) (node (lf 34638307647519) (lf 1022420480646676518) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332689936415) (lf 7010591492808599076886) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 42334217707533) (lf 3260743) (lf 42334217707533) (lf 42334217707533)) (node (lf 3020251171) (lf 126455380754476) (lf 3020251171) (lf 3020251171)) (node (lf 8486466154191170060422) (lf 639588118269378572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 891813885987192864) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509587) (lf 3506547) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781505959783715618958) (lf 13825114190) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 8117423153333391573004) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958095) (lf 7969849227131725791292) (lf 1958095) (lf 1958095))) (node (node (lf 8043618172539877081226) (lf 1135024762902249558) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015642742935) (lf 137998239006734) (lf 105015642742935) (lf 105015642742935)) (node (lf 103972048137830297449857048) (lf 675621314274443284) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 16577650871))) (node (node (node (lf 122887) (lf 3522845) (lf 122887) (lf 122887)) (node (lf 11611218085) (lf 7527055295275178770462) (lf 11611218085) (lf 11611218085)) (node (lf 516129) (lf 1022421581366280248) (lf 516129) (lf 516129)) (node (lf 6510338081) (lf 855768595756744730) (lf 6510338081) (lf 6510338081))) (node (node (lf 81604190059559036492267526) (lf 3424597) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 24741897609229) (lf 138550143057966) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270277) (lf 7231799293808627335180) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899561) (lf 107757508788256) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 118209782145171) (lf 3383707) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405331) (lf 15033172052) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 666610816484802574) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 972881979425620030) (lf 974947) (lf 974947))) (node (node (lf 51131384602653) (lf 15435874309) (lf 51131384602653) (lf 51131384602653)) (node (lf 136901614297257) (lf 1022421578950361108) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357961242) (lf 972858889278324756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1121531563521933496))) (node (node (node (lf 1187975) (lf 3309863) (lf 1187975) (lf 1187975)) (node (lf 127005875314855) (lf 1008893184392724510) (lf 127005875314855) (lf 127005875314855)) (node (lf 13624713411) (lf 1130512370738184252) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 8117414153830718210074) (lf 843875) (lf 843875))) (node (node (lf 7600842271574514024582) (lf 3490139) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318390243469) (lf 12482936890) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 855760899175350284) (lf 14698504331) (lf 14698504331)) (node (lf 1941707) (lf 8117414159328276348964) (lf 1941707) (lf 1941707))) (node (node (lf 5972959257) (lf 918828890909671468) (lf 5972959257) (lf 5972959257)) (node (lf 12685090981) (lf 125358956118106) (lf 12685090981) (lf 12685090981)) (node (lf 102762089264516544363790356) (lf 846754799298019342) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2056419)) (node (node (lf 52229017165847) (lf 918828887084204060) (lf 52229017165847) (lf 52229017165847)) (node (lf 105015911211163) (lf 137999044313114) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057755) (lf 846758100114833428) (lf 68725987057755) (lf 68725987057755)) (lf 1139548161054703836))) (node (node (node (lf 1006739467) (lf 3277113) (lf 1006739467) (lf 1006739467)) (node (lf 3825541157) (lf 95669054717996) (lf 3825541157) (lf 3825541157)) (node (lf 8412634141899923931268) (lf 1130512371275055172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 792724797103849504) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1204243) (lf 3506535) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122169870) (lf 1135019264605585484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629901) (lf 7231952416195958210572) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 8117414165925346115632) (lf 7315497005) (lf 7315497005))) (node (node (lf 32437673615371) (lf 12483354682) (lf 32437673615371) (lf 32437673615371)) (node (lf 34638441930791) (lf 1022399588180606988) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415255) (lf 8117423154432903200782) (lf 135804250415255) (lf 135804250415255)) (lf 2040053)) (node (node (lf 87421577519247) (lf 1008918473160097820) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570745373) (lf 124807320944672) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718556701) (lf 693636812295585814) (lf 68725718556701) (lf 68725718556701)) (lf 3449251))))) (node (node (node (node (node (lf 155659) (lf 3178761) (lf 155659) (lf 155659)) (node (lf 104464276209814) (lf 113255335444508) (lf 104464276209814) (lf 104464276209814)) (node (lf 138551150198956) (lf 16844980256) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103322218701) (lf 882787994900365334) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 11476770955) (lf 3506491) (lf 11476770955) (lf 11476770955)) (node (lf 11879653543) (lf 102266124582956) (lf 11879653543) (lf 11879653543)) (node (lf 56630687948871) (lf 1130522267014070342) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 91265773649952) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10134659219) (lf 3391851) (lf 10134659219) (lf 10134659219)) (node (lf 97318524477583) (lf 9298140910026889052236) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 8560117989505461846028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 972874282844225584) (lf 16980484325) (lf 16980484325))) (node (node (lf 120407194820755) (lf 13691297868) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638307581975) (lf 1022420478901846028) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270018969750) (lf 8117459183229922230286) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 8121147495))) (node (node (node (lf 1597587) (lf 3162391) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 1026943867054456860) (lf 12013887651) (lf 12013887651)) (node (lf 105015844192430) (lf 1130512369261789222) (lf 105015844192430) (lf 105015844192430)) (node (lf 12913153249393756520478) (lf 846759199626461206) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 95117487743115) (lf 3539277) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745468587) (lf 102266258800686) (lf 11745468587) (lf 11745468587)) (node (lf 5436416071) (lf 6493920523659648335884) (lf 5436416071) (lf 5436416071)) (node (lf 136904835916005) (lf 103359462211616) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (node (lf 3288702993) (lf 123159127523406) (lf 3288702993) (lf 3288702993)) (node (lf 130855776862350) (lf 882782499087351820) (lf 130855776862350) (lf 130855776862350)) (node (lf 16040927409) (lf 891816086621175868) (lf 16040927409) (lf 16040927409))) (node (node (lf 15944730714125) (lf 14630821978) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651925142) (lf 1130507969604599822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043033) (lf 6936669407425293664276) (lf 136903762043033) (lf 136903762043033)) (lf 8121032761))) (node (node (node (lf 1237127) (lf 3244321) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 9297978755151535980574) (lf 1368103) (lf 1368103)) (node (lf 499761) (lf 124806918438968) (lf 499761) (lf 499761)) (node (lf 6510288977) (lf 990876586591125530) (lf 6510288977) (lf 6510288977))) (node (node (lf 96217938927759) (lf 3424599) (lf 96217938927759) (lf 96217938927759)) (node (lf 90673421238059478307651620) (lf 8265105215404137693238) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996995) (lf 693631310576697356) (lf 5167996995) (lf 5167996995)) (node (lf 893027) (lf 118753162035232) (lf 893027) (lf 893027))) (node (node (lf 7896026205551489900678) (lf 119852807454725) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466531) (lf 16912449620) (lf 1466531) (lf 1466531)) (node (lf 6107586579) (lf 7010438366023221690382) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 107758448410692) (lf 679987) (lf 679987))) (node (node (lf 85837127663781805736280084) (lf 16643981319) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 124804636344342) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 6494001592850987663380) (lf 121510733439131) (lf 121510733439131)) (lf 2056315))) (node (node (node (lf 1253509) (lf 3506477) (lf 1253509) (lf 1253509)) (node (lf 6715398561535624495238) (lf 9298122870339612098590) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8338874188302428700867) (lf 990895278759051324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 855768597904474138) (lf 1859779) (lf 1859779))) (node (node (lf 5435957263) (lf 3342687) (lf 5435957263) (lf 5435957263)) (node (lf 130304812884133) (lf 8412724206189379584058) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132727140365) (lf 76972122439692) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 8117414160427787976742) (lf 1958059) (lf 1958059))) (node (node (lf 12416393365) (lf 11543085063) (lf 12416393365) (lf 12416393365)) (node (lf 16443187349) (lf 125359358771296) (lf 16443187349) (lf 16443187349)) (node (lf 52232775720983) (lf 990869989521358862) (lf 52232775720983) (lf 52232775720983)) (lf 1728691)) (node (node (lf 34636696870935) (lf 1135001672419213340) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224227823600260169882) (lf 1130522264061280282) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 8560145015501272629268) (lf 68725718605901) (lf 68725718605901)) (lf 8389599329)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846493) (lf 13825064988) (lf 2214846493) (lf 2214846493)) (node (lf 4228341791) (lf 15234482208) (lf 4228341791) (lf 4228341791)) (node (lf 138553297944780) (lf 82469680578582) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 13624270987) (lf 3408193) (lf 13624270987) (lf 13624270987)) (node (lf 12416524453) (lf 8265105209906579554348) (lf 12416524453) (lf 12416524453)) (node (lf 127007486189767) (lf 16845094992) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288199) (lf 855780690384781344) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403111059) (lf 3539307) (lf 10403111059) (lf 10403111059)) (node (lf 105015105904783) (lf 123158993305676) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523106831) (lf 846753701128798220) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484269) (lf 7305766438277950718008) (lf 16980484269) (lf 16980484269))) (node (node (lf 120409073868947) (lf 13825515598) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107957927) (lf 1130512367516958732) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 990869989656068110) (lf 66526426882133) (lf 66526426882133)) (lf 7986798647))) (node (node (node (lf 172037) (lf 3293463) (lf 172037) (lf 172037)) (node (lf 55528357437477) (lf 1035953265466703900) (lf 55528357437477) (lf 55528357437477)) (node (lf 860289795624386718) (lf 1044959919260631078) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690051161) (lf 972859989193064470) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 774698310208405636) (lf 3178833) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745452195) (lf 8265105211006091182126) (lf 11745452195) (lf 11745452195)) (node (lf 5973286981) (lf 7231790286609372577804) (lf 5973286981) (lf 5973286981)) (node (lf 15638257833) (lf 882809985133166624) (lf 15638257833) (lf 15638257833))) (node (node (lf 84023517546404981246148614) (lf 3375485) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879702673) (lf 138552290541646) (lf 11879702673) (lf 11879702673)) (node (lf 44535523155985) (lf 8560262104693537964044) (lf 44535523155985) (lf 44535523155985)) (node (lf 130857723297968) (lf 8117540273311982485564) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 51129237069837) (lf 15033475168) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515577) (lf 1022435872199081998) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 8117261028144852451348) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 136905775456441))) (node (node (node (lf 335877) (lf 3195173) (lf 335877) (lf 335877)) (node (lf 88859811084653856798556166) (lf 102265185058846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 466977) (lf 124806918553656) (lf 466977) (lf 466977)) (node (lf 106389051217826615441096736) (lf 6936768489915630878746) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 113810124955787) (lf 3227993) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318390292645) (lf 125356540198966) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 7010456379322219577356) (lf 13758980291) (lf 13758980291)) (node (lf 811083) (lf 118753564753952) (lf 811083) (lf 811083))) (node (node (lf 2214797335) (lf 1089564) (lf 2214797335) (lf 2214797335)) (node (lf 12282388627) (lf 125358687682646) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 693632410088325134) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 990910671452045392) (lf 2007267) (lf 2007267))) (node (node (lf 1302559) (lf 16912449543) (lf 1302559) (lf 1302559)) (node (lf 94905178115550791936065562) (lf 1022421579084578838) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020867820241050) (lf 7010591491709087449108) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2072827))) (node (node (node (lf 1384593) (lf 3457327) (lf 1384593) (lf 1384593)) (node (lf 8486322024707295297670) (lf 9298167906335885885470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042021443) (lf 1022424880303865918) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280644) (lf 84668704227354) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3288604689) (lf 3375461) (lf 3288604689) (lf 3288604689)) (node (lf 8707655931444491223180) (lf 126456320278586) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939107644646129676) (lf 6789194529629104635916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1663147) (lf 990883183661285414) (lf 1663147) (lf 1663147))) (node (node (lf 1269787) (lf 11678031918) (lf 1269787) (lf 1269787)) (node (lf 1098981675520901284) (lf 126459138850916) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 103367511432038939215151126) (lf 7010591488410552565774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121131109)) (node (node (lf 52231030431771) (lf 12214255644) (lf 52231030431771) (lf 52231030431771)) (node (lf 8389107771) (lf 124805575901216) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057749) (lf 693636808134836246) (lf 68725987057749) (lf 68725987057749)) (lf 3162371)))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1597573) (lf 1597573)) (node (lf 6509830173) (lf 136347495596060) (lf 6509830173) (lf 6509830173)) (node (lf 34638576148527) (lf 1130507971080994852) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034719) (lf 747680007824130070) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1155085) (lf 3490115) (lf 1155085) (lf 1155085)) (node (lf 15637881001) (lf 9298167914032467279916) (lf 15637881001) (lf 15637881001)) (node (lf 127008023109831) (lf 5460875833932270125068) (lf 127008023109831) (lf 127008023109831)) (node (lf 8781695141208057757862) (lf 96763331870752) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161240211) (lf 3391859) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 138552156323916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104501263) (lf 7305766414088694906892) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927727) (lf 972878680890736696) (lf 7449927727) (lf 7449927727))) (node (node (lf 981886983952621714) (lf 688133) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 135802505339063) (lf 1130485979371716622) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426865737) (lf 7010438369321756573716) (lf 66526426865737) (lf 66526426865737)) (lf 16712130743))) (node (node (node (lf 1220741) (lf 3440925) (lf 1220741) (lf 1220741)) (node (lf 11611185315) (lf 16912449564) (lf 11611185315) (lf 11611185315)) (node (lf 516153) (lf 1130524464560963632) (lf 516153) (lf 516153)) (node (lf 53332690018337) (lf 792718200034033690) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1171471) (lf 3293521) (lf 1171471) (lf 1171471)) (node (lf 12550758539) (lf 125356003328046) (lf 12550758539) (lf 12550758539)) (node (lf 13490512069) (lf 5682272791614206427148) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 990896377800671264) (lf 15638241481) (lf 15638241481))) (node (node (lf 118208171548823) (lf 3473789) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 1135026961187029076) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292496) (lf 7010429358823966933006) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958563) (lf 891817186132803646) (lf 958563) (lf 958563))) (node (node (lf 51129505521685) (lf 15301910628) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416639145) (lf 124804502126612) (lf 12416639145) (lf 12416639145)) (node (lf 1117015867454455960) (lf 846758097832902676) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 136905641107641))) (node (node (node (lf 598057) (lf 3211559) (lf 598057) (lf 598057)) (node (lf 127004935774371) (lf 112160789856286) (lf 127004935774371) (lf 127004935774371)) (node (lf 4765294659) (lf 1130507972691607612) (lf 4765294659) (lf 4765294659)) (node (lf 1843420) (lf 8117396139432208695322) (lf 1843420) (lf 1843420))) (node (node (lf 7600770206283894702214) (lf 3391835) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 8265060181606887161914) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 792710503452639244) (lf 14698537163) (lf 14698537163)) (node (lf 1958125) (lf 8117315080136474017828) (lf 1958125) (lf 1958125))) (node (node (lf 3825410069) (lf 10604290078) (lf 3825410069) (lf 3825410069)) (node (lf 12416606373) (lf 138552827412566) (lf 12416606373) (lf 12416606373)) (node (lf 48933972254741) (lf 693632414249074702) (lf 48933972254741) (lf 48933972254741)) (lf 2023651)) (node (node (lf 52229017165851) (lf 10603446300) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399648923) (lf 124804636737558) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 7010609506107596963860) (lf 1810525) (lf 1810525)) (lf 114852565098911132447113276))) (node (node (node (lf 1646761) (lf 3424567) (lf 1646761) (lf 1646761)) (node (lf 3825541159) (lf 126454441230366) (lf 3825541159) (lf 3825541159)) (node (lf 125907840311491) (lf 124807321206846) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132901) (lf 990882084149297184) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11879456911) (lf 3359079) (lf 11879456911) (lf 11879456911)) (node (lf 26941189316623) (lf 981896874993287244) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 8117360102938608271372) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315693613) (lf 7010591507102250238000) (lf 7315693613) (lf 7315693613))) (node (node (lf 32437539397643) (lf 12214919222) (lf 32437539397643) (lf 32437539397643)) (node (lf 1098981675520786580) (lf 138553901154406) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 119311441748119) (lf 846754801579950094) (lf 119311441748119) (lf 119311441748119)) (lf 7852564565)) (node (node (lf 52231030431759) (lf 927853678659469340) (lf 52231030431759) (lf 52231030431759)) (node (lf 4094009373) (lf 138001057775648) (lf 4094009373) (lf 4094009373)) (node (lf 68725987057693) (lf 7010456384819777716246) (lf 68725987057693) (lf 68725987057693)) (lf 3293443)))) (node (node (node (node (lf 1204363) (lf 3178773) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 14362001436) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309487) (lf 1130506871703568422) (lf 105015911309487) (lf 105015911309487)) (node (lf 52232909938767) (lf 8117396137233185439766) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 42334217805837) (lf 3375437) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959791659) (lf 136350985551916) (lf 3959791659) (lf 3959791659)) (node (lf 8486466157489772093574) (lf 8117206980551277395980) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500755045) (lf 972878680487821344) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10182728842672787832836) (lf 3252619) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8781505959233624260750) (lf 9298122896727891165262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 855760901323079692) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958063) (lf 8117423179721670639676) (lf 1958063) (lf 1958063))) (node (node (lf 18143888236565) (lf 14362386518) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505322663) (lf 1130494775464869902) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509769) (lf 8559964871516177481748) (lf 123709622509769) (lf 123709622509769)) (lf 2039929))) (node (node (node (lf 188423) (lf 3408159) (lf 188423) (lf 188423)) (node (lf 125905692598437) (lf 7600842271570151194654) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094107697) (lf 1130507972423172152) (lf 4094107697) (lf 4094107697)) (node (lf 6510321753) (lf 882790193923620890) (lf 6510321753) (lf 6510321753))) (node (node (lf 81605370651179753903570950) (lf 3473749) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941055082509) (lf 102266795671606) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 7969669056758351577100) (lf 15638012101) (lf 15638012101)) (node (lf 16712016073) (lf 990899676335603744) (lf 16712016073) (lf 16712016073))) (node (node (lf 118209782210711) (lf 86870478536732) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959840803) (lf 15301640276) (lf 3959840803) (lf 3959840803)) (node (lf 5839167571) (lf 5682272792713718054926) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 990896377935134782) (lf 974931) (lf 974931))) (node (node (lf 33537050976269) (lf 15436128358) (lf 33537050976269) (lf 33537050976269)) (node (lf 136901614297241) (lf 1130507970007253012) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608357357895706) (lf 990873288056242196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1121531563521802424))) (node (node (node (lf 1253511) (lf 3375405) (lf 1253511) (lf 1253511)) (node (lf 100617059360931) (lf 1116979577060229150) (lf 100617059360931) (lf 100617059360931)) (node (lf 14161584323) (lf 124807186874428) (lf 14161584323) (lf 14161584323)) (node (lf 811075) (lf 846761398649716762) (lf 811075) (lf 811075))) (node (node (lf 1187857) (lf 3539291) (lf 1187857) (lf 1187857)) (node (lf 103915728511117) (lf 8265105217603160948794) (lf 103915728511117) (lf 103915728511117)) (node (lf 8043708269824413548682) (lf 882782497342226444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941675) (lf 855774095462613028) (lf 1941675) (lf 1941675))) (node (node (lf 5973155865) (lf 94563637493765) (lf 5973155865) (lf 5973155865)) (node (lf 12685090965) (lf 126458467762266) (lf 12685090965) (lf 12685090965)) (node (lf 102762974726248130400632852) (lf 855761998686978062) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056403)) (node (node (lf 34636831121423) (lf 927836086473162780) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150620029098) (lf 1022420479841370138) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555816989) (lf 7305766418486741418004) (lf 53332555816989) (lf 53332555816989)) (lf 1139548161054703804))) (node (node (node (lf 1812045835) (lf 3359035) (lf 1812045835) (lf 1812045835)) (node (lf 7046766629) (lf 8264961094718503436332) (lf 7046766629) (lf 7046766629)) (node (lf 1026930679425286276) (lf 124807723745348) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229092) (lf 855775192826560544) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1543675923) (lf 3539303) (lf 1543675923) (lf 1543675923)) (node (lf 91277957943849737030778894) (lf 13690896460) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062970472097464516) (lf 7305739392490930634764) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941733) (lf 8117423173124600873008) (lf 1941733) (lf 1941733))) (node (node (lf 50031738740763) (lf 112155823800325) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638441930775) (lf 124803965255692) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108004270019068102) (lf 855762000834707470) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16980549861)) (node (node (lf 105014032031895) (lf 1035940071326973980) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685107373) (lf 138001460477984) (lf 12685107373) (lf 12685107373)) (node (lf 68725718491165) (lf 792716001010778134) (lf 68725718491165) (lf 68725718491165)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p33247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b52845c78d0ada3fc434350818fa22d8c37686e3210218543098b2f16ae148429285a701ee3efa843d07920de1b044e887d116c61ee437686e30b56168403c8b5701ee1494843861f165d42264968812a10f31442278c10a10b03dc03c508380f20cbc213507f8b4e41fa840cc8f0c9a304283fc0790b5e0cbc213842b20fb04fc1d4475d8dc61d7483dc6b50e5541e63718c338d7e1caa3aec75d16e61b8c83c872b18471ee432c475d8eba308c61d844f17f5308e224844317ed1d763ae8b73184630cc3aa874d0f7e16ac83cc7eb16cd30ce619874d0eaa308c3de86bf0d821d74371873120d603dc5ce8c070dda1b8c83c8c1098671d343aa8c230f7a1efc3ae8b730d7e1b0437686e3089e1fac2288b67186616ac8358c4901ee2e8c62890798a4a144c5944c238eba1b8c83782970d7e1aac1e18c230e6226e48358b6f087a0cbc55b83bb159e41de125880c98470f0c83786bf052e1d7437187d30e620eec576906b159e0cbc205842717fd20363e984271019213e4278808901b09b4611459d8b3a016440688d0a0e741cc4055075919e41ce48f88b2a0e30ccc03c506f8dc61caa836c045063d214648f8850a0d726dc4dc8078a0d305ac03c41998ebe1d5483441978332007c0cb50698b42160a833c2df080d1d763ae87550efa1ad43de835d0cfd4196195871f0635418e1e688890b8541862a484630931417e1d683a5021e058c0a1505d842e0fec75548899112225446f48c7924e231a456c8ed11593eae3e681790bd23eaa82dc8951111416648988faa0af1f3419c84190791415624b8692a0a73e544974feb8f9a102c7f54fa98f9a103c0bf904f07961b4c7d450518a86184c2dd504f881e3d8a826cfff0de13fce32e8ff2a09703dc06b50498dd21d8c2e95047890e1a1a822c7010fbd3e462fa86fd013e3e42821c1a5036e36a2820c09f08e613ba81fc4cd09fd40f625f80789ec31a743954f5d8fa63d741f28f6106a20d4c8054833925620ca81dc80d00b13d763e986ef056a0adc7ae50398a8615ba81bc6910d8540d609a8078a0671c0c39550318e3e1cc2485c90b0da940be38284d7202940b62438d88a00f1f4c3b3835106a6401c2ea502b8a9e00aa3fdc7fb126140a61a587fea04f0ac4378502581a61492811c93d11a93e2e3e9819109ba3e2c810c7d3056e06441f2501f892e3d6280ec0bb1ad13fb608781488b631f4c1a58fec8b5b16b403a85b09fbf3f7c435501b81920cd280cc295066914563e985148b0f1e7409f83ac8b03161c3ac8580a02f1c7429050158e3a1bc2809c4d909aa00aa345c65d0d1540463328721092e1e6434d500f899a3fea806c28b050a19fa482c6650cd209a2402c805120a1b52483c6d505f6241c499886c91bb1f5c36a892f127a2412400c80111b9235e49988d6a017137480350098126063c803c4db0055401626984cf0055400e0138194a003024c232811700553ffe333866900553ff649b88a39226228a7fdc7111d113fe62a085e10b75220606982b108460c6a3ffc79d027e0e9a28ac18d1ed50bfe32e8881110a1fec3ff886d11f2242c17f85150d1521c63b385888a2b145436a4803900621c27fbc43f07113fd615182fa9ed33da436a4ff3890e1a2a7f8c8fb122623227f7c6d511b6244c4854fed88420f7a7f5c33907913fa629f856c9fcf15243ce813f0b113f962dd84ed11aa24f444f4fe38a9216227f0c8d51fbf24f4497486f922621ba7eec0dd01b6007c0368142901b24444064fdb869e1da408983a686ef116c24d436d86da1d4c1bb40af806a0b7c0574fd9925a2112086c5490b9d042e086810b0ed13f5e1a283de9fab1c7c05a80af0e06022415986f09fa70d0c1d34f598f363d627e8c03702ce01e27e1c69109763f0a7e7c21f04893f360258461099a12627e0c4b709fd3a263e982ab0de139ee1538fc09ce739cc74482731cf539ce13c827f1ce53f0e0248fc29f97012414480789f931f447dc80b11f8f0a9c3888fc589a21bc27e1c26b005212727e0c72306313efe02584bb00f13ef61728fb89f773ee4058871105d93ee601a80ae909f24b44274fb580923ed27dbc2850092087c1354fb584d6005403c4fb380920a1c1364fb1910224cc41f4faf8f9221fc4438805100224bc46e85bd0b7e1ce436487d69f5b106c05d81fa9f570f3c7d4c7470b813e9e3e787070efe1f7a363c6c70fae24bc402887f122a0f2436887488d8f1b1c365874907923e9648c892711053dce3e88f728ffb17ec2398777013e196c33988f10ffa3e8e43188a11f430b2c7cfc6d309dd3e7603685ae9f3714fc2c6856c9f331c942944f97830e062c0154f95927a21fa7c9c13f04193e462968f8f898a13b27c6c7950f7d3e2e3b385d49eb73d6c2ea4f899e3234242728f1a85971bf41654f87827e160a7c2c34506e93e0e46a854108e6201445d855a9f03081c18482049eff198c33e4f7d8f3a1da27bdc7d109a2174a449c80311253de625e87ba83f304a40fc4f7788ee00aa7bac7d10a923dce26b85cc9edb1f447b64f7192662202165c09f05953dbe40c892b115d3db626b8f6b8a9217527b4c933120d3d9e19c83ce9ecb1f2c2a085e30b753d8e3e5817f07993d862e9876707c93d7e1fb809f03913d762e98f5b8a9e15440154f598cca1c8c132869a9eaf186426284870a31) (ReplayFast.packedGroup 6 0x1fac0e786c10fa62ffc43d87b9103201e40b183bf17922e9c213803f173a0bd407380c11ede2e2a40cc0df01f203dc5c58b81173a22bc03e803d1256206405f487b8e9a1d545ff87eb039e1f4c3cf87bf17ee2e8c03c908301be03e407b837917022e7403e803d017e206c40c891f125621ec457853900ae01541da4ba38fd61f442d58b5b167a178c3058c0c909f2034098874d0eaa41e483786c10dc61cc43ae907712e61d843e987eb109e2ffc5d1842908561efc197830500f205941d4484f8d82301c3e887d3086e2fdc3dc8c0b09662eb45ce80e70a7222bc4958819177e293c0f5884e977f00f4207840d01812eb607b908697571f4c184842a909f065c5ee480d8eba41bc83b89730dc61cc43b99079101a113c427480d82621d343aa907920de1b0437187310eba41dc4b986ab101a1efa5d3c7d30612109a5c5c5390a6e12cc25384ad09c2321c641845b08f920363f58449087a423c3e98b8b01ee01e47e8833502960efc213880d18e6315c6388bbf008212cc16d80f1005e14e460b88b304e6202e48f880b00b12e2e5c59086909722e410c888b10952e2e3e9806d174e2e2c5d58c70971701b45c58bad039e07640e98bd117c6043c1dd8140974f01b43e98bab174d2e2e07c80df007a2eb46398b8b096601f429c8f6f017d2eb603687d317570eec841498b8a72233e8398058909f1aac36087d30f72213c03c83330892101c61d484f9892193403685a702ca16ac0b48b3d109e0cd43b0874d089230ec16d8372909f312432687d10f8e1d843aa87d3089210f45a68b6915d62d6c61f85430f1a178c18286c707520ce4566482780b2213c11844af91e2249c49a419982c601e2098c50b20f241bc37187310eba41dc4b986ab0fa21f4c467849b093e008c013898b180e04c40ce904b17ca2eb40e98c8f0c7a0662098c6ab06ee32043a687550d82301c24f8565093600a43b087d30f3e073c5d58bb1185201045e687bf191a057432584af0b36233449588270262420c09b816717b2429c5e0413186f20e540988bd8979b1b043dc85a120fd2ec618282689757301c21e8c70972f15ec105498ba0f2142c83786ab0eba41dc4b988cf0936008c24f86e30e621b043af8755131603dc82580790b4e2dee09b8582931741e483786c120ee1b8c398875d12e6233c28586ab093e126c0118027131619345bd8b9703312e8e2158429065e0efc03c4b97a0f21d7483790770dc61cc44b988cf0d82142c355849f13162e8c3aa86c10ebe1f4c5cb8bab0b0607fc21e8c7897571ee42278c509747142c355849f0936008c0138b7b0c9a1d54360875f0fa6144c0cc8b971756160c3dc844f17452eae0ff843d174d2e5e1028209026e04fc8414199833215ec32c8a70833306645384b7b8fa21f4c0e7819d16f6144c0eb8b9896f72ecc0e98bec931730443af87550e9a144c5bd87bf0b06058c4c54b7b8b4e262e8428b9c919f1d74837907712e61b8c39886ab0d8241e43aa874d13162e5c3df8b7b0a1a233c6084ba5919a26064958826919f1d543a687bf16f6143c3e9879f01e242bc19980f901ee233c2438981080e2e925bdc0430fa61e7c6468c07095205743258b7b00f23f440b183bf17822f642b4859b119a24ac41390a7039e076c0ee842918f12dee07b8bad0a2e323a467c66b094e143c5d88b9d16f6191c0ae859b119e247c459853b09c213942418baa972f1aac36087b9172e169c03c80f7179a2f54287844f17392e5e5cb8c4917ab113c6034b978a1a2e5c6084b9f8b5601e25cbc50b0c9a42942d5807901ee113c5e6498ba0de262c3dc8c45089e300a5c7d05911b5262e642875d20de41dc4b986e30e621b0433590790ebe1d543a6879f0f7e321c32384b3180603c40ae898b0aca16142cd8163119e01e448f80f911662e3c29d84e509c2120c63e498b8a161964644498187de2bba4b9c6e30ee61bcc355869d0cb61f1c3af87550dda011c022804b0a4625cc1f4898b0f7216144c889c10e2a26842438c85190e1e3482388f7127a23bc497866f0fae11a42eb84e30aaa13fc4c049179266245c3a4498b8dda0114371804b0a46012402387610eaa0ea44bb898b17b22e5c5ea850f1321262e37680450dc6012c2918991131601240228bcd070230a42878b9e979b31242878ba29317012c0248c450702309a4b9c6ed008a1b8c02585230092011c3b0875513160ea46328c6118762e9460f8c5d179a0e04287897298cb0fbc3e9897c93171f4c3dc898b07de25f24c5c75f008e012c3aa85850dda0114371852318c231945d28c5d179a143c2b4898aa15f1d543a690870f7d20864968820a13f1fac4d94c89a13e3222855c5dd215542b659a85f9160942ae2f385e315f142a6022804b0a51429e07f812ca14b2c9c5a690a3890e2da284fd09f21434284309861516414286593861f1699427e3e88b5b0fa242765a48619164941de37190770e61426684c909ba1362c342f08b3aa13717642ed8afca1332d6458385ed166d3f660b2814090273f6440950978336081284ac40d1579424e2058ad490ef249c43b4919924e24643a450819256206283bd06f20f2420436086ab0eaa1d3483b87bea12341644425077a1220eec3e98af3157a10345bb89d120ee2b52848c9d1211f0cbc843c3c300f1420683786c1210e42045b6508d882e)) (q (ReplayFast.packedGroup 6 0x3e3fc800e8feb1fd400747f78fee003a3f9c7f3001d1fc63f8800e87931f341e443d18f9a0f421e5c7cd07950f3e3e683ce8faf1f243eb45bf8f9616fa2e1c7cb0b8516ee3e585ba8b7b1f2c2de45c18f961702338c65b0ce119ce32d86729ecb01147b24c898e0a322257ec66715f93f660238fd8a097011482548f38cca23ca83cc703183d04c63e78130a0c3012c8305065854e4192822c7cf208902be07c80aea01b198c806437780960dda440c72511013fb60238fec9ed71f447b5410d8fa204327ebc7d31fad3f3e1428fce9f870a2c7e14fbd810a3ef2133c04904cd09a6024826884d70124135426f809209ba24ec04b0939128602584a08937012c24d44998096126224fc04b093d09b6024826c848b00e412245d18fa217422e7c7d10b9d0f9e3e983e68bab1f442ea45cd8fa217322e9c7d10ba51f863e787e0816700d405940b1806a02c2114c6690451119e3338466824b00dc09240d9808a036206ec04501b91a6e332869a8287011c0a14145808e05120a4c0470291051e023814681b7011406d40d5808a035206bc04501ad02d601a80b48283011c0a0467f8cc619fa340c6630d011a6633286988d2f199434b46958cca1a52349c6650d2511f601d847c88f700ec23d44818076120223fc03b08fd120e01d848287bf1f4c1ef43e18fa60f821f1c7d307c50f963e983e48d07198c34147e58f9e1f923f1c7cf0fc51f7e3e787de8fbb1f3c3ee4d218f9234823aec6ff0eb92f363828bcca0931f44824490580922412816c62520591fbe3f7800ea0ef129c4c5507381aa0234837c08f0de1415624e866708c61da27f5ccb91b26069c6f74fa58dd60adc15a87691ef3152c2a6802a9e533ca475386471d513ca6326864b1e513dbe37586e9012a3ffa77acef51d3211347464ef5889e114477a4f65811e035a774c04500920c6261dc66504ca30ea771c77b0d6a1eea76ace7f089e3b8a6e3c34b0842161a690c7cb16c533ae3ca871d0cca1aac82a47c58f8a012c2c04c8d889e3a52644c333183d321e22684511d450ef61df83bc8cfb1dec7bc867c990b113c2288cef03423932641c7950b061d443df47c58f2a16042c1846309351f0e3e1874b0f892e7e68e8de303663ada57ec4b9097a119a501c5a9173d27564ea8a0315fa17945834c81833e06cc6694c7d82ca058c3df4c738b561962638c71d18df13342924c5d8b4e16021dec3bd00f1315e62b81b7037632d262bcded036634c2628c7970d820ef43de4c4599ba36e40e08eb6975b35fc79d850f1e6d2ea6023804907592e267238e0d03ca359a537c019003606524eac9d50bf617a459b49d59432178451149319262083c1098a2a926329bc10b89d491f71e5c1df8135074d235638e8c32911f197438b878f04961a2243fc6651875016e4e68c45179a016c5da87c900761d744bc89b712ca25d41f786f30ee62f4443f893d125e1f5c2eb8c51130e17e44cc405b988a27340988c5d0e3e00ec3ae8037007226dc3be834506e6223c02d85cb8f5e1caa02dc2b1068a0f9c4a78bb512ea1df4009801100b6255c0ca841317121bc42e5876880b70ac41a283e702de253c5da89750ee61bcc01c877d006e0dcc3e4806700ca016c00b806900d606344d385eb0fae24dc4978913127a23ec46a89310cca3ed44df8317063e1e3c5c480b701a6263c24d8ba9087a2fba5d4c665137e1c5401d8ba90ec6196c5d6866d0f72411c2bf899e92631bc43b484c30a7a1702447c94f00720d143be803706e60ebc01d875d136e1dcc3798bcd12ca1c7c3e484090846255c1078c570bae1f5c4988933111e114c190873098af00d462889870bfe027c672486592262192628c03500761422622c9cd00761d746288c450cca2ed462b4c6589963d92622cc510cca2ed46224c5d87d23172628cc511399318638e872c98bb00dc01c877d1f093146628805b00d200545da8267187600ec3ae8c5780b601a400a8267007200ec4ba896f136e26fc21389790822196c38b878f04963ba476a83ef054619b47f590910d11314602d8069002a2ed41338c3b1889312671b8db3034e335a622c05b00d200541338065006e00d401c897512de26fc3be834504960dd41ff833512ca253c1918ceb1b8e06cc73e45278e3a149a61fc2a31fd530ee355879311e530a616886f0984f305c123832105f5307e38e8730982f1aac605c71b0e5922ae48988aa9807379c69081b31d752fde5ec8cdb034e38ea5ecc19f036633325eacda11a6a07b46e04bbd8aea1da25c4c037006a2ef45c481b317f92e6e05d8b9a97a30a7c1f58fea979b00d401c832b054e0bba43dc32310f52f263738730976b1df45da4bc190de22125dfcfa50e912ed601b803906862ed2435c93d10d52ed61dd8372975b2ea43368c13176a10f41848c7a975330045d4843d061231ba5d3c273185d2e8e181830907cd2e2e38f82b1083e0c7a5c0c06500d20cd24b9c03500721cb437382ee91e71c6c34a487b85360bea427c71d0e551f1e3cb87bc8ebb198c3bd86b50cf904c609889cd026200d401d906f0d3a1d743e887c70dda1f4c28187730de6196c4d38979130e26642f383ef08e61f5c257866e90331fac4d7480d922623ca098d07920de1b8c398875d20ee25cc40681310cd6213c0e786c1180e1fac43d843717ee1ee440c908690f7) (ReplayFast.packedGroup 6 0x6b473a8e9b06ba3a92127c4a3094e12d47588ebb06ee1a14348824f1cfd46be04180f501ad46b63b28757075146ae26b85d4a353404c8c051a7851e09128d2c797074940f601d903ca34719ec24151a1884e034c214519f95060fe45744537820604aa298c53100a614da45bc8e5116d46760b38374975703dc1848bab1901466e1ca8146a333202447286a2a32f2dac34f8b66a32b150c29f8b3891170e540b183c49063222c41851939ef2160a17ec2a305f93eae25b8faaa3230874118518f85ba09128c6c30901ee0cd27d8c393060a446220dc41b05463eb47d883cca31712142b951878556461c8b651898fa60d2c7be51878ea60f928bac34b22e9461639082630d35460e08f88211051460639086f0a2ff02140ca517d83ca357a8bdc78108020d143ef86df07c922d645a864ea2f31dd489b517787fa42ee3ba90baa2931bd48a45175883e0ac41f35173899213ba8b8d023106945be08b8553004606528b6c70f08061f7a8acc79722b145ae13283aca2d3043c0a148b5916a23a28b3c4150536448a85cc3bb217145961a58768a2b31df48ac50b9868642e28b1c7810fbd45861d783a6a2bf1de43df515d8f0e24628adc34d04d145661dd87bea2af1b2c3eb515586860eec1b75153854e0bc28a8c2a70635453e3c18768a29b0a9c378514b8a8216f28a4c4730ce5451e1218374a28b0d147d28fd6a287132c38c851aa2830f5c3b4513fa0261bc285fc783217d44f67d283e4a2771e643b450f38e4243ca89cc7090f063dfa34cc77b0d3144de37c87d6a26b163c2b751338b1e156a898c6fb07fa0b1a897c129090e15ca896c161028144ae1a283e4a253090c33f512784960bea892c65d0f1e24627ddc7191f75415e14f83f320ad448e05d871905f9448603b80730b6d447e36890d2a23b0ce41e5511b82ca051a88cc28904d9445e34e867ea09b06440c783dd209944560b883caa2270d141b8511187aa065a86bc53f21ad443e121870b0d0544361f5910b853e0f32884c7250de1441e29f855aa20b0f54214510385560f7a880c3450ed1233e1f282b1085914d64678534a1ff023406e50fd85563f5a87dc0871f7143e611b82eca0ef134483b50f78c02195a34cc7930d3143d641d81c8a1e7125c29050f18ed243be22f847aa1db225445950e9901a19ba34cc6a70d261a6436b8723201a43a413350eb918224e2874c21f0cfd439e22d8498a1cb1bd42c687770a7e17b4239855b09d6228c45f50e38ede150c2c790c0a16b181c85a50e189821a4a86fc5a90d621eea86ec2b3018a0c6a86dc141003e037286cc28b04cd435e2c7856c92431c1c3bf87dc8d77230c490467d8d7619f223cc70908f23dfa86ac2b1063d434e4008748a18311cc86050d181160352867c77920e613043df49238ff6248a46ec4c511b923f60878163028122b6265854311f223f446b88ad1196170c28d81e50ae5433618d831d055e09aa865c56d2193231c46c50c785620f7a862c08b01b9430e34f8fe58dea3f92860c5e120ba23da85fc24306dd42f67f087d6a1771bec3eb50b98efa0dc285bc12f0ff326043fc50b58e1a1f72859c08b209542c604580d6a15f1b743ee50a7821e064a852c4cd0a4142462c587c28bb7176c264890ca11f19bc2ad88c111e9422e30487dca10f1c3430287dc923f14b448f508585460fd43eb90530799420e45588daa0ff1c343ef50778c02173246ec7c905460fd446e50738ef21ef2831c54120bf132c2dd505d8ab6414645e88d8a08f043c0a04ff98a9217327f2c4730cdd3f7637987d69fab0a8c1e848a99152231c2b64fc981ee036a7ddc29b12053eae22d849c9f0f1fbc3fc48f7899223da17fc71905fd3d9e02190769eb71f348314f578f963f92363c7c90d8d3206022907297b319748454bb189923eaa5d1cba920bd24f601a8fd492671f447ad492d806a3f22495c0351f7519f6331867c924f1e3482349258bee41723fec6fd0ff9247e38a8f56923b1e747c3491b836e320248ac7d31745244e0da8bd8922300fc853490f80922ec2486c7cb20a1242e0238fdc91ef1f2c7fc43cd8f9a0f32337c65b0cdd047e017811e8d0f19743434233806208ca11ac031046908c6018823088eb00cc23a40a3805a028a050c02d0141029601680a4825f00fc097412d807e04b2099c03f026504ae01f812a824300bc09040bd807a02f205fc03d017d030601e80c0849f0104127425180820942126c041049909560208254824700bc09142538082094a476c7cd1ecd122602184888d13197434448619266218244bc93d112d230e49e88f6916b24f446147f592221fd242dc91110b52076488881c913b244445a489b922222723f9c91f0fe5216648f88589057247c4154823923e208a44ac91f113521e644a887890d322544344841912a210241ec895107911664768458919723b446548c191da2302452c8ed114920ee476883a9207244c48548f1924e249245ec9271179239e49388f09117222c473489991162262480c88b120522e644588b891cb2394480487391ca21ca42ec8e510b9214e47288528fe324b43f847ef92561fba470c92b11c1215649588548e9324743a4490992361d2244bc9150e911b5648786d49023243436a480f92121b5222cc89708b1016640880589013203c02c4807901201623fcc80700b1))) (q (q (ReplayFast.packedGroup 6 0x209a923c08301b14916416812c9927240c44283ce97d7324c0d28beaa48704b45d28598a483038481d48139026086291fc50d0a6931066238c4109ca2e1291ec01f016148ee0a7812ca4731304361522d81921492645cc8b245948de1e786d30b8148d614882eea11f1bd4239908e98ff31fc6004c099802155c60452338c26150c2de523186661cc263fc64d18fd48be331866708fd48b660286471811322e325864d191548ae1c08bc6a44300dc910522997fa113c61e522784963082912c18b030e3ffa911d22317ea11345f95223889e114461844c786561cb2236c6f508da131c2775221821202147ff43cb91be416c1e5521f899616fa894c783225140de25d9036a1db43b4299521d8dae1b7c18d521b89761b0a90cc1650af6051290bc1650af6485625c85b2a06f0a2c81b521388b611fa908c4d70a49483e4228821023d483607c8fb8a4170d2c3cd83a6a4130d4415a83dea40f1a6c86c869288ef1c2423b8682a40b03e4281420d808e01141065203831a401c8fe5201a3f60f928ffc4d10c0217428fec18d23f60f9a803c767200d47ee37782b5056e24ca8e7c473239d47e63bc916ca3ef1c6c355872aa3eb1c048f9c40122c51cd63cb83a68e671cd436b8732924f197449351f18ef241128f7c163028d401e2ea84dd200d47b62a4857ea3d708dc8df51e984c60ea28f3c79722c9479628a818d0dde0f9a8b2c7d322c9478e0c691aaa3c3135c29051df851a0cd28eec6a50e361caa8edc5a30cb147663d2855aa3af201442f51d5920624228e9c80d11b547468e684eea39f19bc27591cd914a23d28e5c7010fb9472625f8482a38f1a9c3e051c586861da24ecc29f13b1470e10f8266a3831d6c1b751bf868a3e141b78167024946f63cb83bb1fa546ee0b485aea2531c2c89451458fa645128d9d1b302ca050c7ec8577073646c28dcc6c100b601e28d9c111022646c63d987ad0ed146960a28ebb822604443b44a3f810603d47dc80b1235e0354488c4cd0e4a0e8a45cc723062d142636b86e50a05140628486dd0a0113d627e84f50de1212e078884b0a6521ce1a882b507c921c6346851f09351a3e3478579093921463dc84c10d861a0c3dc88178dfe1b0a342c7830d0511d62ab845708e90ca64048873065119e62068411157d0036095800d049914c625d849e87571b5c372850487471c448a6431d8956202a129c343234908ce3ce813f10e2161a113c79b0e46099434a408f8dba1bbc17640578e1e1f8a02ac3ab0eb60e8a029c4a31d66129c2568eb11d5e116c23d80531d1e015475984ad1d5e03e466e80f71abe01f404784a71d621a1475a82271d72015c48891b280af3ae40298e8f00aa3acc2568eaf01f2337407b8d5f00fa023c25a8ebb094e3ac43428eb5044e1334292868d12223eaa02ac05500a63a3c113803b1d66129c25a8eb11d760a547df4053a376014c66e84a30466015c07a8eb3095a3abc22d847b18e20dda052c115010a0f5c0cd405780a6337402b8227006a0292119c0570d0a3ad411384a3046616cc8db80548467014c66e80570d221a3411386851d6a00d42bd8497014a381475c8e7f064203d47598d5f063a082c17b851303e628fa052cfbf052e094a029c05700a639d425191b11d5e46f48da407b822a1da2029c05300af3aec25a8eb280a7014c02ad1b11d5d014e15f822700a6015c251853100f6001c004807f1c7a3acc2538eb108b611fc23d866b09c208cc42688511302205405280550ceb0424092405589461a1475a845b0cf2025c6dc8c45037e3a9433a84a308b611ec3428eb5044e01545fe8bff0b6616dc2b2857b0aea15e43008e050ed204b41eb8115039e0672298c2bf00a646fc27080a3102e22e48dc862d1d66023c29851bf894611ec8dec45b23773ac42538eb2a3731a1475a8227094619d42db51b58cf611fa113c2271d6a1a162598eb284a30214058422780ae128c0b2816b1c0a3a6c11391b51d66129c25684b51d623abc75d8fab09261a443428e7f070211fc335867b1cea087411a825110aa21328dbc45b1f561a9c23f51b5844e3acc8d9c4a3094e12b475890e71d5d089e25182271d66129c2568eb11d5e116c23d42279d6646d426691b11d5e017c03384a317fa2ffc25384b51d623aec2ba857908b619e438187690e3a31c4378808d044e46ca8dad1b11d5e15940b28e0502d236e407f816b1d36015402b84a31d66129c25a8eb11d76116c1bb847f0d2219ac33d8e7f1cea0e0410e812f046a214c41751b3869200aa8d8c4ad1d65244603e805500a615942bd8e0503e602fc40d882b025a244407e81251b7119d63dc8253889a3a6a10dce9b089a3a3a047c4a30a162ff45ff84a70a5612cc25a8eb11d6a3aec025837708b61264347868d0aea15ec75c85131abe19e43b4821b04a6081c06e808f011a1bc433a847e84a700ec0458115049f0d1c015421b97fe2ff42538eb109663ad4251845b093215d425a8ebb06ee1a3c33c87690af638142b2868d0d22012c01d805500ae0bd41298e3d01160454015821b055e093c18b885d01ee412c14a882f039e01e448881691b7119e633c847e84a7129c75884b31d6a128c22d84991d7215ec70284b51d760ddc3488e7f0aca1a1402a805300ae05bc08181e9040e04b48d7882f1052337442e9089049e094c050821d0702) (ReplayFast.packedGroup 6 0x4d1e55d841115a54d1618b904b063d4036806826aa68710445244aa38b6605940b58054948f40341344a41948e10442098a40948f291c20a8aa2a6831404282803b20094cfe1e28372a67b01cc144812506e54cee8fd900707cd3dde11d8f76a6730d2c8ba85490322153c5d1825f00554cde1a5842107cd4cd61958880a6671c0c38e84cd18e2148457b92130a0540963929024a6630d149978189030a3ffc2118dc70ffe1e7412f83611ef24402997c2b108460f9a996c4cd0e0631c457b85048dab132436a890320b6236c5d8532b910a221c432883b059211440e45329810a02ca8d3c345265204247c291a706e14ca61a291bf048a01cc147812506e147063a591c0a1f30aa487c53278fd22d12992c26525fa0eb41d280272647058c0a1532195ba102c562531f85623f5a98ec0c90a4d48060c69200811b431406e808d07c94c6e0838142a6331344381904ca62f0abc12f8228a62b0c8439953138de61dcc338531189a21742805c7670692402c2ea530f8b9e17442a884dd00554c362a784db0b994c2e2688ffaa33b46741b75309846e08a2983c70309a241dc3b186f0a60b1c742925303a5ee21ca649c7cd19254c062a4891c984f309c43f52ff854e1c1437852fd9eb2089c97dc4bb09314be62a49076a5ef00840128194a5eb21a449d41058a8e04128dcc6bf237146a633291a8a27b1f4c89e504d8fa64132456c62311593e963e98fa4a0ab012c82a4f5789923d5a883c775220d214614b8850a1831ddc860412f82a604ba3f2c6050fc9453e331914e88eb12a423a51b7897e46da86fc79321bd197e25e85b288b3197c22c529985224a6296ec4bb25b949de07a9276a4f3058493c519184e64642438c4bb10e1094e1dd8252924f1c54493468f89821a3a8eec6ff23b9461e2019186a30b1e6c8c251778bfa45da8c7c28d231d466e0b1919a921f0a1c48752e781ea4b9a57bc08315ed470e14291c2a4af03dc92b5213896e484a923c0f5248d48be25e922ea21f1e0c88750e7896e439a098c6db02610dde25b83769f9f00e47e752f38e4a034c18f4d7183b207746b8424f8692093a978c887100217021d1c3a309e60bba8a9c32b22a511e635b8478a5df05e42df516d8f0245b2976d2890d254bae44483cea51b1e6c34d5069852641a27d8c39905124a347d852e982ce0d9c1b2528b85120e6494552a788f64a9c23f5299897e4a62097c569020604ba973c083235e1c9406a52e58e4a4342971c07700e21c7c19a52e18ef619fa837c0f701b2495c83752df85660c4c83752dd8d22126a96dc71d0e5e4b6636e8524a34712fc8d152d78e0a1cba96ac0f914314b4e07b90d0a5a3007423f52cf861e1bc2511c6d70dce0bb2508c5dd144228442f78a22a59b1e542c440918126024437852cb89c24a22964c71d099a1c0c37852c79266063c01551018fa64402962c703099a31c4961d25d190303dc64051078bf2441a960c4c509d54afe3bc90b4a57b1d443ac87bea5774aec5348a590c3e29b295dd2bb1642188c5a452bb8c4a188459247e589a21c342e687510fc94ae636f87e4a56f4adc27f50c78696431a959c74b0eb60dc250cc0851f71177695985d90bbe177450c4b3594422cd42fe8b58a3fb1d9c8fe4af995f2284c2fc89fc95f317fc2fe8af89e9736347a8850f1e954ade3888fb90a014ad6243869f17b14ace9598a2b0bc6284a959c5eb0bca2cea958c163072a0502957d03b11a2166a956c47b2512117429052ab85220db2954c4990d2a127203dc11700f5028603e80e101414a9e384867ea54b0b5c37852838a1a4a0a951c21d04994a8601984ad2075204e40980a0a53f12e403c529d89821cca8c1d1830255248e49187aaa477159491d529b8e0a1cc294cc67b0d854a5e37f8f7ea41f483c10c529582d60f12949c4bf08fd4a4625d849ca51f05ac3dc84c10b654a363c983c4a5171ebc1e2514f8686453a944c45b096e11ea943c4bd0b5d4a1607684e501414a0e2538488a5031ad437f872ca4ff3aec0a1439b87360e843b4527d8972126293dc08301ea02c293cc1070406050a1c6c397071a1da293bd1af0846491a93ac2911f7d49ce4ac895700f149c60849258863b010c18e526f8026006c03c526d8022006403c5267a4ce04921b2c10b02490d5e1b283570ed149ae253850d0a6549a603680710b6d208e45988b11046422408f80070141499e3be810aa4cb1e543c9849ca4c70a5c36146958e421a52930c08701121bc28dac4bf236948c610090d0a15b1c14918509982ca45a257bc0f51f71015e202805693f3117c24045f393f217ca4fdc6ff109d17ce84c90ad0bde17cc57b49f9a15642624eac9d513f249842fe85f913f549864fc8a110bfe2bda4fcc5eb0bc6179c4fc525f8a3a147c378525d86060c3437842cd8052124c13442c5858a1b2c166525b821e3f6292cc16902493e760388f9c846b09cc10e8234a1a70a5c147867e820b040c08290d30b81141e3818506a4af023418180d89227244c65081a319554956387874f24a710143ef4c3585da0bcc07c80b0986330c461a844b187130c622084451861494602380492359493e566840b15d530560a680ff02552e9e60a8ba71831493607a808301a92e1661c81b91709492e0b485b6a49305840838124a33b46741e24c1584fe09e460a4827843a)) (q (ReplayFast.packedGroup 6 0x1bc248bd43d122d522e352872ea913103c1e6540b8a9e1544a0586f0a74b1c0c9d2548788c61262a42cd7d1c52076475b5483a6f24e42a40c4cd0a0551fe265817f081e188c7ad53f382e238ea8c1c0ff029a460a1e8c7cd0f16102c19c83d127e54f1e04893c6a8fb06fc663547b82f24f3ca3cc8db11be219441e905b27e951de43488dea8e71764a39514d8e1e49548a64483897a120a342c29f07d6103c34253bb8a824eeaa3ac03b00721a0a801d0030cfd51ce30a9062a183150486054719226336a9d9c53f276504060cf8100a26b14fc89a546f881a290aa36d34504be4022a35c7030c0251a62688504a8cf17e42fe8a04a8cb197438a84cb1205046609e854d0231518e12388f2a8c31a94113515d8cba457283ec79d20f9517e38f842ca8bb08dc177545b8ebe1d8c96454598eae0d2c210933703122ea40c28ffea8af1e747d254558e9e198c8d35453841e025c0e4545185360c8c9cf544fa4c202ca9dcc92f20464ddc2a08935117a24dc45193b927bd51369448f7ea897402ca24c6e90ed1507619c87752839511e2109202a88b06348ff500b868e402aa21c1790b8151061278768a87f1dd43e4853f276d50f636887450791507629f941ca87705fc0b88a24a87349248de54378f2e1df41dd87c0a86b0d141f35433886a3be28a5c5e3229550c62d585a102894d3e2f1934ea85f178c2fe8a24a85b1d442e9542b834e3392a14c4732581509e1a2932ea84b1e4c34954238ea61d6c3e05421898a240a46ec6f90e322372a0fc719120550763c886c6a83708ac163541982f2448aa0bcf9520460fbc2f18fa8a82b0124025869aa8271bbc177485b849a216c41654118bc64e6203fc2c9275e085403f53998c46418a907c4850d15448e2a093989dff10548914435886a3bfa470c21f0751204e10f826880ff01fc07481a1102510ce219844b1d6d04060808155241d22be01780330ac118ae31588e1115d4ede32e93b6a81f05e45b0816f23fd48f6036923c8fef21743fb5317869a4c5aa06c4d70ba1502e15982af0055502603d8192a80f135c8124bbf8f9a0ce45e88791177d45563be9154a80b05e49ff5403884a45aa465c8cb110d500621287fe886b10d474a53ff881a0a8c1e644798f0611e29fec5571d994fee06380faa7f3249c5bb53f78dee19ba9fac3ed053e4e7c1f6809f221a10e40e453f3881644729f8c71b25ad40d61048207018e40d29f7d1cd27bd4fb604f8d12a7d70fb420682a327cd1d262ad88c10e914fa632e871512054f9e0bc93cf27cb22241e653e38a921da29f0c71510094f7e2f09172a7bb23bc8119376a7b704fc10353d9869e00aa9ebc8d71ee2170436983cca26714fc89953d58e4a135c37853d3810a066a9e8c47f0a014f3e0bc9376900f1fc404d8806a79b1e6c13283a8a46f408c7ca9236a797007c09253c98e4a14829e3c07b03354f1677e93651a254f0e9759376a7830b240e4883b10cd4efe81185c087a30f4444185c10d9e2462121c2432752008c61a53bd82f229b29ddc3d126ed4ee60d38560a76f1e3448c480f91ce203a9dac8530fed40ae8ff90770316061c8155309868e4c229d9c58f0abd0f463e688d911be246482d86d107a14ec625e847aa6ef17849bb48ad890e22b449353af8a8217949ccc4cb0b814d9e2f084c9273135ae7698d6b03e63842984c2a926110e8e15393670e220a9c331910f04860e8a9b3c6630e16443c9b393a8a59f13349678524a74f0abc978c26104511a162a0817f0bc213249788f628cff1a149d3867ea75b0fb41f589e6a757008c0138192a26b1e2489a53a9a21e44a49d3c4bf08f54e962668504a747009c0ce51478f06451a7e2c7031f894dae2f0936aa7434b243319332a73f027c37e82c8a73b01cc036833483f7083c05d862303f54e6e1b68371051a1e0c12253999fde4dda9cbcdb9034e33729cacddb1a2606cc7554e379d2e38dc0f48dfea6fb448c9be88d710d94e4e37e8902a7230a4c19a538f9aba380c0f98eaca71b043c958538b837e0704755445d88ba137a9c4cd671c1a07cc7684d719ab6389c6a2c1e11a89356e0ee81d91aed350e6a18ea31c0207cc6ad4d439ae238840f08d42a70f38e475181e91c014e169c181bf1b2637040f98d34a707339c64c81f319714e060b38674a6ff0aac1a283ff07c943f61ff90fca6fb1504311937b8996170a9bcc06f00da0f121f1c2b107c53dde8fd900707c913ee3c18f7689e713cc27d86f0a6d71ddc239936b26ef15049b853758f2a160a9b9ce571d4206846815371899217029b7d26101614db661a808505e54dae8e98672a6d31334812536788ba1bc29b2c0f901694d8e36b86e509fd4d8622e8480a6b70a4c1e25359897a11fa95cd2b907c931169ac935b036e3112863cd751d5607647124f778e123dfc7bb867ea00708ec0154e8d883e431a678ccf11d19233e011900287c3233c1f0535f88464c7a727ce37035a335a678ccf10342393a9aec77b0d4e1a6433f8681096e116c384847a988b4d6c0d58e36973f2e7c62281b7037632b29adcda3034a36ca9acce951b9a067c729535795aa104455e5355851209a2870c5b3242a43829a9c165028522e613288b8a2d71e6c8b553518bf61794584534f8a8217029a6c2f124f645429a5c047008a082a354c6a9051a19fa9a4c4650aa5) (q (ReplayFast.packedGroup 6 0xdb2a86c29f2629542e04f8a8aa58311cc960550989ae43caa83d329016613747b5550581a63e62960c52d2581445619c84192229540e15183c8aa030fb41f78a36a9ff157c4f454fd8abe2a4aa7dc32b084d53963cc94e4a9f349ec68454f1845653c288ec3ed223953de22d847c9663164c59854f58d3a131e382871f098d522e308940ca76b1c6ca45513f8e3a44fa921c153248508d601893b50469508637c9420a9e753cc0e281bd19b953ce75b81b91a3945363e7914ca89b1c6ca2654f18d3a1dbc37a8670a9df477499954ed8d3a213aa75c2a70e3e0cac18b4f8f813e1bf47c754e98e3e0c6288ec1792239539e3808c1ea6e305e4874c5e926e1242648487a521d1539624b8588a9c71c7481954198bca5062857c5cf0ba21d4485754918b165242a70c2a7063143d636e86e50e59225e87a88868d2f1c6c34b47498cb611cc3a446618cc20cec44b44958a921f443cc913b092a15faa6fc161028953761558334a9b71bfc801c78320054536392914ca277199489d4a6b82f229aaa4ad4950fb9536638e92c4a3b31dc48ec5053a0a60f2282bc3f320ae414e82987d6a7671dc49d954d7868a0dd408491bea9ab1bf49b3544d8dfe1a94a2654638f32518a24ac347201612547cb513b8a9244eaa69c24b110621dc1c4544da89a1a5aa68c0250325533e03794cd818e4332a65cebb029153162a485d5298a0432a64c78b0496223c3d38388a98f3dc43fd9157079153162688610a98717f41fa941ca1930a8c9b05039825218840b99039219216f29c9c7cd053e4e4a3a0c4d10e814e4e2629392a1871dc486154c1851609b2a5fc4011fae1b7c8f954af8f0210048a254ad8dee2042367c91910021b3c2e054a78122066aa4ecfcf07514c5640688651fca4e7c34e9314a8ab15248c4541f8122064a9f0c0d30e4a4094377831aa3b311cc8ec8fe48fc71c043f153d9816e0c7a9becfef22454d8638c84c510093d8e0bf85e31ec6221c82d880112764582929c4cb283d45863eb86c9269d453e069820a9a3718447ba4c4b8e0a0bba5c8c7670e1e136c2ea4b8da48e0822515c25f2689238e38282f090c719749f047f5824e458211dc78304760dca3f9d47500f11c3e1a693d88c5328b41078a708adf4d844fc85d4811b02342af94a489032ba424089f08abf1e04387925289030fbc515408d9532157ca2a94a508021e7c24085ad011a1dc45758b0f145a2b345a6853f0b1e027c1d88bbf172252bc625455f95325154a52808d26fa1e0420091cb0fb6175c1bc879f090216b41f485b90ee228b457589b1161e26b45a6829f0dfa027c29f858f0f122e340e78d1b156a5274a28886310be22f44638f950ab6157c88683c908d211cc235811d02ee0cfc5b387f30fea3dfc471882d182a15c42b786290d4a428a68dc4250e3e52f468d843d19c52e36575829f14e2529c0b8932b22191206a2a83e926fa0234a528401090228b45668a990e022bac587829f17a222144329451273e2ad4190903089031c042a487d10f3a52b48a786670dc2120454c8b0f145a2d9c04f8473171a52f69b28730a94f529c57554bba24a220a801d475200552e61ad8768a96f3dc4a1e8f68a96b092c73f512785360c8c89354b390de3bfaa58c5fb1455512e2a487d10b0607fca258f6aa95f4de405a54ad8fa215243ce947aa92f00e401b8374a8f71e048e25455a69a5292a05c2b90de14c6e0b0931aa743125c3cc8721240d090612083f907ee28aa9bed37d23ea5292976c43d1a39459e1919166952f1c6c97649078cba1c5c125890684832a5c1fd89e48477090411d82689f2710947c952ed8d4a4bb47bf537d811a52945878b5b15d64d342f08405145a51ec54c534d8e02458a3d0c65b110a220c40689190f4219ba845c7812115467e23993b895d30fec1f68ae8a32f525c8cf50dd854e1c14195934ca09f0634997408da94a1c348f9808d15d62b3451683d116b6523ca5243d187da1dc42a0817907a1245e3e68f71122d3f1e824940b0ba50236046949329490236516808d169a1e242c7853f0f3e1dc457594a50e1a1e04a4787dd0fbe2d6c2eb840502f22a6486e88d911be22f4478905b0ab644342348437293a1eac34e82271efe465c5b44fa58f3623ca046c08d09a252943a0c6051ff111e62128fd2838f1f4438f8fc6811b071ca528b5b135e26cc1a587cf0f3a1e042008fa5227a28b474691450b624bdc55a840914e2083c23c9255259252ac593808d203911e60b78a9928aa0c8c14d92c926fa2c9a0e3d4a50e1a1f3c3b8879f06861e043ef87dd15d626bc5ad8a2d07d210142eb817915320a7c86e88db11b2237c40688f1107a416c82793ff221a0f3c5388ab5081210f421b8741027e161c3ff81c7295a11e45b3919727ee155c3d550dd945a05e42a0870d0f9e50642e08b2709861c7483c852527421cac14a80f706060cd223cc71f04be0ee43ce8343175211e48a78fcb1ef20cbc86e54ad881252748b58b68a95729c45ad8623164d52a6105820701160362a53c40f14e1409e38f9026a6634cc49af54a58fd22db297fc71f25fd528e25e85b6a94312ec2c0549f8b0616042a5849aa93b103455a549b850e0cd2a4cd2e30e654b169629078a92f0fbc1f58a96a92b1d442e654938e1a47ca1e8c5e507a1524647887aaa91f1e04843548d87b2) (ReplayFast.packedGroup 6 0x5cc724447d8bd211f2405c4d72a0912661ae87c288fb1bf404f8f5687cf17aca64431d855e457210cc19b040d066609f80d302471094105411f804200940cd410181a6135c7cb84911f3103061398826801b20ac42c800c81431da403d85c7033501f6228843d0892113c7808f131e4254841f381cf102a030403880df01f203dc68f8f3b1afe01f41af8de502aa086442188452102422405f80a1250a142c5d684e11e66116c23e837681834d2c0e7952105263cec07880c11e7a19640ae8219108a20841af8de50202048c08f855701fe3ccc715803b033104060ae8f3b039e03c410c835f1bca21144108123023e04042ab80ff1cce3ccc71581fd096e149c5d68a0a8183548c0b58f3b01e24d2c0e79521052600bc0aa82191086211c424908110460304a928f33095a126426084b91e823cdc18e827f06ba3b7a24cd26d00f2036401c83071dbe3bac1398041207503069a581cf1afe082c0608bad097215ec03c80170931030606080bf05ea01f440583349047212444e8843210205ac79d81cf0526142c4118d7f0a4e02fc25c807d00f200d468f48238a16549479984ad0a71205621e881487cf10f41f388158c9a3cea1f3c43d2a5a54741f3480b85be347a347c0f719021c7406d43e7887a113c78984491e420d7c6f283e7087a3cec2248f2108a23c0416f8d1f02aa113c78995211ece3ccc01d8a2d12a2196419984bd20d10f9e21e84491e42113c78984511e020d7476f835506c254841af8de502aa0f9c03880f901ee347c79d952f127e3d0479d8c7918ee202c25984a71e7a3cdc22d868f0ed215d4947480b927e3d0479d802f18f231dc40582731dd64a2c3b4845f102a14e441184e121dd205628592dd1759202e6bf803d1e76202c4c588150a162eb4050837708b6138423ed1dd08f924fe6bf807d007a3cec017827f096a202c4c58815175a4a1405092cb1e650f9e1ae8edf06aa0a4ca90835f1bca05540178c7918ee0cd449e871f1a3e0f9c6bf803d00fa24fca988f4104fe3d8436f86ff063e252c79d8fcb096a202c4c58815175a4a1425b8f32aa6340f479d952f9e663d9e27284ad104614ea49fc047127e0764715494b8076252c3368f3287cf31e463b830706063bac020827307ce49747b28f3b0a16497c7b38f3687cf1c0439484071e823cec1f384b52162142c4c5552d81e23cea0a0c14702821e5475d552ba8a22daaa94c7012a4f1de43ee5525897a00ec02280f720d15486a90952386be3792a90c19f0366399c68f951f85be4b52a8ec43d089e3c4c0b58f3d0c96547410786591459547621e816b1e7a192c0b38de500ea11247908a710caa54743038a6313ae155c0cf8f331cce11ec20093aaaa3b29ec3f483c314f113b626486fd013e13b42569172aa3315e429354ff99b207046da54d39f7e11cc9f74fa3813e1bf47d1520f84961c5c907510985624422a64c5430c3e417a90fc1790bbe185490f51738bd245caa3dc7ed145951c61f683eb13d1518e47694630fda2cf2a31c8ed28e2518c5a3547191da1e7c993546391da286c1f687810abe42d43808a8d15fe1f7414f8bd1013e1bf42eb8603265605e459c54598e061cc2a28c7ed2949409e3e99026a7ab1f3ca3d53b587ee51429c5c1b327154eb61f793aca2bb1f449ea4fc58fa23f128a4c6ff276944ee3e8913aa23f1ddc8a450d38e0652027f2c6eb28b13efe3bb8fe499f33efc03c8c57808a149a349c69d0d3e1a4c5bb48ed8fd20e2243ad4a901ee082a3d0c6f525811d2662b8ed11b82070467343d18672534c61f438991da54641e887490d9e1e845b9840b07620fb43c583390f0621d455e8c3f110a220c82c887707125324123944d16ed21d61e3951907a21d2443a86cf0f422dcc3c186ff076217ec1f687d10f3e0de438f83a31542101ca5e829f0dfa027c5e88cf92656434c1e2816f02ce51c21d1c71f06560e8a3d0c3d10e921b3c1f687a1187e2f4455e8aa113531c7c48bc70506561cc243ac3d12a322c5c367c7010d9d1d261e88a370e021fb404686cf8c061e043ee43d18fd20f445b19519161228943a48a93013e1bf414f86cf0e0217ec4d487710f160ce41d8840b17a22214441932b10ca4c5443b817502ee0b2c5ae83890456087411a877f08aa19fa3a4c2bb29f91b3e1f894fc87a31dc43c583390f9a15041e894630d9e178488f8749146e28c44f4877f2a321dc43c583390f9a0ec42058bd1122e220c43a915d071228cc123944ca8c70f44a8c87710f160ce415d9463223e53fc51b43d18a8254643c583390f9a0fa41e8951f0bc21d24a8e83f1269a2a821e8c3e90a8254643c583390f9a518c2f0874907a2547288fc5410f9a05e49e7911f27851b3e2a095190ee21e2c19c87cd1512281414f935102f21b3aa8fca8907e22812a8eca371f4e28c2a31c55f162d430e2fc941c9213007c06c47a1aa322c5c37a847308160ec43b8878b06721f3444288830f42203443b853f1fca430c1c48b570d3a518c5bb47498ee2196c3a484730dea24224ecc2a313b1546e28285010756133c9499032aa331fa4a8c46d191b2237c48c905b0da20f3aa8cd51911db1fb404646cf91da220c3678886aa33545451b83d121ee2d8a82bc6fb20ad545e51b85e516c554563c090b4aa27150429f8b48aa231c1ca3a550f80d200e401b8067078a))))) (q (q (q (ReplayFast.packedGroup 6 0x227432d87810ed62034929866f157a11a4197946691230c8436586f715420cac77f8abc8fff2cbc5bb919f16ad1fd6381836a8f172d8c2b7d51727310dae268860109fd0d86169920c80ff13ac3c094510d2613ac44e87810ed61d4c3a8807f263227444e68ad506c22d8c83b9447162e28dc5798fbf279e17ec477880d16ae3e54494928b07da423c39f87470f560ebc21b87ff079210941518abc86c301fc3c0931915aa1a4c44e876b0ea215041b08b17279e1784847928b16ad0d8603f878126322b544e687830efa1d4c3a8870306c22d5c5bd813f123a167c83d921306d62bcc2108dc70ffe40dc7e590330e661b94902436ba6321e0451b915d165e0daca0c4361a63216e43c0807f15aa545c8ae8b2f0d2613ac3b587530e96163c3c494c90c3e23641b088c711e22bcc89a87ab08421fd21b5d3190f024574597807f15aa1e0c3be87530ea2237c82d836116ae24742cf8a372a0205e49ff8abd0e3e1094640903324c61ffa1b0c8d911e2231c46d905910de1a4c27587810ed61d4c3a5858f0f12187c89a90d7124e1eac093848516ee0ebc22684371eb20ea455e82470e323fd203fc4eb0f0223b403f87e915e501fe27587e909d622743c187810ea61d444e889cd00fe41dc0c692010baa2c5c51b856f26fe0d8426e8473154202cc1d892ca80ff1a4c44e87810ed62d8c2a0807f162e1bd47df94d30992178447788f5204623042e09081034e28da03fc78116c627344e884eb0f161a4c44e876b0ea61d3c270870322ba2cbc448836b146e01fc55e950d265e0ac481388db030a401482c92f104522ddc12387150d1101fe1d8878b082201fa448c3b109c21e2c9af8abd082228dc03fc71916c6132c690862d039e196c9d78aa10dee0a6c19183f71f76201444888db10be01fc22953afa6fe05bc9d7865929222362a86d369265e2cbc0b793af146d4f3e349889d1f7e23d4460847309d61e043b5858f0a7e441c9e7908e9dbf3b7c87e54e5a40a519a9bec4cb26f9519e3a7874d0de2140c93082d31f712dee3a8874b0b462dea349d3190d25514e34e94e2a8231e2486b4d0b8c32283a67ecaf307122b52349c78109d6227434f8b770e361a745a39033162e1d2c3c186932426342c67e53ef81ee0c1ca4d53cf8bf628da685c781146e342c1fb8aa09a171c143954cfd913a13ac34f869d08e613843c09319146e2ddc399871b0e561c145509365013e342c1b087a719f91a4e34f8b770e361a4a3d1c73f0f46423a9b0c61d164941461ea871b20a14c663f484eaa597027c67e4c81884a3202960c09f29a54ad61078f5ea2bb1c0c3c1874f0e9a133460f92c90e3a4ccc29082d322b94a2e2c5891ca42f165404651d191ee430446d87a5101a3efa8e6c6f71f75467e2c7853f256946162488520a0a31c1476f408f88e61bd4382874f0e9a4bfc19582a70986023c178822b012e474488f4f9f8e2213fa275d28b09d53d5e8e692c0942f45dc50b893690931b4c4244afb81f2094250bc3fd2629280623986f322e64ee43eb81ad037e4ddc8289080938f0c8417e494b9402285c2ff8afa827b539424b90f3230a04f480944eb9eae227490b86f30efa1dac3a88b4516d62bc42758b61146a0fec2fe87d7127220ec4e38b150e0651142688601129629e4282816f28a5271e44e92170de61df45a285fd0ed61f5c49b88a3101a1384239911f0456271c54f9315013e3e7a4e3c2ab259513ae3be8b45113a485c379876b0bc613ac3eb83fb146913ae3be8f5715e2467c53c9217168a178c2a089c713862274379876b0e9e24dc49a892f101a228c45e902328222cb438e9319153e0fe49b08b15099211cc7a0911f210213ac277855b04fe056425a80ed13154d863be874f242e2d1453c9411165a1c74962c74d2589467e90b877d168a178c44e86f30f92196c3c1876b0ea61d3c51a83fb0fae24dc4979023233e2c549b08b2d0e3a403c99953618996448c0b7937f265e2a7c7dd8abaa6331c149bf8e8902de130c9a74f57913a485c379877d0ed60fbc7ab8b4516c2178c3eb892f20463e54a0b8a79146a05e4a0c93cf27fe2cb458a936915754b762ab8dd68a3b1bbc28e831e9eaf1df43c08f572a561df45a2871f242e0fbc44e86f30ed61d4483b8a35162a519c3eb8937122e543454f4f578efa1e04a95921707de2274379877d0ed64c9c55d82a325ba05bc9ff905b12763d5c3eb52dd913a485c37987c90cb61df43b5875112962c542fc87d7125e4d848d58b2ca5971c149bf83ff26d94a2e3f5921698cb31942f190bca50b0fec3eb52178f021df45bc52078c2e39228aed21321a543963618732a14f1c7490850818a8211cc2f0856094471c145118730a0f71d443a58588a09b135c8d581fd26093dee23993ef223d2d4e2c68b529ecf05bc7bd48ad8f1a22b246ec5ff11b928062fc85fd14013d5e2fe8a349e8317e47df84af0fad3cde2499206879b3dc43fd9157079922763c1877d113a2dc2799d3330c1d22763f4889c9e031c7c7e24eeb89a2175276fc3dd209a4db411b9008990345ac90b8f5898ef1ca43784a0b8e06409a4a5c6011ef524fe98c8610913b1e0c3c08b7283f710540fd48598d6a1cca424c2bd09dd211e3c091ca908b14b426290e49087022c853482b89721272413c08b0325208e37f907a9043007c0a14815841e) (ReplayFast.packedGroup 6 0x2df45eb84e517a5467e5998b1d0c3e2ce2618cc3117f22fd421f8bf2a313198c33482db22e30a3412251458dc21ba403a8143091a148a5d7c6650cd209a451987570dc21ba43b187650cc6199c4f58a35129e25443618071097613049188523141e2ebc05d89d703fe3e5c7e58583144a27bc50f824b0c3e30b25d7cba10f522eba896c721092e4a326e3cdc716d5445e10990d7842e275a7a7d0d70c9a192c7a750d79d9a191c76450298fda371e0468b3c856f435c210879d228e0d2c5d494af1fca1f4c6e382b7001e46247bc826328ae4cdc0b791e51a4240a48a2835d21fa4cc412391710fd244b455e8b63168e2ddc14d87172a2e19743c3911729aa2c5a88bd2c90e062cbc8918a1111b61bdc82c8b73222e1a228b8cd2116f24c9c5b08b75153e2aeca17865d05361bec38b8a1126ce2cb49648b14966f54aca2887eb16f10ade15b8189266d284632e871526f9095612a85dd142217c459b486190c221b28b1c6d725b1451e210813f237a451c3f489c4a28f451c74684011399451e8a3834b001e525c8aec40122a727143f489cca28f108409f80151b8e40a4144826900ca33aca5451358eea3d02896c4210fd252fc550510b897e4ab286bc421027e46f27bec70f1ef9432635f86c100f13d367a98d8f0a1e3d3285fc71d009601142668522a037409480d509d89721482841d30d1f2e4c3a840c6ab2849414601c9274a08b003c11b94d697072e0c8eb5037808e012c2c44ff79ffe1f4400787690a9e47ac0154ff5816202d4382926091ff041c896487980964a7a401c7190672102c3c8824b0f1623e447f8f71100621e461f8ff71fe9225e1f8809f112e2e3a3d0c5ed0f41400e0ff925a9fe7084c7674b8f87e2442a486c24727b11116265890d171e1e2a116c40f0c4608b426582a302fe51fc2e184452966236a17dc71705f53f5637d83fd0fad3f2e1d281ff07513eb626594c92106146a684c1b31a113dce0e98d7e9eaf150c9bd48c3914a230a77fc3e922c51e2e3c6878a9dcb003c3e886e909ba510276fc7d12892175215ec54f0aa21b7415e43d18f1e0f4273dc4d9019e14a2640c88517a116fe31185be923b1d0c39b873d0e8a1b1a48bc6650cc61b0a483d08709a21814a1648f187e61bec14f8887127217ac0bc87d70e760f3a2f3c6f50ee6179c3eb48c38cb61f3414f94ac9023196c37a84c510210bee20b8c3f04962f0417d489d8522091244cd261015d22463a990448f4713243d1488b801e46fa41fc83b1271201e2678a0a8fff0a6c19189068f4717a42df91711ebd1e2e38a8ff28f031cdc3eb477d89b6119a3b5c3ff26fe0d148a39381217d023e1ff808e8e9b1f449f146ada42e2dac2c68b548d27081c045820a8adf54044fa83fb15e513ae0078039006e0dca23ad0a1213911660078069007200dc033933e8713003c1b792e906e90af626e84d12005023e0078345292e023a060c041018109562fb8a10845b05fc2658fad107e235c7b885c30e8e3f520fdc3dd23f5023e76f937e801f003c3be878100ff4c9c5a3400f89d61fa42758781011e2d8c03f800f0c025142007c781001e2cbc0478b630ea23dca03fc781011e2d8c0078b2f0ea23dcc3c0807f157a2c5c349889d1f7e23d446088ef118611cc0078b2f011e2d8c26b84eb0ed6175c3d1913316ae54245bb8099090a405a03fc781162e07ec0b78693113a3efc47a883b001e2cbc0478b6309ae01fc53d87511ee6175c51b87810e9e1d3497f820f123907ee3c0800f165e023c5b187512355026638b8686811f1e040078b2f00fe29ec349889d146e05cc0478b1727ba3efa047c71d0e9e4b12007c781001e2af40478b6300fe29ec3c588df108202640fd8a3682fb196c8e6409982e628da007c781113a13ac0478b6300fe29ec31191d1162e1c0c2658d210a16272c4e689cf13a21a4c32d87830efa1dac3a987510e9e1d343a5871f0ade40cca2c878b0de20cb419588db11b2237c40084d31542203482c88f1107a1bdc9fb867108e211bc115822d045e026435684c109762ddc3c387150d121a1c40887ff048e0a7c15e82a10b0a4d141148af31116401420f80fd020e2b54007939b0762226405787ab08ea32a204cc71f28b20cac550832f065a40cc5b18a7b139627344e789d10d8601e4978814b200a03f40be8a372a2e05cc1fb81c90132201a0beca7b041e28da047c78109d6023ca28417b8dea3efc2f68f56811f1d4483b878100fe1a4c275889d0cb62c5c37a8fbf08e6131447788f5011e2bcc1c4889112522af40bd829f122e2a820bdc781157a2b543e68f950a1629ec3c1886316ee3d64909817b07d252240b88a3682f72af456a8b771eb212141328a7b1396273c0bd8aa106562dec8d78e7a82f7103c1f5910d07923b940be817b0e8e0cfc22c87f704a92dee382915292531f34864408f8d2622743c08b171f7e23d445288ef1186131423986f50a1601fc53d89cd13a213ac3b58a370bf641043d1942909de2a8404b870507fe4dfc87e82ab05e23b7c04790c520a21c4c3938abd16ee02ec343850d1b2124767af8aa091231f3438e871b0e3e2cbc5bb8abd098a0a8c431466f84420ae22b7c781165e1e0403f8a7b0dce1c0c44e87310cde224443688d70add19be38186e70f021cc403f8a7b1a421bbc14c866f11b615ba337c7030d26)) (q (ReplayFast.packedGroup 6 0x1d943a783e92a0622144328b7d16ee495454e83230dee0b1c11591e496fb1994179866905ea09bc22084271842092c5e58c58888311049bf844124f21d9437583e523122ee4125866505e60bd45ef85550e9e4e74200837318360e041d88c2f0cca26fc2aa87570dd21b643a787bd0f7e46e491780f901ee48147b78b13020e2df260dc66504962ddc17982f517be15543ab86e90db21d3c3f48c2f0f7a1efc8dc922f01f248146208b1297730bd4332866905e609bc2aa8c1b089e2fc2220c6650cd20bcc17a826f0aaa2ee460d8c2107aa30742208bf097730bd4179866517be092c4df8bd3085a29dc519820f17f92e1661c8bf5036a2e149108bb8979719943318b6f05460ce437487630ee61bcc82985d70b9a0bcc3328b5f0bc62f2a62ccaef04962a9a628ccfd168d30be5ba8ad304962aea616c07500ee0f12615cc2b143628dc2f78a2c985730ac59e85fd16d930ae2fb85f1168d30965e9932e8aab15548d64c1995ba3016562946316892f7e4bb89c1049625c25e9c18503123ffa5e2c77717a515565e28c230aa92f2e5a0824b158915565e28555179626bc4d98fcb078643225edcaa50826290a5ebc3ff153115565eb855517962ad25ebcbc50f720bcc6458acc8aab2f5c333866325262f143dc866505e619a414b826b0d3a109c2aa8bdb04961fac8fa8b7697b730ac31a8c2c8aab198c36c866516d22d9c59e888f04961ddc8f988f9184a30ac5b68a2d0ff61554379928497af19941798669052e09ac5e58b69156a2b34208922697972f143dc8c8a978b1994331829705e61b0c03a83c497772b0457f8b1511da2b622b4c3f5150d0bce334866305e649542b4874f18a209143b29279177647945eb4bbb877615a25d3c0f9172b49b47dc4b7f92ca25a48644917a8f628d2482c7ed146915a62b492790db21b843958585098219622b4d2790dc21b642b4872b0b0b0a5448b45698dc21b6439584c124a10e56331866922e10bce8d68c05072a0bcc48287650cc61994334874f052e1b0c03884bb098249e48c7856916fe0dd22b4c9d10dd61d94910835f07ca1d5c3b192490ade2f2c2c28c6318b615a45ab4395920a46bc179839507761bac3b286630cca2e5414b86c306be018c910855707ca2f7c59b87e915e22d14617940f14692e561af8c6d07f625442abc6eb0eca48841f2856e872b0e542ab82f3120a473407c8b7f85be547c9c89175080d155e17986e10eca198c36c86690e9e0dd48c7872c872b0bcc1ca8c050aae241414b82f30dc2198c36c86650d860ffc0388a1922ea4e44398455785e61b8436c855720ce1cc22abc2f3072b1b843b286630db219a43a78375231e1cc2179d1af0cca2dfc60282f30aae0e5494c8ba6872b19a4331890516fe0edc179824506ba2dec1b191af172a2f1463681bf08620e525d3c6e90cc61b642818ba7264e0fbc61745578db21bac3348663120a2dfc60283b705e609141ae82f116f60d8c1dc91af13a22bcc55e9071081a155c1f68bbb072b0de45e28c7b072a10ac5ed81cf23052eee3348663120a30141db82f3048a0d7436c86eb05e20ee44e8907109822e1e32c8b368aaf19946368bbb2532130462c8c630aae2d1a179c90516fe30141db91af0dd2198c36c866505e6498c1af8c190d8612fc281929f15422bcc58b83eb170e31642728c5ea53f1ba436c850324ea2e1c62c8c5f09ca4a2e3f48b14a4eb0fbc1fc8a8698332e5460c8c6d05862a841f78a86a4c70bcc3b2874f06ea2dfc20342f3920a30141db86630cca0bcc36184c10cb249466458dc6985f1dd43f48b71162a2f4e3798f40974f2bcc42ac7e915e10bce37586d905de0cac5bf82f3120a0d7c5e982bb235e0de45ca8c19185e2e9c5e29191043a21344c08855049a49441ca8c7b081a27d40d98c12a4a30de43ab8765075a2f6c21581cf182944d637b9134a3d72af4604c7e9157530161dd890496ff30145bf4bcd979a2592602c9050776454c7f28bef041e30068a28a3697df29ec5dbc7e914f12dfe48287570eca2fbc20f8e8d17520d7c7e58905235e1ba433186d90cca304c5bf8bb7052e47ac36184bf098230042818c09180a139457f51eb877e46e27e5c6e10db22fce197873097df24148d786630cca3f2c5f7807118260eec9314bef85764e448f5835d16fe2fcc15f8beea3d72dfc5fc82c117e53f2e7e58905146e0eec8a2c7e914693f2e48286eb0db23f2c1f483fb15420bcc1b18bb7037e2dfa7e5cbf907fe241455083bb189f1fa454f4905920a488a5d7c28b04d12e6e627844f181d24165eb91eb24ea00e492891af0eae1d9433186690e9e4a2c1b8927917ae0a340b08107048a41c47ff832b120a0e947e5813f085644f40459145175e2e6a2dfc4cb0b7d2ebe94f8c1317f20fec5d7529fa53e113c61c529f88820fec5d78c5297372af453d8a37165e083c5cd528ba31249e637086d90e6149d63ab874f0f7a00e492887570dc2198c36c86690e9e1afc360889d215a1cc403c8c7d17ad41c6331866900720a3483882449f971994334890f17ae49443ab87650cc61d3c8c4918f06e2041c98d92791f963dba141c283233147ae3b2874f23cb49241b951cd8dc21b6439651bf937e1a7c4e251af8d3a46b637086d90e552f5e3ab87650cca19a41d3890f23592f4e37586d905de0cac198890496fb) (q (ReplayFast.packedGroup 6 0x3f9c3fa9301093630ec2db451d824601e401a803b0a3a267c4c390d31016263c4d386190fea26ba28ec12300f249b4937851d09c2005ca6d480b933e187c4c7451d824601e4275851d002e127401a803b133e26fc4db84731772269c405898f090e348c5e6809f129d2ee630f898f01a6149a28ec425002e1c8c7ac826525fa147481244eba4e613ac0918079177230f44c78625133d30f61798c318f3a003c1a1874c977349bc93684eb187a13ac26b872524de49b409180791862005c0a18bb90baa064c746841f07ae45ac24e8520977349bc0a184d70fa21d443b387591772089c9e6928f0cb12ee63928bb8986330c44d7861b133e30f67b682f30326003ca2a4c31931e18744d744eb824601e4936926f134e13ac9398999139a1dd42f1819522ea25e420783ef0ab3505c7b1892f22ad13ae939812300f2269c30b89af024601e461c926f24da30c40ce84eb134e00dc01d927312f226644db817f081e39846d4855908e63994303898698731dfca884c31832a45d2275c12300f213ac4d34c2f801e0d0ca4b44eb89d6048c03c89570c42267c3ce82f327aa306e5da915289d7107c09180790ea21d9c60d89a712ae25e430b8623135e263c4cc84eb0776454c8a690b512ca1a144c34c258dfe1a0a60dc767024601e49378c1b256213aa60dc6dd0dca1d8c60d8bab0e61306e091807924de49b420f819d0ea21b74a3a86e5007626dc4ab89a712f205fc311898f18de26644c384731aa607cc6fc4123808a012c09185271321048e02280471836048c9394c218092011437786e5063d30760258c569837012c02386230c4a26ac4d0879d1fc51fce00786ff0d6e1fca25bc4b729ed304e0c28353265d00f6016803d24812ff62078aa697f3003c1b24bf585a643ea5f8c6f5239d2f7e3088eeb0c152cd659a8f470a1e3d1259ac5170a263d0a12ac2550bbb177459a4bb9a0aa148222bc4570911216e42d812a888303dc2204599896614cc83a85989743040c9214b7d8dc21ba429245618a7e1582583c5d70ca11d3e855909a8db34f2c7dc45858bea17dc5834555951e027c58044bf8b32485c2cd4441861248c21cac2e515ed0dee209840b149d0bce179855506f610f45fa437b886e0bce179844124f10bce179837b0db21d3c1f487df072a2b52220c55508820dec17984bf15aa2df45dc8acd174216142608c8a97430bcc1bd8bb9159a1d3c3318acf0aaa1d5c3df922f18fe2e84560847315892e862aa87570e9e1efc5be82950d7e48bc8c4876517422f7a5dcc6d90e9e1f745be869d05e6198c1bd8acf24aa2a0437b8603216a2b2c5608ac5258227ba5bec2f306f619945688663159e15543ab874f0f7a2b4c34f8c53089e304a25fc2f306f615543ab874f097e1ef4334c7e915a512fe179866306f62b3c3b986f312ea25dc2aa87570dd21b64333874f0d3a0a543f587e9159a2b4c3df8a03158a4a4c9028f4115810e561fd89ee86f749e41ca84bf06f619a42aa837b05e6109c91446698656101a1bdd279072a12fc1bd8b7d166e19a455e87eb156919a63ab874f0aaa1ef436c805b05e619a43758bf113a22db453d821317722fd25f8d09f0db23f2c3ab874f0aaa1ef43df91890eca46e45d0c16906e52df625f9279072a0fa41bd85550eae198c333874f16fa1ef43df82950d7e16ac9498bdf17422adc7e5906a97bf1ba436c92050a0649b40574ba18eae1d3c2aa87bd0d3a2e8455e8aa9178a2ab25d0c5550eae1d3c3df85ab0f7a0a5434e86d900b63f2c1958a0316fe27444cd913513112df637086d90e5612fc1bd91eb24f2161403582f30cd20e548c485550eca1d3c3758ba1089e0dcc47f8b7c974349e42c284bb097e15543748c3d188e310c1848ba11f32143c59687e9165d19a63328669050e09aa375cbdf00921b84375842320da2f7e3b28c249797445c3144bc7a8764ef44eb4b85853e414a25fcb85072a100492a855505e61d5c3b286630cd21d3c25f87bd219e1efc360889d06e605a492c926f1f96109c5e344bf880249541f483b115e22a7c51a829f17a2221443291ad24f2198c5b886f70dd21b64190858505924e7c25f80970a062c525c2c3950aaa1b8436c8c3d0e561d3c20082f3084e49542aa87570eca198c334889d06e63f2c5c290cf0f7e1b040b4926f24b12e161798b85084e155437086e90dd62f2c5d083190b0a311c25d85231886143c56d8bcfa8c62cb25e5c30924f12f1e2278bfc97731d5c3a787bf24462fc419790c9070205945e34b858cca19a42abc28b04d50e561ca8555088330e42278bf8872b0bcc332874f0aaa1d941b78fb706f61b8437586630cd20e54030804512e209141958318872b15543b2874f06e20dec375844107ca0e543ea83ef24ea155c5bd8aa6872b1d94375837b08820f943a7855506de2ee45799255072a30c2220c441170a2ee6a3892552a012e162aa876509d60bcc3758b85154e0f7c5e9842c970b15543b284eb0e9e0dc40848fff01160bcc332836f1f6e1b843758319063e0e5492a8af3146e108c53d88ff041e2e145bed22b17e111062aa87650e9e0dc491083fb07f227ac5bd89e886f70bcc332866905ea09bc22084271842092c62c837b18aa0fbc1f58b7724aa2a721bdc6650cd20bcc17a826f0882109c610824b0aaa30f462c82a30cc62dbc1c08bcf06f6) (ReplayFast.packedGroup 6 0x3c0324807883e2e8a139c2732545199e333880682330d3c08c4cf5801e444a671c00f22010dbe007836e86eb003c1ba4371801e0dc2645c16702d21f0a63fc777262931ee1fb932a98df1c949674235801e469a10ec21d046931b6381951a98c7150c81c4c398eea3d8a60dc2852679090e385824298171e6c99241058f96041254bc7c928411e0e00794d68cff1bfc54b44358f0619fa219c43308692fe63e89306970b102c88e4b8388be4a4a07fc2dd25a902fe0f9814d01fe15ac05f9244970310f421b8e9896ff4594a044a65875a0e94089932294bf00440c886e509ae51b252ec1d31a91296e36b86dd0a4527360ef81f11c1127166728ec9137f139475f49a78096011c2a492cc9333077c0ed8d4a8c8719143218eca931f41dc83084b90ca5261e852852725ce0eaa47bc8f723a63efa4bcd25d0d1d25d6a719079052a1c0c38e84cd274a03e4179900f204e0cd24b7c169249625bc3ca85ae92df05a4933924a92cb101c1eb8373801e0dca4aec95d242e2dac2c68a6492bb297452d859314bd255e38191f691371abc605481d8a1652ac30a8a6c891303dc86880d7099a4972096c1d1025902fe40e889b017e002c2444809805a03b4404494f8f2e1f02487c05522b60e9a40cc0d30e4a108c86a413b80221c943cc84970d36541473d826120263de409d85888d0700bc0168ca28bcf05a45fc45638776003c1a590b906e60ffc7e7455d8046009c0cd42198e220ab405582ee81a307fc9c6406b801e0d241ba406982a604b2033c2b301a20252032c4011f09016e2b187390ab900ee8118f951f5100e6008807920d20a543de40378dfe1ad49704035a23a2224874401788c24a4200ac3a7121e0ea2009c7750bc642f49a7401180b625bc008896506460052008c9cd002e1be402d896f002225e420683ef0546004c0338065007601a4035910f20d61dcc4a785ff20a60ce460d8974802f016c4b78035007200ec4c3801506420c8c4b2895d135e0bba00ac01318362734008897907de016c4b7801500d2099c10c897505f621fc4df4011939a1f24007805b00ce019401b8035007200ec034806b1f0a0fa41ff896f12ca253c37d829b0022269c2f585e7130e1a0c835865b0ee61f5c49b9253002d179e007803700723e144a789cd0022269c1ff896500b625bc1f493b510ca24dc3f485e7138900464e6800f006e00e47c283ff12ca253c02d896f0022261c9da8865126e45dc4cc4011802200d401d90d2802327344c7801112ae261ca22881892af016c4b78719001e00dc01c8f8507fe259414d8323139a1bec4a78b810f9200d49da809f098a2e0a008c98f0022019402d80d912de003c01b80391f0a0ffc4b28323129e2e044ab820f017635624e6c013139926be3778502901f150c2e043d188160f4222cc1b3033e332217dc2a305f5004e00989af08b21fb44e2445988b2266200bd0d3131d004e00992bf101e1c045c28b7f109e47dc00b4b7f901e004c95f89870dea1c04a938603134e253c4cc806700ca1a74a69809f0abe2dfa00bc05b00ca004400b803b00d603644c7849b12e52cd6125878a92e72cd46c18d850a1a3602407cc3900d2019c032806b20d5004e61c806700ca01a4035906b0026016c4b7401380b6004c2af8b808027004c191880f108d1b563e586d4901f0bcc30186070cb630e43e78011002e01a4035870129ce137c4b9869d0d861c6c4c38999131e269c37886f51f7e1c6426287cb0532203a4b9c97312c9004e423860700262e164c384731331004e4238603006e00d40098011007633d46e58b850802066c72881a7129d317e38e91e098b7003c7c24c598ef21f7a62bc5c90335315638d908092bb1c0c382895c82471d6c00787010d56048c8394683807200ec384868298a71bcc3ba84730bf24ee2623c6fd20813106123887e985f1e4c35587ba979b00fc85b4ba3856245d41a5901f04ca1e6c9798ba28bcf019c032803b00d201ac2f3875d20d52ee66de8ce3034e39120f2c1ed03ca383a5dacd6903d235025c2cc2f2a1d26de71e917d1c090f2e1e585bc909336fca158e468d033afc9fe8dbe8a3b17f4a0e412386aa1f7a02dc9990246016c22cc94f0abe25941fb8c39136e1ddc5da8975001e00d401d91f50e0225e4a938bd1053e175c4429315130e181c84390d3135e269c4c786150a39016e0918999139a1dd422c89b7179a016c37983f90e06261c2fc84730fae24dc40688a3223e212498a894e8a3b15045e88887100216f40bc894e8247019c032806900d61a0428e8123001e27144cc9153205230e4a8a89b7130e1c048e887dd0c06269a4cfccab1b6e06846d3485182b63742405c4871fd11a0610c915d1d1914764ba8999138a23b44bc44eb8df62e1222cc03b0eb908664e2897508b2518c1a289788247048c03c899909d610940918079002e147409f82191772267c34085b71016126c7f3898f135e18544d34681884a1a041a185868d03267c2d08017084a04fc620858b0f3a00e401d82650936162483d8fe70a7a21443408987136e46fc4d385e118871ddc8474c418f3a0e9c02a876704ca126c2c44bb98a3a06642754219824601e401a803b21a649bc936812300f213ac10c851c9017089c13287b900a908668a3813f084a005c01d880b0431267e3ce813f0b06527c3b394029017)))) (q (q (ReplayFast.packedGroup 6 0x5c60b8817f144139f65c78a71169a18845ad441b82e2187420d428b80920a2c03c4dc38eee3e0c9bb4d15a0fe1822684c1bf037237024b6c6dd0dae42a24a2c94519ba3a940df8db8928b25b40da8944994b19343258f50974b191c79e4ba39a2a37740d98eac8833106453846d587e21b5220cc41915992e3e5c7861b0c2e2d225c7ca6d0c2629a220cc41915d5297e3ca94a10f75296e52d8f2d0c7a3a9a52dc6390c9a3ab24fcc61d0c362c824e1ca5914e218645344475a14211d24dec9b50c96193479c49b59d6a191c75949a3a4da49bc0cd49979bfa07646ab499380ee01cc2d7447588ea2d6a36ac29f0dfa1b5246bca81082e29f2385cf7111ae05e438585bd0da641b24c2c00f068a100495c498385e653624bfc5c9032925b66848dd692c3094c7e788e692bf0d1c122495b801e0eec3de494d8eea45824a4c4db1dc90e261c4800f00e60a3c1b2837091cf0d0c1dd83729143228447388bd23b1251e05d8b2c928b36e40dc8cac9283099c144828b0f79201e73e83811bfd099639182b1083e09948ba8807268a022c18f48f585220a5c1b948f3865e032c52d873091cb2d6c469c7eb16c5233681284250dde3d8c12f92f2915f456456648738d4a4a5a434c26510d1216e3ce879b1f5512a6004836f068e099a097c03f025e12a43fc406982a6166c5d2806890370f94439876506a640a2385c5df25dd15ce1589175083e308452f40bd8cc61dec3b4400d8e164b82004c34306dd001e13a800d103602f4003800910b511160b49286870f150c2228487070e15ca453c3ed187d21de10391a1040921a6390928d0926034c212831f05660abc387802b0272500a2ddc4c90bd216ea42ec28d06dd20de3bd87bc906705e45c7456d8f26315435584850f76162c2b644b7896e27e4241857e8fef4f9489147478bc6132c00991230d964baa357cc71249a4e922b0c7010e5513663f58b76895f41e43044499850a204a1c5c7ed165909ce3f58b2e84c709743578fa4839b1c048fb4183852a0a1c479413d8f361c84a0a912d04c604f47bc84d921e504f63cd8721282a04f202dc0410fee09ca028c4cd240a03dc7d58522805f1bf443288a3013e3e82001c02d006200cc0178dc5194a13e46e140018932270c0008003006200cc4a689b507f617ac37987730ce612bc246400380061ad44cb88692252258a027c6b5225101360428192800b19ec1b9400189320004001c3fb1299000624c8001129a17f44cb4001929a12644de89970c5a000c000804d00a200b4019802f0eea20dc4538937126a24bc49c880d20b222f443b8f95107622bc02d85610396073439f87470b36083c46988cd10ba23944c08833025a060c0028051009e113c21e838b2a060f2412686cb0d9a1a247fe86a2914f1dd43eb86f9130920de016802f106e072c0b791ff134920de3ba8837117a22bc29e9077134921a63ba85e3208243ac85d44999396270c24c88690e021de4a9387df0bae180c1f4855f12822584453840112b5229e016802f02f2414c83481ca90d312642af895e893323d495f952923e2175c30183e9128a4afc4c291f107d254a4301803110d2251c3fe89a3006e1ad424c48698dfa47c41f4802d006200cc9ef8ba3114e21a41628321064626d44b6871f250125160168031006600bc4bf894513261bf48b988a7107a21a40e68451058923d64cb858b006200cc01789490eee1bdc33988f51182016c2eb952892934afc84d858b006200cc01789832a5247c42eb83e900b6252445e8fa2a137162c0168031006600bc4908fa70bae0fa402d88bf10ca0b141908858a11f1bf48b9508386661cca840c705191240e4427507b8d3a1a1a838c6b513f541b63a383cea0d320dc2a088bd115d414e39d8739005a00bc0bc81cb246e20d2820c541115d3ff601880330ee619ca5accffd09dd1d3e1c091828dd71d3c2c28b58802300443754bd380222f4a81cc01121913fde0088ff69dcb00447724879802221e27bec0111ef940d6008933aa057004484141fb802207ea09ec011027904060088100927f004449f4cf9802233e2814c011227d125600884949eef00447bb470f80221c3a7cbc0111f2d2e460088b90a03f0044a254fc780223f1a809c01128ad402e00894469fcb00447f244fb802213ea804c0112671401e008902aa00b00449015001802240d27ffc01120153fa60089200849f00441274fe780224b1a7f1c01120d13f7600891fc9f9700448fd4fb5802248927d6c011200d3ea600891a89f0b004489e4f7b8022464a7bcc0111ef13dbe0089000877b00441de4a038022280a7aec0111eb93d8e00890129e8f00448044f4580224012499c011126500ae008802a80f3004403c4f418fa61f440cb4eeb8dfe091273dd159085139463ad87be9c8b024c26f448d8ee63f7218dc0110ec20d4c1a882ab227d04ee38e813b0332409406986ef06360c7c293832d065e12347da8137041537e63b187590ebe1d44a654a018eee28026e8c7e916e1372e30f8fac818300c40604d858dea50a223ac62d08e931963ba8c64843b010410e4d83a85e545a631c79118c5306e0078c1a9b031d7c2f34d598fa644222c2c5df0b09354e3b891329a47133491648ad8e2a22b267ec6f529a52e8e37a8f7a89db17a427644a58dea4daa22bc4a508ad019e26c806680cb) (ReplayFast.packedGroup 6 0x38ea1fcd3ad13b60fe44f94c498e220b64378445988b231227ccc4cd1f31328630593629237246c42481a50376328271ac44908863a2a161ce35058638ea6f5c3091f912e265c48deaa1ab333486a8eaaa20303e401c50b58b0a21227a8c0b105d649825c4cb89226636ea77bc2df26c93af63b483550f792e265c48dea93bf03dc01c484993be21226f5ce6d1bd6067c7644b89836e06946d64a5da2023af452e8b889c6750d42034de1887a113c77b4dcd9ce207447184da7836e06f40d28da693bb4bdc53781951ec627726c8ce0d03e2359a68ccd19036637826a6ce331b223532669d30d119d001e0a88006935f1b7c4d744d389a60252666ccd3199a344c0d08e5c9b4706c40e28cc699af0a2c18880fa99a7068c0de8cd2994f3edc7a88372950b0fec1fb8a84960b335c58281bb036e329a22ccda308b206846534cd1833e06cc6684cf7a16a34ea582ccf7036637324afc37112be0db2375c3d5080d16162c286eb0bfe17ac582513f855240aa89ec2a9126544d60d48e46a26706ac721512f849e0dc2083c10729bd44b6031805f0b5d448e1b8836d0eca0ba2003c381000d10fe74a8eab087e3a826c8c1dd1b21442603b9108a23b0d1c1b9511380e201b42d9510980e616ca880cebd1bf53c462e3860a9cab12f422f92a69be305940a24cb388723c42614cdf103ba074472a42e185c230a24efc91b1b5e0684659499f9b7606fc67049139226267c4ef947d1b41368e22c8da29b4b332c0d98da4a1e706d40dc8cb08dc31b5c37386e102be0bba666c1bb034a3332875c2951499334e0dc8cd2a1ab33940d68e469b6733040d98d9a99af3a5466b8db2815702ac05692b6a1970da4177509f80f60f54a5342e385a60b8c3784cab9956427c8658ca3038a36fa655ccab037206d40de8cb299574e540db81bb1955432e0e1938b19c9427e66d938b1b6d36566ca909ea19312e424f50b7834e338285ac1b3036e327a66bc1c119ad324e14f8c92a15f196c32e8b6e9e870dec52442e985d24a92760c6dd282512c625884ab1e85358e7658d630a2e3b0284fd09f1b2605446da50ab83b637926ffce8f1d2e07d46ff50a980464e8a4eec08b0a490bde4ee82f6a143079c71d4e218e1e0ea269fc1e11a7d386e29289b78a4e135424e4041807e010217bc9b705ee353c0f88dee9be337c40eb8e1a9c2707440ed81dd1ccd37ce71081d71be536560aa8d948083010c0208e12994b18f4652485182b2214284fc15702aa05347004a4d808a293284dc04900f1277617b89dd03be076c69f40e9851a0a4c1b640e181d2426c070507fa0fe358a84dc0ed01ce3262070cce101c2358a074c0e901e2038c64e495b8f2e256a83fc9cd1d6536560ad814f1b2941b602280f500f141a6146829306e536661d48fcf0d4e08ea69ccdbb1b32076469c5053819603ea81fc4471de9404e39194149eff3d447db83749c6707840ec8e329d2307840ec8d9c846721e411983c4828b043c0a24e6f83fe3fb2647c703207d301e3bd8f7e97ef184c512457f8ebe1d5426084bb0afd2ed630b9360945f05e44f74a2995ca102c565481d903a2962510ca290c9a2882514cc8f0c7a301a510c6391821285615f8e7893ff339c72481ad1d5927b61838287850e099a4f2c34b2025244e4cf81b91225277e0d481ad1945267e5fb899e93b327649cb49dd9bee38f40ec8d5085ef0bdc0f581d503ce350217bc9b703a607446a3400785ee001a4ecc1a1033e27620f2c89103ca07440eb8d4a93b3113c65449439d2239ba448c89103ca2ed2448cd4f1bde07cc72440bf8a2e02fa091c55f068627bc4a1834320d241b43a987010fbe0d541f490b5112241a4829834706860d143ad8337024600dc3df87bd0d3a155c4ee89d913d6109c1e48ed5110a092c40689fe93bb1b0438f8731065e25445014943912241a43e683430eb61d4c83f894313da27948f88123006e2f441aa8a29144e221444187bd101a1a7450983370ea63efc3bb89fd224a421c2a08a20928741fc84d948f0eb61d4c8f883550f7a1a741a189ef23e20fa444880370e0241a4829834706921d9419b8761142a0f245e8829912862a6c4ef89dc942b22144068a31140a3efc50d49ff945e27fc7df8a14a13741fc091889120d20d0c51289ef146600dc4f487010f9a0a7c5e8888514621bdca328a0f2666422a4efc9e1205205ec4ef507f868641b4834489186b62242836c9ef28c628d2829d05320d30d144fa505388160d0c4f7477d83361df401550418a86432ca6447f98b421962095c7f902553ff600786650f3647127f0cf451ff53e962a186210b792e862f1914b1fc242ea0afc00f297102fe07080be80d3040c2598ba1242e01a20acc15902ba057c6da40d5803e04e406a41e583a607927d1c53f1f053e8629f8c429f0717ec6214f718c0642ba732c53f0f2244ba667cda91c7a06cc6674de39d6e378c0cf8e6491af235c5434f51844a09aa79eca7f02522a3a75ec127171207440ec8d5489d33af42748ce09cdf39243268e6e9d2318e431e8e429d03358c74082f71d213cee5e38a4e9e7306940cf8dec9cc72a4c3098a90974b2e9479d4e619cc2398c2728cce9dcb105c5604cf98cba2b42571d31d19f129ae0d381a11b71293607b807893e31a4c0cd49d382e2274c5358a4c82e305c44f8817315c5)) (q (ReplayFast.packedGroup 6 0x1bd40bd889f0d3a24a4395871f1571449656c8aed02f61a741aa9072a0d71c04398488f8bde54a438083e9111e2b7459e8b390c12286c5179079163928be0bc921f11be416c9ff90311559223e2f787010f2a1f3c2f3888f15d62d6c5179037983e2c9a517ca2d2832237c2028d9920b62a645e88acc911f17bc3808c172a521e543e785e7111e182483c8b2b141e2c9456d87cb0a8210146cc8ac306722e1444191250eee44e4594488f8e02223c2028a2e9ff31c048184a2f982e0fa46cc8a2f16be2a4c565871508162f44442886f224e40c45594a2fa8e6237c82d8a2f206227ac6f0cb85154928be9ff8c3f145d223e3808c1715ca2bbca3988db20b210146cc8abf0e661cc434e871f111d17be2f78b470fd62cf22f7c5a70f2a16942f787d10a9240dc2038949001e3fe43a683551bc117be2f791eb0b4e169483591e4a3d741e48f2cb2f0fd62c9a2f7c407009e16942c585ef23ca28b45758b5b16ce2c3c0bc85e0a3cb234ca3988db0fd6228c5b987a1162d17be203804f07d217bc5b68a2d15d62d6c5b3817909961bcc00945ef880e013c382860b04aa0fa48df88d328e6237c41e85ef22b71fac51b45ef842e05e40e4809722b517662f785d8a3c31034a81505d96c62dcc3bb905ca0d71e541f4896d8e3a4784835872d12da01e400783c10f79478685286dd183d41ae83589d1207147662848730a3a72c3c37c87d7126a22f42ad846908e61d745b351d18fd62b528e7c887100251cc46951cd878201e282ec54120ba51ca8dfc7eb15e5324e7ff816f192546be380871d09ae42948d75139806e1d7489c8dba9bc318446f09039015a1b8485651afa0721cb28d6c7952353057c01b51a7808e08128c9d1b121e9463e37e8c7aa2731ee471a91389b331e5409f83bb12b636648de51898bfa45dc2468a9aa1e304c4878488f911e2a9a8c1c02129a141ae35a86c10d3a40e48358bc5131145f65458a8902f62a6a8b9c5f90bde2c3a878c0370ef61d741ad90f0a2cb208c57651618d6a4b4481c515d8e1e109a8add15b0a09277e02289dea2b7133c9e851578a2614346b0430b8c723b22180c30106161bc27b2c7cf0f2a169c3bc807b007200640cd4f49a7123d2471881d91b1d378662485b69a7f07b46af4bb38db61bb4281499788a23782448c4ad018107960f28891132e077469f4b9d899a3d925cccb9918222f740f68b9c97332ecc5f681e117312ece0e981d71765454ea62860aa2973d0403d819503260f5c3a6412d820604b263ccb970a4d2ffe63c8c1117ba07bc5ff5141821e45fa6e1c61714490c6e3b2831a94cb1d9c5324c478bf6311a500c5e3140104060808f6c9ae335c49c7485182aa21420f2c16f03c9315e3e594648bc317846e140938126315a852c71d245923ce38f88f2931f18044c7412d829e04b2321c6310c85346608a8d18896312d42584d818e3a429235ec7591b01003635e800c942f1ddc50b5009883e4022800c425200144d614a87f2a16f1f2ca6a4a118f9628423ffc4110ffd407e007901e9f8f1f447e34495801e125263ccc7903ae078c5f14c7998f207545f6503f992a30340eb8be89a632f0c6988c0c9e9307740f08d489e73364c0cb4ef583ae3a460f08d54976b2ed4a554e5da3ce05025fec41517f928269308a089cab1f3c3ca85a7028215dc9ea4e3787aa0eec2134ddb81de03c47824dcda49208126dbc4bd25590c5e9fd828b85160c5a6ccc425068636644734b7d8a4e2df45de4daf8afa082a6c9c7d32281070665c81c11b2517662ec8b629b4f32640e08d34857f337415f8e749893003c3de4b1989821eb42d94a0998923ee2503ca07141217f42f58b189b4b398c54c4da195762bc420b8ad299472a1ca318a8097d7287c512861f141d27161798315061e13ca271c4e3138913a65f58be1194628fa271c4e309d134c60db819f17d12f865f08d31034a06ec66a4d319c9206bc67344e781f6139a5fbca2d17ee287a66fccdf1a6239240de8e709a63068c0d88ed099bf3ab472f81a51e61070e66f81c31a6236fc0d18dae9a63369c0d88da08387337c0e181b52269337e66f8db71b4e376a66fc1c31d56067c72e4c0f981e337c72481ab1b81337e79c81b71b61303e7388ded033e3b425f5cbeb181d328e6088c95034a2fb25f0cd311ce206847684b239646068c0de8be8964731ac0d28be0937f0f6c214491ba5aa32aa424c9bf19c908fe424891b047e331c0e08da0847f06bc0d58ca2801b08fc006492b9a76327c0d38d5484470084111892a94a7294c6e681d703ba37ea529ce471c1a07a47684a4b998e32e40f48ce6948b101c6b54a3d821245fa51cccdf1e910fce51c8a45147a294c5258a5507e60bea58dc4c10b5d283620382e506e528265038b1b0bca2c8a503ca07141a178c5044d6ba07e36926a6cd4d1ad538d600787b906ba395475e4dbb82be117c41bd359236a20da6d6c201218935166a29385271d356e26480129a8b35140dc81b51d22325a6a2cd5b1a8a2e8a6d2ce351de9362e307865699bf145c6c54cd19b4a06840cf8ca8996332c46d68cd11c8532c666f8cd1034232c266fd0b71b752f065e082fc985330a471b44e7a46a01e2271c4e709c6337a8a3c24f06e9155e0108556a2670d440154d19810a0f5c0c949f39a323aca4edc45f0aa5070e0e18da70356) (q (ReplayFast.packedGroup 6 0x182c0bd879509b204142d385a50bda003c4ef85d91e9117b612a860b103a3b443f589308bb31f4c2d385771cb915666c781d31ce113660bd841b8fa604143ca85e70b4e1e542d28ce3068a41a42bb8a4d053908660bc87f682f7106c08282190b4e1e542d2877913be1c043e785e709b21d34843855906b643c44738e5506aa0d2421490730d3a1c9ca0f82f714c6295c53a817b14b1136610c841b032e04142d387950b4a1de472a84d9178e250a26cc9df12fa293c01c82f7065e10aa20dc219080a041410c85a70f2a16943bc89df083615243a0874d134e43c424183471ffe00e44a48c311f2e0cbc2138b9708cd106e10c87950f9e179c3bc81050b4e169420d899b00720cbc26c441b820a086420d95290bae169c2d283e90bb20cb4197807912d226ac14f8f650c12254410690bf02f210243fb89908bb308643ca87cf0bce13666cc8093820a54a42d387950b4a1de44ef87010f9e109c104951f00f64f1c04986090e4e140c71a907288371c043ca87cf0bce1de42d385a512fa00e419791f7154e2bbc6cc89f5084e3ecc33c8abf042e52d210cc219020a169c2d2840706620cac199817f149a49b4937842b24e6011c0c982f688070cb41978078843316942d381050432269c1e4c17f080d086610c81050bb2169c3ca85a507d21fac09889d115e62d8c0bf8aa1001e0a7c4ef8039065e2af420683c90ed22df42bb8b2f040a05bc3fb43c995e62af4206829f066e0d0c1e48427239e31e4597417f86620ccc03c4141990e3bec2278e96820b050459e817f0f2a15246718795020a05fc20187010ef215640a083e920622b745318b1d14362ab45e5841a8807050459e814104331fac5a3414182fe15243ca8ce302821c040bf810509b240c410c8a7117962ff420142198f2a04140bf81410e021de42ac854919c608622bac41517b50afe15f8e8e8ab31f4438e8f6d0122452a10cc10502fe050426c83e90e021e543bc908704322f2c3a68403081e2ff456d871f2502449226ccc310851100e0bf87950ef21d34747844d06aa3a6a10ccbcb182e29dc10c871f183e100a10cca4f1486103410c440394b2295c39592810d3a05ec53a4219949e10ac5218e8f089a0f4474d83bb149105060bf85490f2a338c0bf82191a3605043e8810507d22db45388b27161e2bac3ba91730df2103c48e87d7125e24a455a847125fe2a646189057159908660bf85490f2a338c082817f0f2a13442a487d10baa101c007815f0432452a0a0c17f0a921e54671814084e70c945b9414182fe15243e8879504e6084c0a08d1b0fd6100a238c6dd0dca1cc2201c58b162e2cbc2f6861d0a5a193c47588a31b0a46a45b9414184e604140bf85490fa2169c3ca9079080e003c618815f038e10a40a0821901ba452c17b4273820a08b20bfc10502fe09cc5318b3d1672084c30b87eb168e100c546906b0e3e3a5c1918aac84e70fa4200827311c911be3f58b5a84e7162c2a0827316da29c43ba85e3064e2c9c83c91d2864f178c3ba85410c46417c63288d90de622f45b3855b064b11a43ae42738b1608b430b8213064a1fac597871d20f209ca192c5d928e6408c3f588e90c9e14b442c8b1720ba1c0c2348ca10e6108b63f58a7a82ff04141f4817f15ba2cf459c87eb168e1c04a9481970c12286c517832482ff0414116870102fe11bc193903688df307c592432782fe54a40cb8609064b41e452c8adb222e2f1c903417f832e142c1928aeb14e22d6ca55840f02fe399c7fc842a864b065c3809117064a2b945368bc70c3a3922192c6151d2e321c21d87b91d721cb438f842a845b04141f4822d064a2db45758a7116b61dd42f1840f0ab10c9646987eb0b162cbc53d871d20f2185c139cb1721824a045b9422d87d2142c1168b6d15d629c45ad94ab18ca103c3658c38845b46fc46985410fd629ec116947f157a0a7c38f929b154104162f787d3020a15240c68515134e3eb48c941058bde041459e87eb08022d1a082c5ef080204142f782b71a4209cc5b68b5b164e2b34675888120f22da455a8b0f09921be43ff8bd684e704142d387950b4a0fa4192896d04e50c9683c8272820b17bc20085ef1a4204145ad84cb07fe0adc5668b6d0f2a0fa454c8ce3068a1bec2ba801318aa05bc5b4932f0f4104162f783ff0bde1f4c3ca85e7056e338c2bb857518aa136408280370eba0d746dd429d84160f5410241058e2a315430582550b1642bc8e8878f0fd634845b189cf13962a845b9905d28e6185426586f70eee11bc23888db1c6237b47848903020a05341938325053a0a847c347a18ffe2ad22f7c7950bde1de4447874d0f9e15243a091ad0b4e269c8d78701182e42bc3d08b4115fe2c7459f8715098a1bd42028add066e0fa46498a8c8f4317bc3e7888f0a921d043ca87790e9a46b43808c17215e169c4d391af18f61e845b48b0f16ce1c5426286f5080a2bac19b83e919262a6263dd52915ea2ca437a840515b62bd450783370bae0fa45458fff053e027c0b78c7b079d1e862f787cf111e15243a087950ef21d348d68701182e42bc24185a7134e46bc89287a1080a44e28a8c71f018e454289cc7150f2a1de43a68337134e1d042a483e9068e30c44a483551ffe3e5c839816f08ce1a74242917d053e0f3c442905927261a1c3c78ac08f4342bc5898b6f0f42) (ReplayFast.packedGroup 6 0x1a44166882a99ef0ad41a8822899db4edc5a647658eca3ed476f4ceb805249f2072c9b72049001e072800684bb097434a473586961cd266dc6dd0dca1caa659c00f06e232963ad87bc99431d443ac87bc992748748184c8f956a10345754b5396b605e457544fd89fa3d4405a44fd89fa28225a5c7d10dba1b94268936e83d338ec0f48e0283cf079c5a58eb896872df471e81f51bdd2cc63808baa8b2b2cc42ca8b5296632cc45a14c8999ea42a48974b8f991232945c74c89994a3b3c31c8ec685230a444af4c87a36e434a3f9c6b90fe531ee1109170897731ec25d92da98f71c7429292db0d5626da63cd1cb166d134e15984d283cf2d2c0f34c678d562eba632cbfd1e85316e29092e50a4d31463cb896c98731d4c1d44bd786860dc25d9ca2109e92e4e5c981d51ee52e4e73381df1aad2d2e5a58e131bfa078c6fb47b58f6a1ebc3b44b8f8c8e18d47654b7d83d207bc7024b4b83aa07447154b3b8fa2135c89e88e883b335fc71581d91d712c367ff8370897712ec2934af9969a29c43128b2686630cc46c89484958f336c0d78e3a955f00a400a4a8595f22c34a588b3a81c7038c7498d651d3e382c0038e8294a30b8c57b41e79c92079c7074a4993d627bc20e89d693b31e5c487496d801e4712457c70f23d1038e45780ef01c635b2457ce9301ca35923f1c71f1f8d059e17981668d5b3c7c0dd8ea48b271de48f343eb949e0fac51d43ef881e2afa18dc343077645543cb949c82cf1f8c0b342498d5a2ccc2c9858d1689059e124844706363d740b38241031a30ac4b6416784920c6c7ae818f03221c14986802b06a248247fb90f9046e4c248e08c5b02ce3ec218dc44715d630ac22383ef232e2cdc633831b04922d345b68a9914922c9c4ec90e70eba2d9c59e87730a7e2efc4574a49945a135ca0690a5265a2864517c5ef1a250fbe2238aeb04920c6c4d887051856111c1f78b3716da2d3459389d921ce3c8c3ae8b67091a24bc7ca8b3d08e62c3c26881c71f822ad48308f6727fd27667928c55214508e611c803693631f4426b913f11d10c6e61584470636465c4b6cbcb1d5512061578f008637120422382490e0a0c6c5a68bcb164e29c43128eac89031204223c4471e9d24c61e191cc87f30fe49d68a84903740e43dd463f855200aa251d2c9274a1b9c169929a888f18c431f44438fa240ba18dc7d109ae503438e85cd022e507a124c255049225b425184431e5e2cdc18d8f3108ea2c3c38e8f311b4a11d404493ed17ed0c6e798870505561f4c73e8475266a16c418d881b220639bc9b68e252386159c773887f158e2d2c1258aae8887128c120896d04aa092459b844308ea24c2221c7050636322446a91030892110c2238ea11d2a0ef4195842d05561f4c47484d50e0a0c6c88188d510364cd42d8820126da470c43f849d0a4d24c62248ed089470954251896d04aa09244988f550c963b42498c93108ea2e3c3e98bf707fa398c9bf82ab0e0a25d60c2936d046e40a24b6c255049225d423a8ed108923cc24a9c22b006d191699684748c7f18fc3228ece8b3b16347a54249849216742b784a29263254c5ab459d8b3a2bcc124896d126126b635f916092db16741f68a3692a7184c5b149318c7e1914754459d8fd60922251cf2f0c963aaa124cb6d15d612042ee8f2f1d56057459b879f087a114422791591e3e2d344d889ad1dfa3c34566842705260cac8c6832f060a0f0ca0e8d7510fe3b9c03c80e316d20924251859c87df0fbc5b641f19ad207c4707490394b23e4451d48eb94f2293c52488ed14c523a6382901488f311e451a48e5957a4234579432d8e3a0cb483c408995ee02cc0448524911f2b2ca318ae491032ecc28493c68fff30340d08b928fcf36cc70647a199ee359a365caeb28c62b32327cced1b9206cc7424617815a024a2f7cb0f013e2a622f6c5ed1b82339c0d38e48861718f418545ed8bda36c40d08cb48bdb06cc0cf8cd48bb31c6c26c4433aa322df220dc43308363a8223cc4791435148e51a87e7146d136694e90e488f327d447689ee883710cc659943285170a9c263871f05150cc619881db03b235f2198ce2903be3522193d0ab1b390bde38e8528833b05a4a51417b98a22de2082c79d08f1024e38191d880cb1ba47da8f6a80730bcc2d387950b4a041404987d1033a1de42f3874d02f60d6c032803882f7269c0bf4039833a1de40499087020a3bdc2d387950b4a277c380874d0fa2179c0bd90f1068e120c61883550692048c3de872700723f64214941f05ee294420c89d91cc100e63ca874d0a921f442d385a5134e3ffc01c894903160cbca05419d812615243ca8ce30b4a169c082817b080e26cc0bf4093812610040ce407d80fa3ae20cec17b167a05ec4d981050b4a169c0bf858b02f60674193432da586148a193c3e914e22d6c5b68327153215042f18775164e42ec49a88bd0ab611a43ae8b6708e62c3c3058c8e833b106c049c17b020a169c3ca85a50126065c0ce817f080e1de472a89df03ca29c2049c795020a169c2d28331080e1f3c3bc85e70e02277c6cc80930e3e0cb419793c7234e01e2198c331066605fc526926f24da011c84b419d808e011400c801b12a606740f2417b82f610040bd879509b2152467144d9820a05ec26c87d30f2a169c2d2800f068a277c5be44d984aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x203ca6484c3164e1c747fd4239879647d45878b4d07962db411c8a990f022d6c3068543068a128c9978ab5276a219449b8a27a2ee2cf2251cb6d15320ff42f78a85161e05bc99484a321d20f5446f8d1d107a10f47af478196da2a641fe8b0f0df21f24542818d29162c9c2628345209e2ad414d93b50e32217c4328805126e1e0211cc9b3079608e4513860d07fe059a513c18d26fd287630495289427132c7f794c892a7108c1064127824e462a1d6d3550759218626e84db184200aa106c18d041a40121e5c3cb15d50f469da8861224d0f2e1e8823912a62d346e38b3d232a2d4c5ad877907da1794a948609185e2da432e855f22b22a64566833908162efc1e5877708ea2d9c35a94e292a70f4411c8b4d1b8e2cf43bc853f07da54a43028c2f161e2da432e855f22b22a64566829f177e2f443bb888516ce21944a949fd8eee2fc24a9c95305951b463e686d0928305e47ab46a38a864dc2145c4250656454414543d196da2bac57494a516d60f445a68b3d18561a8a1e8c23922b10bee1e8844d05f52476123878a8b9f2f7c2e7491b8f261dec8e341a799a2069a01ac543006908e611c85ac916f1db432e88dc90f3247446e47c7856253722ecc5d90e611d5e2068f5a8d472b34205941c8aab3b2473681a11a5514ee40089390919141e25a86a3116e14ea271d4990e55128e54285ef2652344a22cc80111e108e6516845909463e744c982390e02157c19a871f1f02059461985ae8473264c7ce84a304721164a9487010c12141c19a871f26d230cc7ce912d08b23f8c25182390a0e11d45cd89931f3a0cd438f95290c121c0427187ad0e55138e38f87010ef21f3c271807b278e199c2a94507aa5218248f8951f0e021de43e7832b23f2495416882db0aba4b2401b93590a0e1424619450793263e7489685af1fc605943e3850710ea1b943cb909e8a0f21d41ea842689c71c048f887790f9e364c9e387271d79128e11c845909463e7430582550a0e11d42aa93a5216a4354587844506be138c22793728aab264c2aa816502d2081c10281c305be46322aac9931f3a21e46ab8d8124f5141e5f08cdf181e0b7c0b486d8894708e422c816f02623e74305825524e2141c59e847516da0fec25193a5161e1be46ad8b5a8947547c96a825118d2128a283c7491da237b4a8f81b51e6108e651689931f3a44b422c82390aaa246c28391871f5a4cbc19a450788b244b47ce89930472155448d87010ef21d5c3e889410b8a27f4180850693fb47c420283349363333c5358cdd033e32b24a0c7d10baa137466d91b120722e440b282071f02109a2aac5cf20921af42aa491b8c222f7c38184d10ece1d8c35e891b0e3e1c9c65083351fc612f428182df05ba0dd248dc4d10fa23f147e5891b080e43ec489491b85a20b8c48942398fa211640c6818703160bcc11c91f12a521c042e385c9196a246c38e88d505c216bc9ce81650602453a48dc70123e21de44c98f9d123616bc0b287c70602497410547c7866a52a417084270e4e1f1a48dc701219e30cc3cb871f1be2241e21394a8847349c41798f9d225a1164483930d20562504655891b04a22d2c11c935901552506815818d080e1d941ae88e7065626c471b8df12951241e17989930fa211642e48611120e1c749648d8129c631c480d82e3236e26ba483c18d0fa20bcc2eb85c715d2241c0b586111f3a34245c08b6d15d62d3459e941d18a22b32483c2f324e2171c30887030b92062c7ce912d08b216bc81c84bd11aa2bf439585031a124b8c16e91468ecb101c1a3823706e5141e92e820888b3141c22c929d0b5e05940b582050eca2fdc0a04765a53a16bc0b487650c1241e46ba87328ecb303c11f894108e91166283858b253a16bc0b2816b040e08143b284592a52241c83985d70d3a1ad45478a1d142627f47d08a26951f141c94e85af02ca08141038459120e1d940b4816b151d1166516929d0b5e05a47ce84590aa91d963ac87ad21ea17522aad0490aa9116694e85af02d205ac0b28bdf0c221d9c3b1854f20f249f422c85ed15ee071c92344599ad61d9422c8c851fd611345a6856b1d391d9693b8a0c8eaf1d8c3ab8764951f433c2d78165040a49ec22c8c85089a069e6da8cd9034e38e22aac23f16961742283c5070aaa54a494e86090b5e41e40b58d6c8aab28b49388f9d253a16bc0b5855520f235b22aac2550c1609445828451089a3a82283ca2d05e6062c0c687d102de162c28391f12a521c04a478c1707d2175c2e385c91afa1c74940872d0de21a748d88299066e2cf42af8a950a7e2c042aa8adf151e463c1e74a9595ae1f341e7888511062a54676877716cd2a5654a8b6518fe2c2a56bcae71f062b5a6bed29d0b5e059460b8f9d225a432439988590e6246c4241871f08ce4574a544507a25a3e749388d7d20f20bcc0c6929d0b5e05ac6b584071a12013c3b385c70a9e4d6450685069a13062c0c687d1080e071c62880d91a1135f60c6861104a240ac65584070e0a0aa4a2e4cb58ef21f3c4c98f9d225a05ac3d885af10f2028425e83470ef92e8e65a8ba29aaf264c6ab4d758f7235b2646c44d191935b623a81409a1337c4213820a84d71e4c1354941a0f249ea283c4d10a0d08961128940996b342467381b51969359607c82dd1729355e7ce88790a4d352623a8be09a37) (ReplayFast.packedGroup 6 0x2ce43ba85fd10f22c2438191f716be1e34363833712b645641dd8c510d6a1afc2d585e71706289c50683c9012509fe1fa83cb159509ce1fa8b25155650140bac1790bd60fd4443905b100224ec4a68b1c809f013c5798175151e013c5978b17098a09fc56a817b151e2c5c1f68b470bf626a4550829f17a21bf404f8885114631fc13984ee84ff05d4547804f162e2cbc5ab82f30e3e1f442b78b4704fe2de44d4858f1542101c14f809f05fe2dcc37f9461289e2ddc68884872192343217fc5fb08e631fc45f8d5284ff131438f8c3b16ee208c38a8b7313522a844618c4684b7208c54d4175809e2bcc0ba804f157a2d5c597817b11ca2b54151871921ee200c4538b1716ee2214432886f276a309c3828aa082eb013c5798379009e073c3e68abd0ade2d5c59789cb139e0a8c206871904b62de43c490f7162e2d1c29f85fb0b1e003c13f8b7305fe221445f88c927fe540c9d98d5302ee05d419f846908d61fc4439882916ee3054243857085ff219482c93b5154244a434e86a527f109fe23988111182354a12dd0f7168e2c5c29f85fb12b6456434e86b50b16310c5b94099890e5042027c7d105fe013c5478ae115b62b7442a8ad90df217f42b787750fae24d449b9059114614fc262871f0f920264007825b04fe2bbc493869d098e1cac54386ff188e2bb213fc87f0d560c14399425b957e416456c84c50ade25f4179871f018e2bbc32293e9276e1e2c54384070532091c1c1809f29f20c7a063c87f04b6437c61785ab1406100c0638c9281331c7c56f9164809f43dc04c82ff0f922a9c55f8ae115b625ec56e856f15b21e443ba85fd0a7e1be43eb8937126a24bc43288bd0cc24ed4543823115da013c8878af108d2354a118c7750df21f5c49a88bd126e228c406853f098a11cc5e28d85223e156c277852b04fe08c42c888531011026617f8ae1154e2b6c56e809921ee2b6204cc5fd0eea15bc37c87d7126e21949da8a8710aa1c1482c91f715de121c4ad878d0d3a026217fc7d107ea0bfc547851d16062ccc37c85ff0eea1f5c4978f950fea2b245e88a91098e0e8c34e8bc5169d1fd628e82ff151e2c0c37c85ff07ea2ccc3ba87d7126e2c843fa8a9516a226a432e871527262a423fac71f18762d44411865d0e2a2d3c9c98bc529ea2a4228ec2ff151e1fd428e8c050e4619a228ec2ff151e1fd41fa87c9264e1dd42fe928b0df21f5c49b8a951352263c26287e9153e14745ba4a95844e518434e8bc51ba11fd61fa8a9515ae1be42ff8ae70eea1f5c49b8ae90fea1c8c82c8ad10cba1c5449393930d3a131c54047f58e3e1aac26388230e462a043fa8ace95d31c8c5614ae78e3e2c7456293210f220ce45738b410e2a121c574877310462cfa574c4eb298e2a3447c907b098d2b9e38f86ab098e208c5468b3f0ee613aa56bcaff0e462b0254ac71f07ea30ec2128a950df217fc56b87750fae24dc5738adf104641648578b6f0e2a1e2c9c9824729d62a6a573c82316522b7e5428bc495af1c7c58e8b411046197438a8b3f091a24dc82c9393124e53d45464a9587ea2bd457f8b130bfa208c588848d126e416454a4ab9962a2bfc4768ac0951f1c7c3e8870320ee13443008bf90ec64bfc28282af21f6017480348b78fd22d5217fc2ff156243dc17f8b3316422a3c58142ff85fe302417f8aab155a1c8c55288b721ee2aa245bc5fd0eea0fd437c87d7126e416445b8ab9152b249c542c69d12b522de355895a8feb0a7c50b42ff85fe263c3fa88b721ee4a2a45bca8f116d1fd638d8a850fea41dc81991dd17052a169458a850eda2b5a542ca8f1689263e3f48b2c916f2d1445b8b408ff72a5457f473b8e361e6c870865885ff263c54290f707ea0bfc3fd86f9098a1cec547c77515ad1cee15183f50f922b7c5a0873b27d222148f047fb87ea2bfc58985fd12b61a7435a8927162223e43fd848c950b2a3c87b8a84951f2b0c3918b1c950b0fd457a8b1d12b61a7435a8bc51651263e38d8c550d56263c4118a8512b62a3c3ba8ad715292b7e57f8ad7881a21e2542cc55131e1aac4ad8a8485ff0bfc3ba8a9510f2237420b8cf8952b3b94a618ac085ff0a8c3e48ac516822bfc3c88417187e092c37c82fe951f2b1457f8b3f082e1dcc43c4a8587ea2b0c57a8b1d082e430a535cbcf158521e61fa85ff10f10e1629f84870f1a24dc49a9059118e50fc493878b070a1a748488570944f1e5c8ac85e7217124a67ca840d287a24a2391c40b29851a6e39182610d351e0630f894087972ce41e58ab28a772b2c5618acf0bd614ec1f3464586564194a7592ff24f63edc76045dda1a63eac6c0451d853e4fa2251c5eb0a861e2430f848720be410446d90590f4a249a1e5c4170a390ba638882e90a050b261959280847328b41e58239292608e45a683cb09462a641a287810c8a4cbc55a829b06462cdc5b68a270bba2d6c5b683fd0df624dc497880d10ca408c16491312992025c1158b2721a600dc2348b670ee6514c9fb4645879608e4251878116b62db454c83fd02de19145d08b3c8f030d145b68a9905e626cc0c6904f1b8e2cf455a9177126e21bc3c08acd14d61c4c7e58fc494d71044893887b18822da23c0c7d308423f7462846458c161912251cb6d04720bcc5a683cb26fe1dac0b7818d16ce2d6c2ee86f30ee60fec3eb892f2046)) (q (ReplayFast.packedGroup 6 0x266a0c88df20b620f446c88c711b621940bc861f013105de55c93f5150102660bb93f5153e026454e4177962a0264589405ba6a2544c1f682f50f9a1f3c4d28b4929fa2c245b08789053e131437e888f11da1dc417d8b5f0cba1c549f488631ed2475441c8885117e217c47c833f0682354c9fa82cb0f1611ac0bb805a898f1f348cf8b39166630145468aff1282132c17d829f0dfa236c9f48b4089472c845928b1d15162bd40bc85e528f21a8a1d1c6cf024e4afc2af83ed0746128c9a884c702f2506446d88df10ca20f482d8b8509aa4fd413f8ac089ab09fc54044c7a57e1f34a7e8b09039a09fc14f86fd098a2d7c56593e91901128e1f6919f16722ccc54681790996150c13f829f26423d6a1d1cb25163a2bd4545817904fe0a7c561833927850bee7ac92fd08c63ff2093c6cf024e2aac5598aad283205e42f288db11be219441e905b0abe545453e93f51551049e367951509460bec1f6812727d60fb41d194fc85f70bec57a44a3963a2ccc59c878111be200482d84a32a2a2bfa251cb3902f22c7438c82a30f9a204459f8fa707d24ffa10cc5e5043111de2eb884687474ed437e892910bd0e0e35a895a85f72c949f58b1c84c72a2c9da8af4824f0a8c57a8b09160605e42a184cb0c3e1d5a03bc737070500360938af3001a08e41318076859b49240e14263a6d2501c6c5417586860dca03bc077024e05ec0ba807704720034131871d0cae19643079109099a538c63887031b0241e42ee909d25221b0c57b8fab29ca0b7423b4263983a1e6c13186570cb21cec307816b026a538c6388d811a36033c2498e2082eb01dc093817502f50b26948852682eb08e400680770cb230740ba910909ae1c748538c5f213a033c4158029059a24cc1008aa282eb135c60e87210f3643849088521026a05ac0678493115e0b2203bc239001a049c0ba807715aa0fb455e82fb16ed0a26390848f0d6250920bac65907461c843c994150b5605d421384170192280c35986950512312220bc20b028a08220bac7210f2650540ba8a031a46362a1e6c11326910f2e00783ca87471c8490880c909ae14843c99415019e124c164825d0f261acc12b869485933e5c499425d940619620bac7930d66097209cc0170a4d049e11c800d183a049c56e856f10aa41c4639845921022bb48c48ad918a612ec03b813915c9049e0068239024e0b240ba9369280e12ec28e42c987ea30745648b330672518c20587750bfa13ac5aa8a9118e642020bac3cd02ea11643f484c682eb109c1fa8c1d0e3a183c28e82c918e642043288407011205d46db8f89082e0e8a1e6c3f509460b2429581398946317c94490a724f603242138c1d18e6420481c84070e663e249c88b80824f00341fa8c1d024e034c9b49407204a109443485270c1e275426a93e120ca3eac466882b0642101c09c8f2f1e463cac79893c51c4a13942b38b02824f08e403b88b7047201dc295812718e202dc3f483f5168a2aeca0787750bfa103484283cd20f21b1443689c68a57307485384a3019e1fa41fa82f3168a252c55d8b150eea103437c87d7210a24dc0b7886516764ed454f451d8fd200d65698b61162a102c0bc8034824f0fd43f48b1516c22aeca028543024d131e5698b451b42530a03bc45900ed12ee0699163183a31cc25d88d5080501de6c590a70192317c60e879718e640e4840873327220cd4a4d87bd194201dc0c192a90ea6413455744a3983a1c743008bf9200e0aa499644598e3a348c3818c1d18e646e4a7143cb92621efa1d1c72315590be60b191a485931fec554417595962b04540854308b24dc2093c88926e1013e3cd901310d1003611c804f001a05d45ab8b2f15e62d8c30f894111be416c0938b8515a9049e579861f1282237c82d88d9118e236c82c81790a861c7c212856f04fe2de43c4834305922a8414f83cf0e8a049c5bb8715124e1b5434e9033162d049e7ac812722d50b26153832b29d622e4123878b16ed0a2e243865d0a86417c6e58a1311b602dc14c9059123a0c7a0bac71f009e05d45728ae115b617ac1f38801127215bc24682f915da208c5784175809e0fd41458179074605d45908ac906721d1c599417582f217ac1fa817514d6187c7d78b850cd105d60bc85eb07ea1c7c0ba83e70c3e20047d788f1170a14ec1648a8082eb2b0c0ba8b8487470a2c1d1827f116d0e8e1d183e7100223c413f87e913522a7a1d1c27f131d0a2e0278b4905162b2c3918b38851709cc13fc343084a46f44ad88fb24921ad435f828b12c100360068af3001a08e40278abd16ae2cbc5b1878111be416c2b79404801b08e4027800d04fe2b945708adb15e215bc17cc5eb2992200449c848d15da47742518aee84ff09fc17c88b687071d0c39e87450da2170217cc1790bd60fd44c7861f1f5e1fa4a028aba84ff013c139c7e916c1003611c804f0f3e00345538ae515c22b6c38c85eb0c3e132c1f388db100222ac82c89390ade1234576875d21ce3154577865d090e249c3c591430a3209e417c80b9152e141a006c04f07ea00345588b2116920a8c2f58179081a1fdc599400d87ea09cc006827f0bd605e430f8faf280a3782006c3f50f2e0e0c2f581790c3e1e047d78801127223c4246940512e229f455b800d0d6a3b8c8418a0287071e5c17983f5026226ac559840d232a) (q (ReplayFast.packedGroup 6 0x1aac382916327de1cca008c00d0fa608e41188011005e304c2118b57165e27442a184cb0c3e0d149af90fd265e0fa4550816f0312170c46d880d20b21c7c05c8b170cce40cc015869d124e2ddc4ab86a5274e2de401a8b7281731c7c5ab8543165e187c26585c311be20f446d88651146236400789d1139e272c3e585e9013e1bf423e87a309da04e40e5852f042a2ddc8ee82fb018e2dcc56a8b790cb6438c3b7846d0f22246419e833b0242207c41287ef20760a8411782ca806b08ac37b876f0ce100be00882310b7200345ab8b2f005e08eca64402f965e2af438c861f0996150c3e585b911b623644559059118e00bc550803502fa2dcc8ee8b77090e02e4a088b46805f236446388db20b2203455e89d1165e0bcc00782ab21fa0ffc3b5937f0e0a10845b9818503122b543c88b3516ee1c6c2b68e8916f200bc8228fe0805f1c1458b8c3529e200ba11dcd83168d0046118800d047208ec0088345265e4d7c1f48b21084643f4548816f04c500461a2932f031205bc9af83e9084643f400780110bd609fc30f83e7100224e42468325189e2e847ea876d16890c9638f8423002216e41928a9b13721bec063813916dd0c9638f86ff0d6a1d74813903308b909fe2f58a8b04fe200449c846084ff150c40790e90986282c57a426389961bec26f423b8462003411c8263070a09fc45b8a91047624dc8bb8b3284771bec558829b0646132c17987cb10ca05f462b9131169e2d44115823b26b909fe13185eb0c3e0f9c400893909d6313c13f832489d7098c1f38801127213ac53e9177155913ae13183e7100224e446d90590c3e0bcc00785eb04fe0fec2468a9b04762a0459a8a9d21be1e4c34c948719c508ee1a287d30842256c1dd91590f2e094c35385e704750e160068263099643f43b5937f084205bc1c28b4f07f61bcc26fc01316650e162f583e7100224e426f838507f61fa42468b7089bf2adc1fd848c870b0f9c400893911b2231c46d90590c3e150c00785eb0b720fec29d848d0f222cd42b68b6e84c72c841c28a8b04c611868bb8b1c84c72c841c28937131e2aac545829b06462194898822b04c621bc26f8ac307a2255c59543d188221c5c89343858a860fec2f5876b26fe2ca40b7848d126e24bc4069023101e43a42618af50e221dac59487730de64dfc1ff878304564c4c339869d08d21ccc07f8502864b2aec3b68fd484ff132c2f587cb0df63f5413f873911b6417a05cc61f0996121c493878b2286146413c80b90a0d09fe7ea87371f7508c6006823904622d8c0c69445041a10242118421001e4dfc5978b47162e2af456a8aa1098a4ed438c83d110be219c5bb886b114a21ec6238247289a2dca118c00d0fa608e41a282f304622c945a4832508c2304c21190fd15262ce48bb87e916c209fc38f866712ae2b2c819855316be1ed41c2446184622d241928b2515661184549832305362ce48bb893710ca4164898822b0fd22d8438191f716be2cd456584df88421356a1c88e689471c0c282446195660c941fd89ab164a0bcc15583ff0ed64dfc2d88b5d0a76061459c87831b0608dc2468fe1126e416459a871b16bd0c961fd8345161217fc1928423265e43f40b7818926522a4c04f8461127220ec30792ed1ebd118617987e9091a2d845ae86ff0eba11748134325964a2c2426286f90bfe1f245598719064a2a4c9da829b10be219440289370e6e3f52192cab3161217fc1fd8b2505e60aac1ff876b26fe16c45ae853b0312123449b880d20b21c1459a936d16be08ac38d93131d121a740174231868a1f240c69445041a413c9bf840908420c941fd87e90462118437d917715fe2ab42ff84c50e320a6c9da87d710be1cdc4024461951a2a243ba85fd226d08c649b892f1146219443790590516096c1188a9f15764ed458a4325963a2aac545826325ea45da12dcab116064ed4548423187f608c437d825b155a2aa42fe84c5013e311c2778325156d096e38c8b35276a21ec6208b1284631e443e48967151a29f454487750bfa14fc59a8661153a08c438d825a85172a0455293b5158105de24388ab20b2146c486878a8273187c3e58715051500d625185ba805f1c149b684df2386118434b4017831a3eb47f4400d802e00bc00682392a2a1b3c5728add0abe2a1c56c809f0e02539c42780350d3a0a5402d8cfd066a2bb4069902523ba1adc4db403582ee539a00bc02f001a08e409c94e707da0c8400b855f2a2a2a442638b02802f1c04a73817700b6213c14a832107da04e42dc855f2a2a0cd406990250a4e005c0278ab9006a328c263c29f273e217c8118f951761128ea3b93b480ef132436a83f100ed04e626384a30e02539c427829502ee016c093855f027105de4278295183a05da09cc1390669131e59c84a38c060e8e26b8701292904e6069804f027240920bbc84f11aa47dc639903915c6005c852412796c223b4565405ba2261962017c05b001a08e456d8ae115ba1b3c57284cb0c3e179483188db11b222f4463802f15e2354ca088469090e2bbc007951510e62b648718aec805f228c95f91f115b20fa40938aed0eba00dc234822b005e157c5434127988e10145434099a3ae4ed202dc00d0f9e08e409386cf0746157ca8a84a3098e4d4402d81792832236c46f8865107a416c5c2817705f6026454893f51605) (ReplayFast.packedGroup 6 0x1b9ca2f94348f4305cc79d4129825232e470484e51c0d1e26316801083f3104c0fc478187f635c20dfc1bf17450566601815903ea076c7694773880e0fe46b8439d873a5384215476b9e36144c6b9452585e614920f4c1e903ae07746fa461783ce185c5a18e131bed1d8e17987af25d11d5e578911515a506fe0f181f7037e3572292c1d9147e1a62193c3271b810b2626b91ab0a4a458c2a786e7059107be0f18b4283d71d5c0f581ef03c607dc6a741eb8eae2e4c72481eb1ad11d5e3ab87631a7e38f23b1c1d703c235423abcb931d71051e93d814703c91a6634c8d1e8e870bcc2e38d928d2b1d4c7284665946228145e28a1a8b23295c2c88a62859319941644147828e48f40a4459194ea2f1453d4287850e1642297c2870a5d092631682488ce71d643a146318d2a19ca30bc1d716f90c2e318830a820b04fc08245a58666185a280c5a50a011d1e3ac8a64859f0b3c63d46e18dc61b82119c16b04650e1e3c88386860b0c1466b412f82a604ba3a1c5512011187e30f90408e7b189473245018a02297a01cc5a100711cee01c85ae8e7309448569328898f4e043df43f187e2131a39bcc310c110bee087804c81cf039c17d472985ba477a391c01b00be0492236c0f908da3fd20d8cb23181a2f740d88bfa8e332f0c60681b518d506fe69a81bf19311c2e3f08b368d8f1c7c866405586863f4c36380548de7328c54f46e99552103456c42fb8a1e0bea36acad308162bc2369c40712ca482c24c80548da31c9c63b46c78f36204c1b946c5801e1d6c1a191a48cdf19bc88e82b8875b1d8408a94a6846308c467843a7875a0e9a35cc9f31a72273483f81b3193906de3d081b71b4d075635c81d52142380a361c0210032007c15690288d771c9c394809083ab076c0ea8df48d733a9471181d11cb515c62b88ecc8d671ccc40b87308d631cc4354c7330d4f1c6c36146658cca1f4426b91808d4b0424026432da1a613347d5832c8d471e741d4415982b2384234ccde503663ae22b6c7950ad91a5e38f84030e611a563ca85a122bd19ce3ca877918b200e43df46719bb2343c0d98ea68cd327cc32686391d71166ea2c871b0cc6166a323ccb10c8e19345dc45918b22099a331c6df1791198638e91630e6119165b086151659170e32a84471b8d16ee39887330e3653022cdc7330e0a024c94c82ee8b23226c1374571834234b22b7c79d0a024c042c1875f0ec6146a2b6cf110b0514ee29d81b9034632da29dccb9035a37ba29ac691175d14ce15588e2836f06ec0db8c968a5f43649f8826e8203199438d851a80cb019418e8100891f123c6ea437d86fa385a295c04b08b63e5a28ec7d32919146e3ce82b7278d14660d98d968a0f1ba45a542eb85b20bac37845058b02012c7bd45018e961d442c140ab8a023d1405544f5a1aa33346d18ac6835738f40d58db889df15e45de44ed89da28e20d2c4ef036e06946d544ef9bd2067c73544ed8a1a144c6c344eba2ae358a259ce0f1d2e3a8c74380071ad1056666281b31b3d055e428815902ad056e5358ada82af3a7c0ab815b1b7911f6259853320ea11f226fc5a70b4a01e2269cea51cb6067c6eb4223a1e6267a10fc21f044512ee12f84d31ef1123e75181b31a0911f6259859a88db03e45fa84f488c305ac2d7445d8e3e437222cc70309a226543f143e795e2103455d43858f1a202a19ec5df0be22ce219dc29f0f9a218a192c789124e1aec3d542ff8bbe1c2a17dc4a70a690bde210820c859717c42fa8afe847708ec549428b833e34ea13fc04500960bda131c75d153506be9b981af0376069466541af835e38e205fce1d1b9e3c4c67d8d6f017e3c3a12dc25b1ba63a840d98d0284b753fc0db81bb195106be0d78cd880b7016c12842319c9e068c0dc8cc8845f10f474b42158e021c74a73817da0321caa090c5e50bd22bfa05cccef1c9a0684745402f847e0f545cf401184720044006800f02fa00bc210820d21fa08c405c81211a422a845b18b77162e2af40e5c4c90131048660e8fe50fa6098a04cc6fd0cba0a6c38b8098805f08e4006801102fa003c60e8121011200bc05c81cb15aa2a845bc8b170762027c1178215157908be17a8323082233cca418cfa8173022438e84cd0e0636042ee90d305e6124c247847f22921aa405c41cb884600bc60e812116ae2af45508b79045e2dcc0e59333162d072e14d83f705fe2d1a017c459005e072c6c54231884243f410691dd0461022638e8af718e202220bec00d002205f47f287d3183a096c131c2b11826034c40c825f22c640a212dc011047200340be842121fa083411782308477027c58442319e66195a117c71d0cc627ec37f91dd0d721adc60f80b9273a43ac4db417d802200340be821581a6206481285271f86336a0bec17d181200340088c1d024205f43f48ad3153e085449b9177264d08563f48a9f10ca21bc9da83d1251653bc5ba41cba3c6317c2a7882b0cb105f611c8011001a12ec22c9071005e307409083fb039624dc451817d155a2aa455b8a7d142e1b4c62341cba3122bfc59f85ff091905f6451886510de4164145825b0f22072c5448a8d153628040be41cba76a0f44589417d95262a749078c5e82434dfc5e9871d0fa60aac1ff937f0e0a403c4ba40c78b523f8a05cc5251d12406a01ac78d0f122dd2017d1f710fe)))) (q (q (ReplayFast.packedGroup 6 0x9e48cc84b509563cd205fc041017e0564125d34317b5056634c8c0313e612d41ed40bf9b2a03846a68d430d7212d41414059a2363654864804101c2120c0ac89eb14923b5436884b104f202fc81d805910fa24041da824b0d411b466a68de71e2a1d3c716415982b201f421b848e82b31f540ac84b107b613ac3e48a5689d710dc6a143db9b2a010407089f31daa02fc13c844f09d505660ac859081d31ad43d987ad01d1061632c85a10b5616a40448403010a162c09887d50bae10b43c485570c1e0f6c81981850f0a1a4e5128a0f1466287c30fc4870c3d0616007910113be25042848205113606144ed43db8f661a4c1ed83dd030a218c9a486d08aaf04c40c6800f0d26336c2ea875913be155a349c7ad21d6155e4a082048113021432c85ab0faa1ccc33188590f661ee43d680890aae420479994350e8635aa2abc7330f5a16843d987b910b211c486480e90aae4aec0a04665a2de25ba074c601206a47242e381910e86119c9048fe6811319642d58733207211c4074908101124294829842c81d3196439987b90b421f54074860f28b2517c2abc78907e72fac0a040e98cb216ac09887330f5a16843d989410f721a7442c80850faa18041788f7707d203a43c4866481d31ccc34e80e885e30f6c2e3886281d31f541f491050b2230a42268451270d021632c85ab0b5216843ea808520e24204799840709ae317c24e802710164eac92c90a5207201e40748732810b19642d585a90b4204c43ea85d7010a18043818697084e0bbc1e4817f07f21a4c17887b107e6105c43a80f7121250c21f9c42718ca3c2c2278ea485e31f541fc84270b561684098887905e21edc17c8875032e319426989cc85e316ac098887919650bbe38181310e66198c42c87b90f5a40e452280ad0b4a0bc41778b8302bd021632c85a10b5616a409887d50c1e155c04283c9080605fc3498cdb07e61d6c3ac87b10baa49c41b843f3a6ca1f541fc83210c1e21e465987b705f2277c43a877311d631941f993b11f111a4e35a86c10f721eb443c895e810b19642d485ab0aae1f5430785a1219204c439988590f661ee43d691c9128221e404282070d2601ec2e3877d0eca35aa042c7330f72198c3ea813114be26a494d860f11d61ee437088e3161a021489746e198ca183c47587ad0f721a743708863141a171c4d8873c8dc31d9c7ff824f010a1b8252fc7d51489155e0988429084e1c7c4d484030e66198c81c855727f52946007919c947f23fc8f78370904b1c1441247f38dfe1fcc3954a399ec646140154a27954a102c55343df90220f7a50bc7951ef2226a505c3c519e928268b68a088d0b1a144f4479b841e282a33fc77f0f3619fa509c20f07da4fca505c40f112d282620093031f4e08d48bd4a018b92233c722492f8fde101a475d3ab10151d5e60c88eb177645e44978f950fd21d5a4fdc9fb02b618945648b3311da2b824fdcb550c4a2cb24e7d31b03c9273650f8a1b13de50744fa473d943e286c4f78a0f13ae1cf451947e38f2a003c3df83550e991cde53d86210fc50bce17987368d870bcc361446d85e611b2368c2f30da11aee17986ba875b0bcc1d6432d85e60cb2362c2f30d89146e179851a8a3b0bcc28e44ef85e613ba175c2f305d50be617982f889fb0bcc27e42e985e60ba24e5c2f31d79271e1798a2693730bcc59849b785e62cea4d2c2f317651ed617987b487370bcc1cd499585e6314218ec2f306391206179848093170bcc78042e385e60b8a221c2f3088523a617988e891030bcc440496d85e625b24bdc2f314a1164e179859292f30bcca0f430185e60c024bac2f3141125be1798f38929b0bcc6c9494b85e649fa170c2f305c1250617991a4927b0bcc84f493985e64f1a0afc2f302bd24b617994a687130bcc1c4448985e61222494c2f312f113ce17984f2924f0bcc6ac491d85e6282a48cc2f316fd1af617986bc92230bcc4b745e785e6179a44cc2f31131243617992c291e30bcc7be474d85e61d32347c2f30d1d028617980a091bb0bcc81448cd85e6409a464c2f328a9071e17981c681230bcc04848c385e631ba460c2f3122122fe1798fc491730bcc97f48b785e64c2a457c2f325bd22ae179906e914f0bcc97448a585e64b2244dc2f319c5223e179926080f70bcc03d436585e60d92444c2f324bd0d5e1798356871b0bcc1c6487985e6499a439c2f31d7521ae1798a3e90d30bcc8f3486785e646ca431c2f3236121461798baa82170bcc085483b85e624f2414c2f31fb520961798e88903f0bcc49646f185e61bc23b4c2f30ed120663ca83ca8b7f05cc2df48178fd21b5240ac6fb0df22a2239ec73d1fe2249a409c1b31a2d18ae3b68775168914e6315853890231b7c373872a80ef05e403b480f911e2d82406c09f211d202e011802909b624ca275c4eb131506fe0df894490132e2c746839912c9200e26b93c881674ca4059408f8e0a023ca2f90fc816749ec05980b503ca007c03681428ff71fa454f8abb168a2cb45bc90bb1fbe459a2b4ca6314b229ec52b8a4f14861dd446e85690f9219748ee8a768feb2aec5788b2d10f22c523f7c705054e0cac8658b7a8c432d5c3108b628fc720545b147e186860ea22b4c3fd0ad11f2637c8a63147629d452c9189013e11cc2628b588aaf0bcc93d846d01661ccc2ab83188f57) (ReplayFast.packedGroup 6 0x4afc316850907560004030801d00ba1c8c23f8335006e0b6c1e489508757168430092bf0c5a28dc00883ab24e21cda1d5d4e30b42180495f862d0e061cac38f8a3700224aec2d485ab0e660f242f69111213229bc34c817f07561b4c52043c980224aec5d143ab8b5216ac2d087330e061cac38f8601257e04c43d882930f6e21e45d38509066a01741d583c90046009c22f89cb113628dc0cd8912879321e4953835d06ae28dc2a9811712250eae07c800107550ef65e38ae4876b00348bd8010874b130403c829725550e0e4398fd8862f142c05d84871f9236348648d88860f31f44a542f1894e13948768456855b2cf42d08b44855710345e091e08507256c85c91590d7e46ea13cc7950e99094e1048205027e109a0dec1bd002104460a48111147d086e1a1915912b623ec58d41ef9dfe0fe20f3c679144d0756006834320f9074e4cb81d3086e10ec74541d3932e086a0dec9850019069e0e789cf181d060e0e281bd2705051e156863e81d32f540748d3d03a636c2074c1e103ae34ca047c04121b607aa02dcbc713ea1e84572405580aa196202cc663063101560008bb70faa0004047805b00b203a40c19113228a01547bb90d10f0101561ff81470696442488983350e6611c494e928f00aa0f540f285d501b61d6438e8c5f07521a4435940e9828e1f4c88491130e3e26a41328573083e19cc7469175056214744b681910dfe136407490b1268a3f3c40440e98e3e429c84e8307154501660008059176d0356399928f0281016602d87d30faa183c4c192bb011e0d2c00091092226016406d80d501d20aac1f290991ae20fec8a240e9866a1ccc331928f07ca03a49388a19174503563e9860f1306444c06d83ff2212444c19a8733253a4a3c2d9816902ca015488881e480b31f4c3ea860f13064aec889871f083e45d433390332132016494784eb03b1016e0008bb70002023c0d3860111d607540a3911303ce10ac06a8bfd00b625148a241e78002023c0d38601030623ac0ea81470faa1c7c4d487732212444c1a1837106ea05ac94792150fe61ccc62f82450042412a0eac7d122121f54203870513524ea42ec868f214e2edc5fe9145264e1fa43ba87f4834f442488987d50c1e065c5db80d50e3e26a4a2c9033080e0fe426085b302ca1dcc8c681d481ab10ac02081eb01aa4d4a0c2d069066901665ce90d12162099402c418382ca45a40a185b3004a007c2608cdb1265023e00087d517de1964000858b0306051c0479144828f1f440b485e70cea1af458c812999b61752047c0010cb2061488d858b2226060c3009109252a1f542eb814700b6172409490d1214e0fec04787fa8253233437f848325161fa41078b5502522b4a0a3d035028e07940d3842d061211346144185a236162c88981830c021f542eb8c01085201040c289a918ca43440ec90a713f506163ea83f90ead060e2eb87d518021fa45b08b5518c62b4a072c04f01a603920acc5251c0a365c0f081b31a8e49ec65d40e19fe20e12044c9f5081627ba02cc82b18b5000600086ab12b6000443f8c550d561e4c32c85a10b5216ac8fb87330e0a060c20193ef04ce458c675400182621f5431686590b4216a42d580010f2e01640e7878901c2100c0bf8089017e43240ac84e10c022fac43c81850842135424c8252830b05fc1e483f91aee3cb47568f271bba129c28781551095056600080590faa056432c85a9000203842d5818481131e5c07b89df27de022410183bd1871061609887d50792271a070c7d50cb2168402c8789000216ac39984710f7240e485280e901c20566805860e81d318041f940e18cb216a42d5800100b21ccc36080e10f721ccc331879702621f5443c8a5f0e0a03a46b58765175e094a074c7971ad61d941a18baf141a0ea410184e681c3198c399871f13524004212831728b24ca205fc71d1c3502263cb80f713be4fbc1de87530749016600087970cb216ac2d485a102621f5443c80590c1e1c0c4c18697257602147e483830faa05fc04480bd8856065c20383f903d6397c6ee8ead033e275a042c1310f2e21e439988590d821ecc3dc894b13b2022421540598cb216ac09880010f2e21e42d485a10bae180402c8085069602fc3ae90ef017902fe098879710f202261a58797001e0eec2b1894b075102162d585a902fe4d9420185a10faa10ac475840707f24ec44158c5f1f9202240428f2081132ff42b489d6810b3e244a2876b13ed016609887970faa1ccc23888590d3a1b043d987b9129601644ec842b05e20d2c7bb83a920aa0fa46339017004203740f2859080b31ccc3dc8059083e1cd202cc9a914bd01060f381ef0c2d000604286590b5616a42d087d50112100c0bf800120e23ccc62f90a70aae1274969880a800319642d585a9011205fc20180850b4206140208001082e21d492b8145286900063ea860f0e0616848648fb30b5616a42c5879f000218b42eb911b1f924aec02c90330dce1eac938916f119e4b54284847f0cd600dc7eb889b06ba1e1405f869280b304c436087270f661eb45d3887900b2024403d819480b317b4524807c8083061432c85a1219216ac2d48089010a1e7c000862d0bae1804802903524e228042e380e911361d6c3d883df223636542018fb3219201047e4817f26ca03841f480590cd602fc5248ed50da2)) (q (ReplayFast.packedGroup 6 0x6449f45dd8032237224ac0190929174e00c8f768b6b0064387459d80323e5a27dc019203d0ff600c89e487eb006427d43c9803219ca1bfc0191ffd093e00c824e86fb00647f3434b80323f8a196c0191f950c7e00c903c856b00647d4427f80323e120acc0191ef101e600c8f6e80c700647a34061803224ca02fc0191fa100ae00c802a80bb006403c404b934a111a024c699091e0dfc1be404785c60cb2022c5e706e1006e38e84d70a51006602489b312a2017c030805d00c6006c9398211079229bc00c89890c2e17dc0258045008e3d242e4827f0b6a264200dc0191312254402489b30792012c022801b02b2172413f89910a5a085c6b14159a69610241e4801b031a25f44a8800f0c2e00644c486f9009226cc2fb816f0faa05644e4876d210a25c42fc86eb0e1505664a8861707ea17dc2e989a712ee2684a0e899a8037185c3ea804900322544306805d00be01841e48063134626cc0228047053a249200cc04913660f2430b895100be0174022804700c2018c85f89910032006c4d189ab0c2a0a741fd82171d59006e85f8991009226cc31f89a10c32167200cd0bf1322254402489b30792017c02e801b003201140308063032629bc93984d10422187448e901d12e101261e4895100be0174025801b003201140308063009242fc381899102b2064c537927325f2180426889a128d224745ca8971116e02ec38d89c1090e083c6b04159802a18b41e486170faa254402f805d008a011c030806300224be40ac872313460a7450540498c5a0f2430b87d512a2017400c8045008e02c402480110ff22724391899b02b225dc476897d053a06343078caa82b3006c00c82b7187a066a024c9510c2e0f2402f805d0092006c00c804500c2018c0c98a6f24e6429c4c88159056a2e2c1a589c112e202ec18f83d507f6083c6ae431f97521e742ee89a082b301144a883c914de429c4c8805f00c201740319273003600640c98f410162011c4bb83fd0e4606fc1ec831f12e2107405d869902b219e60ee8d5e87fb017c030805d00c649cc4a883c9003600640c98617008a011c33c83d512d20ff46b846798bf210b21e4c045008e08141e44667847229c230bc9d1003647d400c861703260f2602280470791185e30b88470c0618fc8968651971e08e231fc05f0096011c03189a70b6e160230bc05d00be01848fa8063134601148d345f9854e0cac38f8ee88aa716042a945d38f2e174a2eec04b008a40b22e9c049008e174a18fc049008a1c7c18f459d9366159402f804b008a018c2d7859d1335174e1dd87e08b6b14b46b142b58096012438d928c831f3db40c8818f09ae1f4438e86ff0de20ad451c45a1822a44cc0c945698e12301a276c4ed1e99155e3118b6289574e1c6f981dd03a2396200ec01d0046009c01482b9095514de4f88206892f009460d42a9801e093c3b442898e220aa43784257a742404424b828904ae426c09b8c5c8a631c143e886c3136d149686485310f75143e26b90a70e3a243460f4509838603fc65544eb881e2b62273c34508020f821c8c3910b05135601c87e2896b14744bc44b19c4e074475644ab8f9e1c0446e41a789d2069a074c1e5249203a21c1c3830afa446a03bc5e900ed072e3e581ca877f1e5c8f887010d6a3b8c33e907300720efc2d744a38df2356a23fc9d7144a188c5074445a4d200e47ce419d833a00e422244578e7616da226c14f0a6d01a62b3863300d10fce01c899287bf0034a5f801087b701ec9e9436b8b6a111a18ccbb510390c5e38088cc85df17e48bc425d94ba0f548634021885a517c18c40158ff2008418b80150d7e1ad495f87890cb216ac3d687b312a24404a2c825d26c62e0c44d82ee8043005401087ad0cb10b8e38184cd0e3a41e444782e32419008632c8317002a1ad438181310b561ee401084d106d618045c189ad0ba6218c07c8d191ad5008618b80150d7e16ac01087b302620e0c2d083db220241e495d80d487b70c5c00a86c10d7e16ac8368a6f079307944ac4317862e19621d5c3e912bd0c5e00a86b518da18044ab92bf026216843d687b30bce177412e862d0f120f2495d86650bd9097695f8085946e25440004021802a1ad495f8021010a09743fc878918da000451b425d810a00843cb80150d7e1b0435a89570e064afc098825d0cb201b42d087b30f72179c1968c6d1296180400086972576243c51b80c78bda44445d140858092011c3cb87e118460052010c659004201240238797002a168494787e080430054360825d01f251643cb86b5026200849b18b8312d9008600a92bf0d82097432c85a100da03e4a2c871f12ae00040428789146d00563998cdb002a128c381872b0e3e008405ec0f90e51008639987030e56336c00a84a301f2008400780c70eb613fc05e80af05be008c97192a6818f1eec06387bc817b00843998cdb002a128c07c836f0526280c32840218e66336c00a84a30e0613fc031801d00424b8423f402180be01840318d64802b19642d485ab0b42162c30087030e561c7c39994e312ae4afc31683ab248e03e41ed8a3700224aec18b817f1fc64b5436c8fb9017a008400f87ab26a61e5c1a58014862f26744aa896b131a0c5c4dd43db8b4216a42d5862d000201840238951002229bc0f292728757538c2d085a90c021c0c395871f0e66) (q (ReplayFast.packedGroup 6 0x194c59e84390d0103d607a924704ae09b207ec7950b8503ce019803100062bdc16f800f0ed20d5420d40f1a4f6020c2bb857d00720aa42678afd0cae16da077c03315ee00c400182df03560d7c20d4069804a4c240928c1b078a283202fd3170e9900c61668033001206c44354009840e000e0198af724f603d400480f104064dfc07e80ef248e109c0018ed11c1a00c40e18069047a0d0c26687111f3e405c42d8fc100be0ea2018c10306f249ec2668af70e2203d41ca82d905be25d473b88891d2a4d8c764803104f63b0c079856b025e129c7668bcd097a052c0a8906d076e3a82001c033001203c493d80f515ee015c101937f01de109c1a19247099a03f4988800f0e22067c09682d912ea22249b18003025606741cf87690216179c22f8552825728341c98dc8800700cc077924715ee49ec38880fd025a133407a897526c60b6444482df072a00240cf80f104064dfc2138379048e06740018c45034a2e246cd8275094e053c095419d8686080c1af81d507521a8c22387970acd04b600481a3006603c457b820326fe03bc213837901fa073c15d81c3025a1134417885300d23b9c8c88edd06c60b740ce406995ee08f4923800f24f61c4407a839f072601a410f84a904d2042c16b82b481df00cc93d800915ee1c44184830f01de0bb40e18363087e068c0cecefd08963c32096ce2503463832077c033001203c493d820301fa2714184831115ee0aec1ca80ef025a383470c819f1b36112c1af8e1e825b04b474a8ebf1d9239dc25680f3018205440a68ea106be36fa096cddb029e04b476c8f0511223c0a096c19f025a46446e2835f08963b6a096c84d130204b42b28217037903be76b8ee11c2a3a147768ef31dde09ec077803f029e4a8431d882d037a159409640fd80662bdc0d88d31181a0b7c1af8c3708963132078c86b01571f4c3e8805a801300240198be910d6391c1018dfb029e00fc7388af726fe073c93d84271f020c444e28e531bb6392c9848e69015639b413a80fd0c764a840de882d247500260198be910d639c4723800f15ee020c0048e57071a0e4c1cb930902b206f4453863b171100261d7844b1ca60b7416f800880d349ec4358425248e133438e897a806708fc01984f506be395c2278e46806708fc27a835f006615c432b823f2492155418f8be114a601a2019c23f0d7a11f43ff85e70e9606ec32b8033034215e45f08a530b0500ce11f86bd08fa1ffc2f3874b03760c7c32b81af006615ac5f040338aaa13d40ce839b095a00cc0a8803f01e2339442480ed17c20d9c91f40f182a200fc27a80f1025a20b41b392a08b070c2c33341a19d860684694456782d2197a1b3c27d06d20d9a259c7550ebe160a23ec47d1a3a068475b447d847e13d421b835f035d0e6e75f81a11a490d9e73b81a119d10c7e66081a11c190a063ca80390f7d057668a860a82a712e40a9882a811b05740788599011a11f2138d31b0e8a23fa095c103007e0744078812a84d709ac320862f182109ae60686371929001e259864b1de236347178f07000e3c5a110c22105aa22720ddc203073623fa0a9c7930f3216ca06fc295063d00b60b88f4114e223fc016809b8136037c0ee81e1197621ac6a340df83b221ac68f409b9d72381466e81f310d6357a016c8ff02e204243cf8f4114e228b40168629007e026c938820f1d72014c75a81f302a6159c6af808b032a064c2e380df255e03b475940df84e2037c74d836706be0d641b187b50ed248241358e7281bf1df41408277241237fc4f68e7e813723fc3148a71145a026c0dd81dd1e7d026e0b88a2d0d5a0d7c47f8629007e00b4084879f1e8229c475c80531d3649c40f981510efa3ad46af856701164abc0ca80df01d6026c86890b11bfe1c9426b8f7505c23cf23bec27d06d239d2356c09729e61ab2314c6291c0905c65388a2d02e21df44d8417194e205c443581ea82e31f4c3e881708efb23fc02047578eae068c0da8da8883b2b3420e8ab48e774b7478c417182e22f8a231d0d714e1089e51890c11435013e7fe82271eb21cec027846325f51dce2a8802a82fb1c74381817d20f10a9e19582a718951aa600a86a928b1141698b813f1f26033428245e58a821794a2140cb95ee081202cc68f019623cc7e1805887970f2c03a86d285331c044dc873082ef1c549f4829902ed13a60c8837c82372f2c72440e989d2303c08d80e88ed70f1c5fe946e8357378c82181aa8eaf38f40d48db88e9f01ec02647218e423cda3a6c1590e8908f61db823d00111d163ce896c8e7b1c048f880390fc6422a15ed0210a9e0af41be473b827e500a39bd30902b10aae155886d0e8a3da239ac54908e21752394d353213215448d5418fa87242e200cc019031d168600c85a0855300641544531803214c21d2c0190749051e00c81468e47006450b470f80321fca34bc0190d2d1c2e00c88ea80030064000405580320152384c01910151b8600c8818879700641e540658032019225dc0190975137e00c84de8157006405540178032005a36cc01919111b4e00c881a8da3006449841678032059a201c019080505fe00c817e8d8700649a046b980321df2350c019210104ee00c813a8d23006489a468f803240e233ec01912910af600c82bc8ce70064478463f803240d230bc019205507ee00c81fa8bf3) (ReplayFast.packedGroup 6 0x348fa8010808b02ec02280bc8177021494e8045068a198c1f28fd70e6611c400787d324e20dc494784ef202e23d494a82b7068a003c3e9929505da3a3461e83b70a9a36b48bf80fa808b02141a287330fa602ec3d687b9008902ee04286631fae0d141f280d101764a6c0ae8345001e1f4c3ca827900f60e220aec085017647d432c87310e060c4a068c7330d561afc10081ff0cc2034205dc0850e661aac35f83450cc60f947eb871d01764564a2f81ff01a31f1420e40bb868a1b5c39986c110b21f4c3dc841a810b021405d83450fa603441f286e71022208c167876306dd034604280bb01a20d1414991f50fa6042493886590cea01b464587c70e4e1aec0b38fd70bf210740ca40d1868a003c3e987950ed209fc35e84c6817702141a28293001e02f4938937f07ca02ec3e3911304fe0ff42be820507c102f632c845e81770d1414980f7231a1f1c7eb4085868a0dd48fa808507ca1b9c15882cf017a208c4898c00810b0d141ba8371052647d4007808521fa3f5c98f939d066a1b9c1678071104647741e2849907fa2a8c5c3408581761964042834506e203448fa815d166e0f0c2809159080610b20aec0bb171e1964042834506e203441ba91f526be28b405e8cab0ada2cda05dc085068a0dc42208375052647d400787d305da13bc219854901764a543fc825502ba14242768a0e81770d141ba8e8d017a0dc404282b70776110406891f517de35146004085868a0dc4068844107ba0a4c8fa800f0fa612240b5825705da195c04285c7078a485474685b10a4e4aec5f78d71017611246b442ed8ed20e343d8929484af12241a2837101a211041ba8257031a11f425480ff05da0bf44eb42578912129c73e8256895316b41a2837123ea42e43dc842d19b624743084257868a0dc41ba829323ea03fc9818ba304ae42e43dc945f19b6208c4128244894f0d141ba91f526be02f411c82ed22b512261a2837123ea19645c78239171e1964068844114e235c459b9159085a26a4120447da14e063457c8a2d01fe2e8a233c24514a10e263c183450fa6065498183891dd6024222fd1f5166d113634787c2887f0edc35142938526217221cd27106e20dd414786d12529107632c865088371ccc02287ad0bb10f7e0b48166876f0edc1dc805c87971c7c38742e38d1e1cca144c4d7214a1c743e888a526d23604171817d051214ac4d7439f85661bc21cdc89b0e160aa21cbc609108d0e4629f891f090e16344544387870e1ea43d28d06870f34043d38d2e86fb003ca1b87c10f26329a1bcc5130a1a35e21b5d50b15e902ee05d87e9128e2aea05dcabd01762cba1b3c27316c50d8e5fe876b149d0d2e3b38390863f3e2c1be85c726190c4e308816683073d240c18d7086131c0c28142fd8c863d22178c3190bd90bb65d1863d0c72267c52d42eb812225fc25a42dd8c4229ea166d28b162d0b2630785610abe4b8a15ec7f9044f18b43c4822723e10ad60948b06855717fc2fe8afe854705fc96b41298cae03563fc862d010a47c4301812904ea0352094c0850252539a13ad2bb17d6089e200800c825302140e687010b5216ac3fc82a281ab0214301858b002a1fe409480d504ea089a151c0bf21d6213a113ca25044e281213ac0850c0647c438087790b5216ac09880150ff218b40bf936504ea1eb439388790bda199449e83de84eb02142d585a90e021a5c8f9895b03ce109c03e41298b5616a404287010d2e073430191f10bae162c09880150ff21d7401b885920e211ec87780bd02be008c013878524b247cc349819b0bd9021604280010b5216ac00a87f90f12183c13a817f02520a8c53d8b570c4a2cba151c403214e135c87580f725a60d2c65085d484eb00543fc80010b162164399869d162e2d1c5ab8fa316e504a60008a370b5600543078129000216a42c587f90f1209d49b280b310b21ccc5338a7314aa298434e8fa284eb04c45d185ed0b8e1bac34c82750e66100c4ca8a4084eb1ecc3d6894d080d04a609885e70cea1af43d68128845f10ec117426980aa195a12bc523145908f609882e2808f1c0c02342338fd628b2112c2a305560bf20ccd365016a52f4399807100de1a9a027cb1515b22a245849463053e05e45608199009e2bfc57a8b1326a228420dec7970379087e2f3915882e310640b842038a021b420ded1590bce25820ddc5e717ad06be2a78466835729c420e802c834b1d4c652408d8c9202320d0c00f0795067e3a98224833b1d9c15e41538ff21cf20a8c7d10a1d053e07682f081cb066407241379eda0b22097c0150b3504b63ab84d2805f00bc655412b9e8225e2085c0031255040e2bc8152809f0d0c02740fd80c613a207ac0290e4103ce35e889a81e307f442140ef89be08ca055c615070d020e175912280d33d0448c405781161222025c95f0d6a32ca019c73b1e3900c638184fe801302ac5f4400380662bdc001803105be0024435804b18e900260198af700620b7c07780090097303421c8c36801300cc0048af70062000c87e800f072a492402581bd0c5a015c03488e718f1015e57b8057141a1b140b2844680d318b40b182f900d230b41b540698f62111a025c03315ee00c416f8009000603bc9248c4521fa015c16c8395010649ec09f813701e203f4079876702b20dcc9848069078203d418984f30096))))) (q (q (q (ReplayFast.packedGroup 6 0x371a04ccbad06f235ec28b8f3481031e4c07a4077801a245a027c7ed1b8d00ee02e8c1b087d003642382430abe00344f491f513ea0a7c00787010fbe048c04c884714361504a8a8a05010228c401d85d70b7218b43e78a3508f2013c50f90e30b1e09d4a768c42809f286c2a08a05099228c437a865b039e175c00787cb0b7218b42b291db0f3a1d1425b83650a96013c34e88f719fa310c7df89fd013a165c47785390a222012027ca05143611cc399872b109e0b24834871b141e126c5268972801b00ec42385d72a2a157c04c8081001a013c26482bd23ea02ec5788a8715ba311c2a088a0809f0034a8a91f515b10036a8a855f00ee2a2414f808116221bdc4238aff0c5a00ec1e3800d013205e41f685d7001e16e43e782bd1776013c1a180c90dd21fdc57a40778c5a00ec1e3800d013205e442385d72a2a157c0408701057a02ec03b86f3151a04fc3ce93eb094a178453e822b0b161c7c2b78504807702642dc8a092a2a157c01d89d713ea28141ad8a1a8077157c42380990b72282438081ef0bae545404080bb02522a345448a3b150e4fac01d8a7d11de1c7c7b08fbe825302642dc88471412016c2af870103de175ca8a87cf02522b6457f8a57053e103c4198219110e2bd440094e70e3a1794261890d260904a62dc8077042a2b7204cc0990d9e157c42395150bae2ce450487011526289458483bd0429049e0948658823b446c3cb894a81cb15cc18b40998d9e073c040862d0f9e2d748fa8ae5144a0034007855f2a2a1594584823b1672476c2398701057a06645b0880f28c61e7409f8365096e32bc6938cbd023a189c41881328103248412180e501023e9c38391f30abe0fa430186070efe18b40c0800d23b604e4112809915522b645848ab9081a0a6c1a1821901922bd204cc9210c5a020438391f3030200348ed82250c0e180c2af80e5048604e48ee877f03961f3403b812716be2acc1a180990192131459241cb95ca2bbc0e58aa6844b1c1c38f8bf3079504e67d3870723e61f3c37994fd150e2a243a293eb0a9629f409c84348303248412191dd01ca02047d3870723e6157c1f486030c0e175c02d8181153e53f4543896312ce2a2454e8a3b0ee2518c2a0840f00764fac3c3820f27764f5c9f3888d117629f419f834111f21b34152871f0e621cac190869d08a61a243d483b3049a156c42b846b0fe1060649086030e0e47cc02d80e50102175c0c08215842a2b943cd8a6c842b1504874807711be293c41e92b483032484301870723e6016c07280811f4e0fa430385d70efe295c56c8b0909d60a7c01d8219221a217c57a888729ce213c38e88010642442c2f28c250d92506a09cc35d02090396040870723e6157c49086030c0e2bfc59c8add151a01de1f8807706421c4c39840818102286a064c7cf042a19640648433222502064908607140a157c4f486fd0c06289438391f313ea0f744eb85d723ba090c51984790102102420689eb0e3e158439886b701ca100c50791db0272287a040c92123ba28cc32e870723e6090c23c89f50abe27a414f8607140a1bf43018a2509921f347d383dd13ae0fa433583e113d60c8c38b8225216e52dc4028081030221b442f887b058e08ac10e845508690f8649086031f4e1c1c316871f084a1cc42b0832f0d6e0f2c07291db04ea01f21eec70723e6157c49086030c0e27d4502835b8d0a289214cc1cf04260f1c0cb840f0f9e0d6c214842b0e3e0a640f2915910ce256a1adc19700b638f214bc29725290c9e53d8557165d0c16012801f00f60182121c0d50cb107ee3c6861e83bf30f400c41dd8bd605cc85e8fa483b74434058c55f153d023e75888131bbd008e49187d68033195c30186590b3e1fe400c91db25f2008c047927103b61ccc05889a92a0e101c9fd83a481634be400c91db0ff2195c32c859f0c06008c047927103b61ccc331818b030e15243e881dd080e003c38285bb261202c462591a306b613bc35c40b1884e02c49bc81d283bb079c213927103b63004399866324e225141d2932900de1c1412186b083b72bec0bf84031802101c21381e71289023e8ed80230b3e15242ea873519b6100c8758252804715243e8818d23c6145439a86dd0dca0f74010c57d113500663fc854900320f142ea86dd1ee246ac32c859f0b4600845f78697011d00862a48019078a46ac01040198a921f4400c8023235610b44df88030cb2003c27740238032008621686590b3e168c201842903f6517c97c89a90e661cd49948305137e0644007802101ae44ec03786b28033006432c9295052e168c9ad87328033195c3018bef0cb2195c30192f9008249c400c8023064e077460081b303be076c661927b1a95077621b8ea2804707d40f184371c01006602092710c06168c2cf92f90fa2026c04b82cd18021a644f984e503ba381475781f3090611ec6af86ff00461c2c34b801901b907760ee851887bb08147c088aa878b496c32c4355a3da12441aa438989aa18221aac5491eda0c760c582a886270d7488c822885fb01b482342ed8006359a167c0031d22391a149c5770e8909fe35e8bde84af003c1aa876882cf49a421c415d83ba32da07dc211240d019e18e806700c1034626e802a817b19145b540bb95da2cfc588817927d615049b88ab711b6237c4d48865107a416c9fa8a9a8023) (ReplayFast.packedGroup 6 0x1024a5f808880fb005c5128077016a1c0403e800d145a15942af80172a52073414c85d713ae27a451980c913de2f44442888710de20041e885db299227ac5028a0f01a608f4a718f99236e5202064c55f0f9e02ee4ad86b5037902d64fa94bf00fb005c512807700fa02d40b78565039a28cc3c6917b2a52175c0e68017001a109c8ac858b0d26182426680ba816b157c03e89e9001a05bc5168613002e02d44fa805b084a27bc3c88bd11106221c46388010bb6281442385d7143653247cd8a0f090a46847cc40b58846107c273407d88ee150c0068a2d0c26157c2de88df20b601f44f4910d13e901f60068a2d0c26150c2de88df108201f44f588db10de157c4f480b5084227bc1e88a33039a241205ac00d145a005c88b87ed1c9244448f88a3480fb108c20f89d713de084c0fc4035845e01f200ec017001a0bc200dc017001a0c645e58eb8802f006c00b800d15d6003400d801d078e08e43a08c3d0d96054c5b5401b816a006c5078a1b291e28148fa803513de11e40e68a330f1e03240a98a1e8193342c1c84035816a006ca478a051436283c0068c3d143e342c4228a310cfe0efc5198035072102d606491f1291e101400680e52a0e02d47ce8b8e81cb101420080c9003603940e6815301fa0dac2968aff16062c4c29f86190b1a1c542438129150a2f62094c52d15122bfc56c8b0316262b045e8858d11960e1207ec2170c72339a072c2cb080a085c0e6815301ca03f404f8ce081fb2a345458a91153a18643c6839081cb2bd457f8b03162618642c688b50709032610b801b01920aec0728741187a541c00b8bbb02b6027c2968ce081cb006c1c5800d049216b410b8ecf0fda18645aa4017802e0072064c7ed0161018e10b946308162c542fa8896803b032400691f51b8e2f2c031800d003a006c0728c3d02b610a430e807c81cb16b44fc82491d9d0326380800f00c6007400d800d0f9e47c4a9491f509aa2f2c0708eb9085610a438f879701920272070c9f915f103262e2867c813b0c14378812b05660abc0304063801a29c407091f1080200344eb8a710036293c09481cd2a5229dc3028a57080a29642628a3b12061bf419d889e803b007404e85d308124824031831f01fa00348f88dc7068a2e3c2d68afd187a059a04ec00d003a47c46e387e50812006c033836308ba30f42d6809d13f209247f9409d801a16b4231895d07d63aa200ec01d0802019a00ec01d0812006c3e780c90ea21d640728133013a0d8a099c409003a032407285490e8e153c2a887cf026617443ed836304be1c7c1cf802a826715240068dc70b5a171c22340e58a9200346e385ad0eb21d4431f8743088d0326064840106c5032600e80e5019204a60068a7101c31fb453c40c9803a006c00687cf1ffa30f43858dc7094227e41098ec5081e2b6c577848715c10076204801b0f9e1de400e836300ce1e5c04e83050192038403383630812006c3b385490e8e302c1238129081e2b6a094c00d081e2b745778aeb15c2121c3c6878b13f23fc47cd40c9801a29c43bc87cf08120074033879700360d8c04e830514c60324070c5cd0baa1f6c38f82ea819329643b385490e8e302c534824714ee18642c680e10f15027637786e509ba136c51585b510c215443b4406786f604ca00ec4090ef218fc00e86dd0b921f7200ec4090c7e00742e39528803b1de4204863f07ae09e400d800d0b9a25342c986050f0a1e4c00e841315862b345608ac515a22b2430e8390803b0c5c125401b89ae0e8c9a687db00ce006c38e851c80370e8c00e809d00ce171c3e7801b01920dec4ca81328037007403383a3275602749a687db09ae1f3c01c81290f261eb4415871d003624346304129a69a00741d180670fb21f6c26b87cf060a04a2064c4d7074600749a687db0fb2027403385c7019218144de81390f2a09e49ba828102c60d2c8234139801a29c43e7813901363fb43cb83068273003451684050bdd019e04e83a3269a1f64006801d0f9e3db48d58759060e019c09c80410c7e29c40c089bc8273019c04e801d23ea39ea033c01d0f9e0e8c9a687db001a135c222819900ce10ac196813880cf0e8c9a687db0c0a135c8a680b500cd06661d191ab0d7a00349a68445013a00743e78f6d0fb21d641838605008218fc4eb8181136214c405a4181a37a3d0a08ec16502390326064842d124e10a2064c7cf13290276006809d019104e638e86f080cf135c033409d874600349a687d90fb6007426b87cf0b8e02742d6871d213a024417585b7004e0c140b586730af24414294892903a50276006809c82670fbc7a141298e3a12d2032c75b0f620dc200ec065003a47c207ac1e7084e26f2071c79506a9007603283a30fb6007407187ad109d038e1d18065001a18141c4841c800f001c31e863501c500761d18065001a18143e7838901ea005c007801d0f7e095c17c85c710ed00761d1800d00ca18143e78389080a03d400b800f024621dc2e3818b0552501c00e412382ca250207ac06509ae30f405dc797001a1f3c380871d0506208c378895b22b208842f388e680cb005c032800d1b8e085c48240178802005a032c55f001a371c26b87cf0e021c7437880f50122061c05d8065187a079c21389b524b2448494a866e81eb0034064cdc709ae3dac2d68b8e817700342d6809d971e)) (q (ReplayFast.packedGroup 6 0x6ea175c199024e08ca139c77b002a04c43ae80370d6a3b8c25e87bd21de0d5a0e4c9e30392178c4f040898ef60222135c3d5008908ee3319019102104d63e9898280b709ac6484035944a0bac000c13504e6013c11d8b5b152600043fc86550b5616a4350817f2576016c01a42cd80060b3411f405b94da083c09a83fb05da2b940cb805b0856284c0d38e4717ba073495d85ff11822c22176c1350fa60bb47558ead0bfe4aec584870311861aba176c7d314da04d488883d3034e4aec4528b090bfe0bb40f68e46847704d423782bb026a0bc4536820f04e600043fc8015056a08ec0598ce485e32894175c1350fd21fac5b08b5b0ff20042172cb0f0fd6054a006d271001907ce0f9867885bf0ac487f42cb817a073c1658623131d0b7634c924903b10b369248a5c845310a448e842c819b109c1878311019a08a413f41e983d212c472f427f8fa21dcc154400d801a09fa165c00d064d0b2600682dc8573003416642b3801a155a157c00d125d0a960069066853300342c8428b801a1882141c00d180109d6006845884bf00342b6425d801a454a12bc00d212909560069356849b0034849424b801a1d92124c00d0b9d091e006859484830034472423d801a0902117c00d140d08b60068a0c844b00347194221801a0fe210ac00d0dd5084e006858483f700344b241f9801a09520f7c00d2989076e00685f283af003469041d3801a27520e8c00d16e5073600684068397003458f41c9801a279a0dbc00d0c1506d60068b46835300345b641a1801a29ea0ccc00d146d06060068ad482fb00345bc417b801a2af20bcc00d16ad05c60068af282cf00345bb415d801a2cba0a9c00d162d04e60068aa0826b00345b14133801a1842095c00d0c1904a6525812903ae0572094ccc303a2335208dc353005504160e1874f195503f60bf8403057102be006860e810f003405782df010e38ca068d19b26362f5a063c3bb023608dc0828bd707fe0b9416d81290256265407e80c70f2e003c63e91bc818f003421588b900f203441e6860b04aa39f40638a5313ad03f608d8129068604d447d842501f904ae00683bb0fa2182c12a8c4d186e112c606412982524562068c4650aa20342094c11b077604145eb82db253a16ba082c797020a456208dd15907760d0c1b98797020b04c42f340fd86861e5c1dd83a9001e03ec24c8c670e3631544a780fd17ae0b6c96b40fd897246ea07dc34d11c10396904918281bf242c8628040809b07ac02681be81a7198c0438360819300345f740b59ace03240cb80b5066209740da81b91a7628f464f40b5a49202d2064cd6714ba3554924828a80133d0400440bd801a0d9a05ad141036d02c61ff804480ff00340bd4077801a01fa034c08b001e01a2031c00d16da186c5ab405f801a2cda02cc87326a501460068bde809f0034469401d801a08b4538401b9592184c565401783523702006c0170f3e00340274017801a006c5b58077002e47d45788b6102f200740cb80fb14f1007603b801700362d848fa8af102f200344238b6b00a2007402c80b100c60bcc5694059803a014400d91f515e20a7c03b801716c205e40068b6b042e1c0477f88470bae003c3ef87cf165a02f490f87a311be2c5441e905b03924ffc0ed83cf012e2aec20486d5066e1c7c3a281050b0e146c1ae84bb115e017a00ec01b00ee005c5b0800d16d6085c5aa8613049216b4767401ba3e200740388017001a016406f847500364a7436881408037003400b91f1003a01c402c80df08ea006c11c84010e024564398871f03ce109c5d240718f2a00e40d04059803a006c2af8017001a1f3c02c847500e24e7438f883b00ea006c8f88401001e1c04395841d00ee005c00687cf12221eb449c85ec80e31c042af800d0f9e1a3c271841d0da202d402e40598abe034c9ce8059084a0322023c06d00e21024023401d803a00348f88445171d011e0f3871f0806533a00ed1f1001a11148ac952900ee005c304801b08020fa40288aeb16b62b3459e829f081608640588b268037005c8f88401032e003402d801b0632046a00dc01b00da01c400b807723e210040cb800d0e02157c3e7871d183e100c44c882308560d8c0de89b102e224444de401b839a47c4a94800f0e02005c00687cf003623543688281008e182200dc01700ee47c420081970abe1f3c00d842908561e5c8ac883b0bce007200dd1f108020324033801a81bf54a400b800d095d034e38088d50e3a00343e786d100ba1a3c3e1872d016b0694488906880b354a4380855f002e00343e780d300b201b441d80b480b3235438e840300b2318205ac6091f32321ca7140b18e3a157c9b48d2302f90146028855f016a2a7a028c84723ea03942eb80fd0abe00340588a9923e20fa40e6855f002e00342b28da50e0201dc094878d151a2a1c2c682ff03f623145458f9b0e3a08f4266907929c61214a4093c9273a014406f41298abe2a72072c55f01ca02c40e68a9c81cb03f42af80b115221c0400787df23ea1f2c03b855f001a1f3c3ca8631007203947718257153614f45c78b3d150629fc3bb8b85067252ea07ec55f002e2a4a072d1f100fb00e48ac407780ee039403e8a1f0ef21c343ef8039001a2e3c51640e5801a005c1cb40b5802e003450e40899236291a03ec00d145a241403e84090192) (q (ReplayFast.packedGroup 6 0x9940b382b10e3e00dc05e92f70156247481988a500f21a7414c8745115a05e2055c0bd050605f40b3878702de0ae405587a302ba040e17982c881db1f4c01b87e9157626a48ba81a102de0a0c07680bd25ee040c5aa874500ee01e4251891d0571040e37d862b03b903b68ba816f05621fa4034898b0dfe0ae45b885ff1ebe20fc24640bb95a61fa40c04015809e00dc21e801480b31e5c8de915905260c1a00ac7f9056a005405d816f00b2104c2ba89ef03022b044d4871f048e3d7c41e893b091a208c56740bb8176019c2ba83e3056226a411240bb8ff2016605d805906c502ee1398131135206f2051c17102f645d40c0404f8146013c15e82ea8147013c00980a30e3e509c0768aeb081602ec56640ed8e3e1fac0b8824d0177208c3cb8131037606f2051c04f020604ec15b821a809f017c00980a30506509c02740a3802602ec14180358c5a4f6c0084013814605bc00980ed0466005401a8199140a128c50d413b82a21fac64740ed80260a0a05dc81700fd004e07687d321fa004c027805f0176040e12a87eb156a1044566404f8c5a0af413182550fd24d1a009c0ed03120d143e9800f014605bc21d843d009e18b415e8011017a004c3cc889b0cb20564277869a80270af431680110e3e004c8199459052a0cbc8ed870f24721962009d0fd057a0684316801102760a64265816f0572004c2f48f5f0e7e4efc41a4013899618b4008816f034202ac40a87e900260ab432c40ab8996059c38a81530bd23d7c04f87a30dfa20e441a93c11146219482c902305423e3c40682c50b8214342a385450d161a1c336821c809f1c7c0e7805f01e6053c333871f00be03cc87e81d7087a013c2ef87eb027206040bc81030c2648cc3c987a311b2059c17288c701562474266815c829f1c7c9af800f05021c8c038835d19ee098419794ce820743f43f5813900be1c7c41181d10dee226c2ef82b102f2184c91987a311b60b9448e945b12ae130c0ae817702cd03ce87e87d3104606f2076c0a301da26a40e680f300be04c408187eb02e2271c126410381e6017c09881cd01da1c7c00780110f2a271c1ed8939145206a438185eb025628ba079c1cd01da1c7c08f800f087618b415e8011019202f40d083f105721c0c8199459075a0a5419791db00ba1a442bf851b08cd03b60a887eb0fd2004464787f907cd028e0c682eb01460b3402f80e5935203ca051c43d031a073421b8e9905d60b3402f83bb14b6493a04ec62502f1018e38d9458804f01443af81cf10d606dc2a8825d004e010498d93530c8e1d643af8751060e371a013c1cf026601443af81b709a21d643a88063004e10aa031c1330e220732005c86b03d2002c4894027862a0272005c3e910d6002c27a8cd301160424015819301ca1104299865704ae08f2005c00b011604240e58192801721ac0d18943034e06e472183e910d606e44ff8063001619640288dc70eb2229c95e400b81da06e41f4886b02d249642f38027020639042b5850d029e38fc9d884f109c213dc93588b31162225484492830016028c15d82c1058608c414680f7066a0c3448641a78892331a0d1d24910d606b40d1812919ce338431c803714e1018e1f4924910d614ec17f808b0212064c0318cb924e2196465f863714e2078c65d84410615018e924886b0a7606e40e28e0d24e2382c32c82ff1c1218cc6e392710cb2382c3198a7104be069c031430b8a6608f217fccc30372383a177c6d925660e6a163c91305d50a6e4ab849e827b0d3c012879d027a0e9a11dc23b01ee198a14cc98f02b9095e18582fe845739f407084d718b5038607089c282d7054c2fd81b482a3095c0b84085839e054437f8705214e022ca358c5f0cb2195c02a80d5242a49c4884816b075602142d08373045601dc15c81d10ffa04e2042c0292756124c12284d903f602120d0c2470271032642a817080d315cc4664019803215248538f6d0f3a01a201bc037019105fe16d8372806f05fc01b865882ff0684611817f1ad5068632c8733006f06840d3803682ff068414c83e90cb200de00a8a570df21fe45348321056a162c2d585a914c605fc201877505de14fc1238a43126e24d414d8865117a0b1c2ad822b08e600dc53a42998e661ad434e83e9002a0a62187cc8d1d42114477c430587e6448217fc6431da219347a942f38f3a27742a6889a85e317f42f58b38859f0fec1fb8138859b18b416642738f2e09ca166c1df0021098e15b8010848f069c3f58c4f15321fe400a8a9115122a341778935117a19642c5910708d211cc13141ed801e0e341c9873683970fa402241a787f60baa079c40906c6079c61e821a81af208406b40b5816a391c6b381ed1da102d677a8558816702cc0db81f901e602d40fc81b7039e370c5e58ed0816b073c05a40f383f206dc0e78a2d016b000c05a80e903da0b3a059c1cf26fe08cc0f781cb167a371c0d385fd0c7e02cc26880f2834f072c11981ef039e371c31f824900c60bc40d341cb846607bc10887eb039616b412380631d9d02ce0e7813301660b320e5c23303de073c17980e9281a187430d81ca85e707bc124863f039e0bc609985c501e708a402cc3450fa6003c8ac895b0f2e0eec07980590d6a158c1d4423384660662176c07500da169c37042eb85d60a0a0ddc131001e031c8ac83bb0502) (ReplayFast.packedGroup 6 0xde4ca84b90f5a00dc14d9025010202fa01bc00f039a1c4428184fd0d1a147c29240178972003402f825d06fe1c241248f9d08c249f465080b706e204dc067803680270034004805f05d6010c032801309f202ac02e825d076a250c52d86390c9a005a02ec7d10b8e0c72009c2eb0012003402f804300ca42e44898ba30b8e18e400885892006004c4a24043801a002402f8445060a02cc27c84bd0da201740a580b700a2062c0c380430eb61eb41b983f526b200a412282db0e65010e0c682eb0fa2135411c864d0d0613840af80c5040218e42478d691d8a39e413e8042818b0bac26a8239039a039433440b78ece1d642a7883706e502ce004805f05d6135411c8305088a003400780ab00ea1d9c3ac85c7016e02cc3de8373098201740b28205072a18e42f640b7801e13443e8863f12a60bdc9bf8335024641e414e9277061100de2e387590ece017c2688037016e4dfc7dc8308816f135412580b3801e1f441dd82f906ba081c066820480eb00343e88051031a062c2ce82a90f62092a004c05f0012171c26887d1132a01d444d87951fda02cc05ac01d011a24744c180de8167134411440758012171c3e88995001e0074268870b016609c493893810cea042464187bf00ea01b44138793093a0234381822b085e0c040a040b38fa22654004801d009a13547f68429039a02343888057135205aa026c2eb00ce10a4026886b1289028e3a481e303ea05c204fc019031a07ba04ec019032d021638f832b01464192013d06911ea1cca00cc1df003201841754019804e006400590b10cb2195c06a9112804f021409d801d011a196404281e5039e006487b865704d20354938802722260a0c1288ba3042a0f544d4842a810b04ec00590990cb1010606880fb06dd006609d8657214e01040938019003a180493d808505050106093800b059a0a0a000c01d041e02740c0800b017a01047a08197135204e404f82cb13060ae40008f5f106a408c9bb81b4813f04e415880bd0e3e083c32b87a30bae0ae404f88a50531027e209820f0b7e237c449817d02720b3c1d887a308a6054c1909458813b002c0cb8e8d07d2107c00e8283002a1c7c04e81030595027600e820f083e3ae204ac19700150236076812080ff0bc403f4041850605cc05e4027813a0572005c01d00162e643718bff0db62144a2c87d103a602bc81f400b8012196400e800b03d607940b2800f021e0e0c1d0894a8017002401392490082002c04a808d0d7a179c3a2875b03be10b4a2f8915013e5164057409f803a009c924800b011a025400485e70eb61af43a280410af2059c1f2842d122a30a41af84ab06d2077c9bf886b0252294c0e989870896027c0e4847f1429027e00e80272492294c04a8009011a077c2f3857903a6261c11780e905e20aca04ac0272492002c046937f0d7a02540b48041221216cc8c6929c812b0d14020899510c610b448a8732811b1964004400b804e492400e82eb0016010443582af0855009e0048659004e0234004801d021e167c2d18041085210ac1a1879d02320c4401d83a9018a07b404a408d804e00243fc886b0506002400e81df047e17b4015c0af026a0b2a013c0270cae0022013c00f10d6002432c802700561ca40b2811d2226035a015c86b004e002430082690cb20074094802b26fe035414182b9013e04e2015c0090cb20b1c0e680d50a6226a406d4027801209a400e8659051617b406a8282801300ac0049249011a02dc01381f910d606dc08582571459023601381b7003a009c0fc80b480131bb437187d30056009c51089d317da2f9473e83190aca142c290857b17ce2f7404684e10256076c0044095839a08840f4402b804e00740db81f914a5009e00e80b3004e044c2ea85510a92050c0b18df90fa249243b3870905d62f5c0ba8151039a092c11682d5012a00aa013c01d0166044c00e81e50ba21f4417580270015044e26b8113003a01040f28deb08e1044e089924909a2052461e814305d601b42838154829307bc0a44113822609220aac133047d05360aa814d1c09059e37386ef0a420b7a076c16701da351c0f08e0480f31c4403c412182f20762000c121000105e64cc81f0821f003c1498382802710c400940418082081c00e404d9e82007402681bf021e025c04d4105832e3d043a887590b8e04120bbc1e11a6e06cc64d417183821f9a0b7d1ed06ee0c24099416b983e43120b3c0ed03c607dc6a04151803a21ac11f80271225036e88980da829f0aac0b5413b859a0baa08dc11b02f61fac55a87f9044e27aa08dcc0902f504461a8811a81c71f4407140f384c6075201ac425006901663ad805881db07d40f94087aa3e021a068c0d1022101863168010806f171c030401d806e0072073c7b9052d02ae26d81ae81470e7421440438086039a03cd2131f9a140a034d271171d01661c7819e809f003c02c4015809e005402f801d081e105420980690e3e01e40b880f3030101e602f801d082a01a438f8413081e1fac57580f3159901a655a87eb02f50056027843b086e10f401b840f082a104c00a80c9017603b40bd80a31352068413281671d1a0ac438f817d006e0a0c00780791192064403483c913164ca40bc86ff129a0ae40e8809f0ede1a7c0428299268a121c192839904b233fc2c5921b070d01e63e989a90342)))) (q (q (ReplayFast.packedGroup 6 0x2bc38191db0cb2167c34b800f000649c42c580010486175c100808b000a066c08a802720da293409787310e661aa404986e30d3a19ec03d806b06e61e141f483af0016235c6d082410eda1bec011400b8006195c32c92710032022c121806123b602bc2cf8201000a066c08a802720da293439987030e62157443890790d3227cc047850d006500160019271000243f41a2804515ee009c94a8a4d03f61ccc03192990125000e00289a9000a4dfc3828001003e000c2138c1f171a002a006c0990531000e0028003000253ec00f81e7010e04b2002c003000a003400582bd047e06dc099800919610036005800d004a000c07c82a5068a4cbc0c2400d801e001401280290502003401b8005004200340018c45057a0c8c54c40378002111c07387328053001415e8239001a095a010c025039a509c08d400d8006009400282bd15ee00340e68345265e046c0db8133013e002445f82390e3600a410b8e8101f20612002c025001a000c00081cd044a0d1401b823f00be006432c80af0042009c381918d252a17643998005012500de02f8af7004a0734010c00b053a1964030857700410096012805f0006244c0e18af7001a44ac0058001006e0f041e1813100761ccc17186ab1efe53a40238427025900ee23692e3174d00de001836d196600c635a8290804b002c0308019001a44ac00181c3122619640578af723b6167c381869704a50036001800d01a6244a006c0d300060fa400681cd07a600544d8400d8dce1b7c00682d10e61007e0018001084e079c4d8400d8006244c16982d71445000e00580310006003401b80b104760822006c001084e0f4c0224003801a1964018800d0006002c00c800124b249240578025003e08143818287006e1f4c058811b008a2294065835f01b203dc006800b057a00040d08323017202ec2278806806f002c9248207006200d60008426806700040ad403180060034005806123b6006432c80af0b3e1c0c34b400d801a0d640078031006601743b440338ebe229a018c0030eb20142006c031001a1d64124400d80620dfc001800d001e3b7c95e805e806306dc0014029800209b424b826e8007002c01882bd0c5a004408680290002492410280cb000602c403f4031800200c40838033040a002a019c00b005249ec0018031047217dc2f88033281a09d49234033867a08e2018c05f0f2a04c417688788053195c27a835f00524e9401893111a9100c6007828100bd00a60058dcd029e000a00bc2230ce1004e0008239035500060008017217200a2000c031000200cc02f81cd0fa6004c00540178066005c0e687d3006e00a200bc0170053000402f4017806200043cb80290bce1f447a0801680530d0c92480430f2e00c40198f41006a229c0c78995063630f4020819d005100d60848f410f2e065c97b8e8d114e08d44459437075219dc0444013842a013a000c1270062002c01a826b0cae00c47a086590026196400c8031003a0234045819500020374868813d2225000600c8031003a02340458195022e3d043a28055000100ce018803300be00c40218f41132a02c401880430076065c0828c3d0b8e0f7c33a403b8076017c0188033816200ca021c031001500ee01d807d018d00ee01883ff006500d60198031806a196401880350c5a098c0e6801100ca1d142a6854b028e010c09f80190686167c2d1803b0a6e01d40ba81ed014e0ccc6254075806a18b400880650e8a153409f826300320d0c2cf8537084a168c01d8031039a003c1ae823705ce41f40ac8499018604041294065806200d4316801104c60734021813f0f3a0d0c36d86e30ebe16240328373280241f416d872d049614d2032c0350c5a004409f84b30b3e1b8c0188263039a42b41db4043827e1e741a1835f00ca500483e80430dc612cc0b4859f024a009429a82a28087179c32c4035806a108410682b70fa6003c021805f0f2e0eec434875d1052276a021c031006a017c21083ff0fa606f201ac031039a017c3cb81ba806300d485c805f068600d41ba8371077242e4007862d00320044131879d027e19642cf83b70086070c655855d07b603fc36d86e30dda1cbc8da803103a61c62021c37506e20a3c00c862d0022167c00780af0e061a5c0218913017a032403b855d110246d4399884f210621d414c82210812086414f81a080871c0c83680f90152094c39886e3014100d60218659008618b4008879d027e01942f3816924e21b6c3718125006a009403a80f30a6a1caa03ac0430c5a00443ce85e70dc61b6c938859f027e0edc10280f70e6101962c086bd0b11010e021805d8262017a021c05f006f1e5c10f4033813a002a014c01d001602547a086a50212209c92489950b8e060a00bc1b70361004e087909880131344004800f00be004c5c79159083a2cf42a481ef013e1e549ba91ed092a135407184fb0f7e0174924848b06ee1b443818503015a011c11080328027002402f800f09a21f4400680130972005c0c685c70316061c4ca9219006e116c01480650142010c1768075034a080c38192050e6501d63dc83a500de1c0c28180ad0095010e032818d0972003c26887d10472118452d8cb306da0884174868d0512149201bd26500b900a625c84d508c20c1422285c7031a003426887d100ea00a401b81a50ad20dcc7de80790489) (ReplayFast.packedGroup 5 0x1d9c1b68013001a06dc099818b0012005c35c80190062169482840199966003200bc4f9002d004e00680730786004c0e6804b0006004c0e68221001a05a40b080050016007412f8018803b003400981cd000a0bb41ef40199e5208e2009c00500021c1400c832b03ce53ec00683c3001e000c00e87270262004c0b487ad003e24e43b3867d01060b844a24013801a006400182ed00020caca7d83c30d2a007c0348012803b00341e1801d0f85007e1b982db06e1007600c800d078605a40d2817f19650066006801b00321aac9f8401b801a000c15e809c803301b4000800b0032059400d81b7026641e40e38906803701b400c8165003a01cc00683c3000205a465393090016169c11c87050006185c1d681f906e208b43f3864f04b61d241c0801a8033002c03980030002006411c801f03fa07fc36380f4803f002c3828019047200341e1806d000605b4084801d003e06dc49681f900b5007e00e800b000600040c580f5103e1fba00ec00b00021c7c38e890680330bb40064015836e095a006c00500bd002e000800b0852002c001800d0212209c00088ff011a0072006c00b000210a400a800b001e000c9d59183032e3d0400e800500020234045886b049e09fc00685c90032007c02f841904f21ebc34c894501c20734011870518c1007e00c80030016065c00e80151e820234435800d0b920844341801f013625146dc8e0506ba00fc73a8023029a37fc075827b0041008e0018f4121664b4c18188e90399008673a805300063d04435918300020c8415f832901820bd473f852f0399007e005800100cd0066001800b032e007400a8f41011a21ac00685c9104e045c9d5808b049e0bbc1b981cd11720b5422180dc802b000c0059183003a0014000925b01e2411c47e8fed05f6055c0398565002a00640e68067010a0b7413381771cfe3ad474d805319ba357c13b803d11a226f425f40198002002c21440158006002c0008f410099002e001826b001500360518b9e8017001402f800b008a0fa487e801d00063d040028001002a0034017809714320bf404d400d8002095c016400b808a001402f800b09aa06da005c01d00063d0400280011fda0234099870300ae11c405a40058006000432b82430cb200649388005003a3d0404a83c525ee233c058800b011a02ec045886b0222003c0228027252a07ec12286ff23ba4034015804880170064002800322220064002804501290016001800504d6001432b801900c202bc38191db0cb2167c34b8034800b195c00c8061015e0014638870323b619642cf86970002090c5cb8daf041615dc44d81e70019001632b801900c2)) (q (ReplayFast.packedGroup 4 0xc004871f002e1ce400c40178e3e004c00680030e06005c048898b09021cc461980fc8033006c0038009003232ac00d8132803307341ae82a68013000421381e70036001c0058013001a003c00e8019003e09e42a484d5068e016433e861710fe008436980e302de04cc00480ad04423c6a010c001084e079c006801b000e0f0400580e701de251407c8732803f006c003800d0002109c0f383c10016004c0018145047226f407384170e66204407b8335088621d200ec01b000e002c00687950f62107200cc00f00060f6c00e87030031007600d8001084e079c0958b9e8033006c001800f00f60f6c08f81b70d85005e006800f0006172c49c4007801a005c0038695003e07341b84007801a005c00e887f0016006411c8013000e113400080471379001e00e80030026000400c8145039e0804003401d801a0074360828528460dca00ec00d0002329c355837c803300340078f8c802f002c00680170072000c0098001028a0734382824b003208b405282d90ec21d6c3b383490bba19f445c8427248e082a00cc00b002e000c009824b003200742ce85c90b8e2bf422b401d836e0066005800d002e00e40e687050496000c3a4861708ea1c749d283ad0426007c1874017802e32ac1b883470692000c30b93d2802f0dc41a48003068e) (q (ReplayFast.packedGroup 1 0xf641ea80090e4601c4140803900de30bc189871f065e5332004c00b002200140038003031a0052003c003000e04240098124800f0034098801b000e) (ReplayFast.packedGroup 0 0x175800500be001c001800b03120d140078001008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33247 : (runProg 6 (evenMask 217) (s33247,get4 s33247 0) p33247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h32 h63 h64 h78 h80 h90 h96 h104 h106 h111 h120 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33247 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z745,(R Z4846 u78 78),Z745,Z745⟩,⟨(R u90 Z1533 90),(R Z6318 u80 80),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2376,(R Z7191 u80 80),Z2376,Z2376⟩⟩,⟨⟨(R u1 Z186 1),Z3591,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z987 4),(R (R Z5101 u63 63) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1763 u106 106),(R Z6608 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2610,(R (R Z7417 u80 80) u104 104),Z2610,Z2610⟩⟩,⟨⟨(R u1 Z392 1),Z3799,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1157,Z5673,Z1157,Z1157⟩,⟨(R Z1972 u104 104),Z6834,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7657 u111 111),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z618,(R Z4476 u106 106),Z618,Z618⟩,⟨Z1349,(R Z5972 u80 80),Z1349,Z1349⟩,⟨(R Z2237 u111 111),Z7009,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z4876 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1591,Z6414,Z1591,Z1591⟩,⟨Z2414,(R Z7245 u111 111),Z2414,Z2414⟩⟩,⟨⟨Z250,Z3674,Z250,Z250⟩,⟨(R u53 Z1033 53),(R (R Z5192 u63 63) u127 127),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1817,Z6732,Z1817,Z1817⟩,⟨(R Z2691 u56 56),(R Z7440 u80 80),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R Z464 u26 26),Z3858,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1182,(R (R Z5724 u63 63) u127 127),Z1182,Z1182⟩,⟨(R (R Z2024 u104 104) u111 111),Z6854,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u117 Z2844 117),(R Z7738 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z654,(R (R Z4620 u63 63) u127 127),Z654,Z654⟩,⟨Z1386,Z6058,Z1386,Z1386⟩,⟨Z2274,(R Z7053 u80 80),Z2274,Z2274⟩,(R u64 Z3057 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3467,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u90 Z905 90),Z4935,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u32 Z1618 32),Z6502,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2467,(R Z7300 u80 80),Z2467,Z2467⟩⟩,⟨⟨Z306,Z3713,Z306,Z306⟩,⟨Z1090,(R (R Z5453 u63 63) u127 127),Z1090,Z1090⟩,⟨(R u68 Z1864 68),Z6760,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2710 120),(R (R Z7468 u80 80) u104 104),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z540,(R Z3977 u78 78),Z540,Z540⟩,⟨(R u57 Z1254 57),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2089 57),(R Z6902 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2922 57),(R Z7794 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z670,(R (R Z4708 u63 63) u127 127),Z670,Z670⟩,⟨(R u90 Z1435 90),(R Z6148 u104 104),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2320,(R (R Z7079 u80 80) u111 111),Z2320,Z2320⟩,Z3102⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3528,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z956,(R Z5019 u106 106),Z956,Z956⟩,⟨(R u65 Z1698 65),(R Z6548 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7362,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z3750,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1117,(R (R Z5558 u63 63) u127 127),Z1117,Z1117⟩,⟨Z1924,(R (R Z6787 u80 80) u104 104),Z1924,Z1924⟩,⟨(R u117 Z2742 117),Z7574,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4157,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u90 Z1327 90),(R (R Z5836 u63 63) u127 127),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2161,(R Z6939 u80 80),Z2161,Z2161⟩,(R u121 Z2941 121)⟩,⟨⟨Z714,(R (R Z4758 u78 78) u106 106),Z714,Z714⟩,⟨Z1496,Z6256,Z1496,Z1496⟩,⟨Z2353,(R Z7139 u104 104),Z2353,Z2353⟩,(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3352,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z755 u80 80) u111 111),(R Z4851 u78 78),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1553,(R Z6330 u80 80),Z1553,Z1553⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z7196 u80 80) u104 104),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩⟩,⟨⟨(R u65 Z208 65),Z3596,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1004 68),(R (R Z5137 u63 63) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1787,(R Z6644 u111 111),Z1787,Z1787⟩,⟨Z2635,(R Z7421 u80 80),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z418 65),Z3805,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1163,(R (R Z5686 u63 63) u127 127),Z1163,Z1163⟩,⟨(R Z1976 u104 104),Z6839,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2785 117),(R Z7682 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z639,(R (R Z4512 u63 63) u127 127),Z639,Z639⟩,⟨Z1363,Z5994,Z1363,Z1363⟩,⟨(R Z2241 u111 111),(R Z7019 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,(R Z4884 u78 78),Z859,Z859⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6428 u104 104),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2425 u63 63),Z7261,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z258,Z3683,Z258,Z258⟩,⟨(R u117 Z1056 117),(R (R Z5257 u63 63) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1827 4),Z6737,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2696,(R Z7448 u80 80),Z2696,Z2696⟩⟩,⟨⟨Z512,Z3862,Z512,Z512⟩,⟨(R Z1205 u56 56),(R (R Z5742 u63 63) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2029 u111 111),Z6865,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u120 Z2898 120),(R Z7754 u104 104),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z658,(R (R Z4647 u63 63) u127 127),Z658,Z658⟩,⟨Z1391,Z6070,Z1391,Z1391⟩,⟨Z2285,Z7059,Z2285,Z2285⟩,(R u64 Z3071 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3472,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z926,(R (R Z4965 u63 63) u127 127),Z926,Z926⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z6512 u104 104),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2472,(R (R Z7304 u80 80) u111 111),Z2472,Z2472⟩⟩,⟨⟨Z316,Z3721,Z316,Z316⟩,⟨Z1100,(R (R Z5480 u63 63) u127 127),Z1100,Z1100⟩,⟨(R u53 Z1879 53),Z6767,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),(R (R Z7475 u80 80) u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z545,(R Z4025 u78 78),Z545,Z545⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5795 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2121 121),Z6913,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2929 57),(R Z7819 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z676,(R (R Z4728 u63 63) u127 127),Z676,Z676⟩,⟨Z1469,(R Z6176 u80 80),Z1469,Z1469⟩,⟨Z2330,Z7103,Z2330,Z2330⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3534,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z966,(R (R Z5028 u63 63) u127 127),Z966,Z966⟩,⟨Z1712,Z6554,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7373,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z3758,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1121,Z5570,Z1121,Z1121⟩,⟨Z1942,Z6802,Z1942,Z1942⟩,⟨(R u117 Z2747 117),Z7597,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4188 u63 63) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u90 Z1331 90),(R (R Z5846 u63 63) u127 127),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2198,(R (R Z6943 u80 80) u111 111),Z2198,Z2198⟩,(R u121 Z2945 121)⟩,⟨⟨Z718,(R (R (R Z4767 u63 63) u78 78) u127 127),Z718,Z718⟩,⟨Z1500,Z6280,Z1500,Z1500⟩,⟨Z2357,Z7154,Z2357,Z2357⟩,(R u64 (R u32 Z3277 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z762,(R (R Z4860 u78 78) u106 106),Z762,Z762⟩,⟨(R u32 Z1558 32),(R (R Z6340 u80 80) u111 111),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7200 u80 80),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨(R u65 Z218 65),Z3617,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1012 68),(R (R Z5164 u63 63) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1802,Z6676,Z1802,Z1802⟩,⟨Z2649,(R (R Z7428 u80 80) u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z427 65),Z3823,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1172,(R (R Z5697 u63 63) u127 127),Z1172,Z1172⟩,⟨Z1985,Z6843,Z1985,Z1985⟩,⟨(R u117 Z2789 117),Z7701,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z645,(R (R Z4552 u63 63) u127 127),Z645,Z645⟩,⟨Z1370,Z6009,Z1370,Z1370⟩,⟨Z2246,(R Z7034 u111 111),Z2246,Z2246⟩,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3430,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z885 u26 26),(R (R (R Z4893 u63 63) u78 78) u127 127),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z6450,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u64 Z2457 64),(R Z7287 u111 111),(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R Z276 u78 78),Z3690,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u117 Z1064 117),(R (R Z5284 u63 63) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1834 4),(R Z6742 u104 104),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2700,(R Z7454 u80 80),Z2700,Z2700⟩⟩,⟨⟨Z518,Z3874,Z518,Z518⟩,⟨(R u120 Z1221 120),(R Z5759 u106 106),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2051 u56 56),(R Z6878 u111 111),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),(R Z7763 u111 111),(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨Z662,(R (R Z4671 u63 63) u127 127),Z662,Z662⟩,⟨(R u32 Z1401 32),Z6084,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2291 u106 106),(R Z7065 u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3088⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3491,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z941,Z4995,Z941,Z941⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z6524 u111 111),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z7335,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z323,Z3729,Z323,Z323⟩,⟨Z1104,(R (R Z5502 u63 63) u127 127),Z1104,Z1104⟩,⟨(R u117 Z1905 117),(R Z6773 u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2732 53),(R (R Z7483 u80 80) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4048 u63 63) u78 78) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1279 121),(R (R Z5810 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z6923,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2933 121),(R (R Z7834 u104 104) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z706,(R (R Z4732 u63 63) u127 127),Z706,Z706⟩,⟨Z1473,Z6200,Z1473,Z1473⟩,⟨(R Z2345 u111 111),Z7123,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3543,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z970,(R (R Z5041 u63 63) u127 127),Z970,Z970⟩,⟨Z1726,(R Z6580 u104 104),Z1726,Z1726⟩,⟨Z2582,(R Z7392 u111 111),Z2582,Z2582⟩⟩,⟨⟨(R u4 Z352 4),Z3778,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1126,(R (R Z5585 u63 63) u127 127),Z1126,Z1126⟩,⟨Z1955,Z6819,Z1955,Z1955⟩,⟨(R u117 Z2752 117),(R Z7624 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z602,(R (R Z4252 u63 63) u127 127),Z602,Z602⟩,⟨(R u90 Z1337 90),(R (R Z5861 u63 63) u127 127),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2213,(R Z6989 u111 111),Z2213,Z2213⟩,(R u57 Z2949 57)⟩,⟨⟨Z722,(R Z4819 u78 78),Z722,Z722⟩,⟨Z1508,(R Z6298 u80 80),Z1508,Z1508⟩,⟨Z2361,Z7176,Z2361,Z2361⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z780,(R (R Z4866 u78 78) u106 106),Z780,Z780⟩,⟨Z1565,Z6394,Z1565,Z1565⟩,⟨Z2406,Z7234,Z2406,Z2406⟩⟩,⟨⟨Z236,Z3641,Z236,Z236⟩,⟨Z1023,(R (R Z5177 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1813,(R Z6716 u80 80),Z1813,Z1813⟩,⟨Z2663,(R Z7434 u80 80),Z2663,Z2663⟩⟩,⟨⟨Z436,Z3837,Z436,Z436⟩,⟨Z1178,(R Z5709 u106 106),Z1178,Z1178⟩,⟨Z1998,(R Z6850 u104 104),Z1998,Z1998⟩,⟨(R u53 Z2822 53),Z7733,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4586 u63 63) u106 106) u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1376,Z6040,Z1376,Z1376⟩,⟨Z2264,(R Z7047 u104 104),Z2264,Z2264⟩,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3455,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z897,Z4909,Z897,Z897⟩,⟨(R u32 Z1614 32),Z6494,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u64 Z2462 64),(R Z7296 u80 80),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z291,Z3696,Z291,Z291⟩,⟨Z1070,(R (R Z5306 u63 63) u127 127),Z1070,Z1070⟩,⟨(R u68 Z1853 68),(R Z6749 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2705 120),(R (R Z7458 u80 80) u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z531,Z3878,Z531,Z531⟩,⟨(R u57 Z1248 57),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2055 u56 56),(R Z6895 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2917 57),(R Z7782 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z666,(R (R Z4692 u63 63) u127 127),Z666,Z666⟩,⟨(R u90 Z1423 90),Z6126,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2295,(R Z7073 u80 80),Z2295,Z2295⟩,Z3098⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3501,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z948,(R (R Z5011 u63 63) u127 127),Z948,Z948⟩,⟨Z1680,Z6538,Z1680,Z1680⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R Z7350 u111 111),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z330,Z3737,Z330,Z330⟩,⟨Z1110,(R (R Z5531 u63 63) u127 127),Z1110,Z1110⟩,⟨(R u117 Z1913 117),(R Z6782 u80 80),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2738 117),Z7508,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4120 u63 63) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u90 Z1317 90),Z5821,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2154,(R Z6934 u80 80),Z2154,Z2154⟩,(R u121 Z2937 121)⟩,⟨⟨Z710,(R Z4751 u78 78),Z710,Z710⟩,⟨Z1481,(R Z6212 u104 104),Z1481,Z1481⟩,⟨Z2349,(R Z7131 u104 104),Z2349,Z2349⟩,Z3203⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3579,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z980 4),(R (R Z5055 u63 63) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1750,(R Z6592 u111 111),Z1750,Z1750⟩,⟨Z2600,(R (R Z7408 u80 80) u111 111),Z2600,Z2600⟩⟩,⟨⟨(R u68 Z372 68),Z3786,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1141,(R Z5665 u106 106),Z1141,Z1141⟩,⟨Z1968,Z6829,Z1968,Z1968⟩,⟨(R u53 Z2761 53),Z7639,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z609,(R (R Z4418 u63 63) u127 127),Z609,Z609⟩,⟨Z1341,(R (R Z5872 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2223,Z7002,Z2223,Z2223⟩,(R u121 Z2973 121)⟩,⟨⟨Z728,(R (R Z4839 u78 78) u106 106),Z728,Z728⟩,⟨(R u32 Z1515 32),(R Z6310 u80 80),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2365,Z7180,Z2365,Z2365⟩,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z748,(R Z4847 u78 78),Z748,Z748⟩,⟨Z1535,(R Z6324 u80 80),Z1535,Z1535⟩,⟨Z2377,(R Z7192 u80 80),Z2377,Z2377⟩⟩,⟨⟨(R u65 Z202 65),Z3593,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z990 4),Z5108,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1764 u106 106),Z6612,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2611,(R Z7418 u80 80),Z2611,Z2611⟩⟩,⟨⟨(R u1 Z398 1),Z3800,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1158,(R (R Z5679 u63 63) u127 127),Z1158,Z1158⟩,⟨(R Z1973 u104 104),Z6835,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7663,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z625,Z4489,Z625,Z625⟩,⟨Z1352,Z5981,Z1352,Z1352⟩,⟨(R Z2238 u111 111),(R Z7010 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3415,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z4881 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1593,Z6416,Z1593,Z1593⟩,⟨Z2416,Z7248,Z2416,Z2416⟩⟩,⟨⟨Z251,Z3675,Z251,Z251⟩,⟨(R u53 Z1038 53),Z5220,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1818,(R Z6733 u80 80),Z1818,Z1818⟩,⟨(R Z2692 u56 56),(R (R Z7441 u80 80) u111 111),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z466 u26 26),Z3859,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u32 Z1184 32),Z5730,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2026 u104 104),Z6856,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2845 117),Z7744,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z655,Z4625,Z655,Z655⟩,⟨Z1388,Z6060,Z1388,Z1388⟩,⟨Z2275,Z7056,Z2275,Z2275⟩,(R u64 Z3058 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3469,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u90 Z908 90),(R (R Z4936 u63 63) u127 127),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6506,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u64 Z2468 64),(R (R Z7301 u80 80) u104 104),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z309,Z3716,Z309,Z309⟩,⟨Z1093,(R (R Z5463 u63 63) u127 127),Z1093,Z1093⟩,⟨Z1871,(R Z6761 u111 111),Z1871,Z1871⟩,⟨Z2716,(R Z7470 u80 80),Z2716,Z2716⟩⟩,⟨⟨Z541,(R Z3980 u78 78),Z541,Z541⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5786 u106 106),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2095 57),Z6906,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2926 57),(R Z7797 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z671,(R (R Z4725 u63 63) u127 127),Z671,Z671⟩,⟨(R u90 Z1436 90),Z6156,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2321,Z7087,Z2321,Z2321⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3530,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z958,(R (R (R Z5020 u63 63) u106 106) u127 127),Z958,Z958⟩,⟨(R u65 Z1700 65),Z6550,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7364 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3753,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1118,Z5559,Z1118,Z1118⟩,⟨Z1935,(R Z6788 u80 80),Z1935,Z1935⟩,⟨(R u117 Z2743 117),Z7579,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4185 u63 63) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u90 Z1328 90),(R (R Z5837 u63 63) u127 127),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2162,(R (R Z6940 u80 80) u104 104),Z2162,Z2162⟩,(R u121 Z2942 121)⟩,⟨⟨Z715,(R Z4760 u78 78),Z715,Z715⟩,⟨Z1497,Z6260,Z1497,Z1497⟩,⟨Z2354,Z7141,Z2354,Z2354⟩,(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3353,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z756 u80 80) u111 111),(R Z4852 u78 78),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u32 Z1554 32),(R Z6332 u80 80),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z7197 u80 80),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩⟩,⟨⟨(R u65 Z212 65),Z3613,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1006 68),(R (R Z5147 u63 63) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1793,(R Z6654 u104 104),Z1793,Z1793⟩,⟨Z2639,(R Z7423 u80 80),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z421 65),Z3806,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1164,Z5688,Z1164,Z1164⟩,⟨Z1977,Z6840,Z1977,Z1977⟩,⟨(R u117 Z2786 117),Z7688,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z640,Z4520,Z640,Z640⟩,⟨Z1364,Z5996,Z1364,Z1364⟩,⟨Z2242,(R Z7023 u104 104),Z2242,Z2242⟩,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3425,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R Z4887 u78 78),Z864,Z864⟩,⟨(R (R Z1603 u96 96) u127 127),Z6430,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2426 u63 63),(R Z7262 u111 111),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z264,Z3684,Z264,Z264⟩,⟨(R u117 Z1058 117),(R (R Z5267 u63 63) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1828 4),Z6738,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2697 120),(R Z7449 u80 80),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z514,Z3866,Z514,Z514⟩,⟨(R u120 Z1212 120),(R (R Z5746 u63 63) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2031,(R Z6870 u104 104),Z2031,Z2031⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),(R Z7755 u104 104),(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨Z659,(R (R Z4648 u63 63) u127 127),Z659,Z659⟩,⟨Z1392,Z6072,Z1392,Z1392⟩,⟨Z2287,Z7061,Z2287,Z2287⟩,Z3076⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3475,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z935,Z4967,Z935,Z935⟩,⟨(R u32 Z1623 32),Z6513,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u64 Z2473 64),Z7328,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z317,Z3722,Z317,Z317⟩,⟨Z1101,(R (R Z5487 u63 63) u127 127),Z1101,Z1101⟩,⟨(R u53 Z1885 53),Z6768,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),(R (R (R Z7476 u80 80) u104 104) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z546,(R Z4026 u78 78),Z546,Z546⟩,⟨(R u121 Z1274 121),Z5797,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),(R Z6914 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),(R Z7824 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z677,(R (R Z4729 u63 63) u127 127),Z677,Z677⟩,⟨Z1470,Z6194,Z1470,Z1470⟩,⟨Z2339,Z7110,Z2339,Z2339⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3536,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z967,Z5029,Z967,Z967⟩,⟨Z1717,Z6556,Z1717,Z1717⟩,⟨Z2560,Z7379,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z346 4),Z3761,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1122,(R (R Z5571 u63 63) u127 127),Z1122,Z1122⟩,⟨Z1945,Z6806,Z1945,Z1945⟩,⟨(R u117 Z2748 117),(R Z7602 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4248,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u90 Z1332 90),(R (R Z5851 u63 63) u127 127),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2207,(R Z6944 u80 80),Z2207,Z2207⟩,Z2946⟩,⟨⟨Z719,(R (R (R Z4783 u63 63) u78 78) u127 127),Z719,Z719⟩,⟨(R u32 Z1502 32),(R Z6282 u111 111),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2358,(R Z7159 u104 104),Z2358,Z2358⟩,(R u64 (R u32 Z3280 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z768 32),(R (R Z4861 u78 78) u106 106),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1559 32),(R Z6342 u80 80),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2402,Z7220,Z2402,Z2402⟩⟩,⟨⟨(R u65 Z219 65),Z3619,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1013 68),(R (R Z5171 u63 63) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1803,(R Z6690 u111 111),Z1803,Z1803⟩,⟨Z2660,(R Z7429 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z428 65),Z3830,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1174,(R (R Z5701 u63 63) u127 127),Z1174,Z1174⟩,⟨Z1986,Z6844,Z1986,Z1986⟩,⟨Z2806,(R Z7702 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R Z646 u78 78),(R Z4557 u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1372,Z6016,Z1372,Z1372⟩,⟨Z2248,(R Z7038 u80 80),Z2248,Z2248⟩,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3441,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z887,(R (R (R Z4897 u63 63) u78 78) u127 127),Z887,Z887⟩,⟨(R u32 Z1611 32),Z6452,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2459,(R Z7290 u111 111),Z2459,Z2459⟩⟩,⟨⟨(R Z279 u78 78),Z3691,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u117 Z1065 117),(R (R Z5291 u63 63) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1836 4),Z6744,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2701,(R (R Z7455 u80 80) u104 104),Z2701,Z2701⟩⟩,⟨⟨Z519,Z3875,Z519,Z519⟩,⟨(R u120 Z1224 120),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2052,Z6885,Z2052,Z2052⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),(R Z7773 u111 111),(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨Z663,(R (R Z4672 u63 63) u127 127),Z663,Z663⟩,⟨(R u32 Z1412 32),(R Z6092 u111 111),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2292 u106 106),(R Z7070 u80 80),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3092⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3495,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z942,Z4997,Z942,Z942⟩,⟨(R u32 Z1627 32),Z6526,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u111 111),Z7339,(R (R (R Z2502 u80 80) u104 104) u111 111),(R (R (R Z2502 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z327,Z3730,Z327,Z327⟩,⟨Z1105,(R (R Z5507 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u117 Z1907 117),Z6775,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2735 53),(R (R Z7486 u80 80) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4096,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1280 121),Z5814,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u106 106),Z6924,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2934 121),(R (R Z7837 u104 104) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z707,(R Z4744 u78 78),Z707,Z707⟩,⟨Z1475,Z6202,Z1475,Z1475⟩,⟨Z2346,Z7124,Z2346,Z2346⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3550,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z973 4),Z5045,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1729,Z6584,Z1729,Z1729⟩,⟨Z2585,(R Z7398 u80 80),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z353 4),Z3780,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1127,(R (R Z5586 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1957,Z6820,Z1957,Z1957⟩,⟨(R u53 Z2758 53),(R Z7627 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z603,Z4328,Z603,Z603⟩,⟨(R u90 Z1338 90),(R (R Z5862 u63 63) u127 127),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2215,Z6992,Z2215,Z2215⟩,(R u57 Z2951 57)⟩,⟨⟨Z723,(R Z4824 u78 78),Z723,Z723⟩,⟨Z1509,(R Z6302 u80 80),Z1509,Z1509⟩,⟨Z2362,Z7177,Z2362,Z2362⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R (R (R (R Z4867 u63 63) u78 78) u106 106) u127 127),Z811,Z811⟩,⟨Z1567,Z6406,Z1567,Z1567⟩,⟨Z2408,(R Z7235 u111 111),Z2408,Z2408⟩⟩,⟨⟨Z242,Z3645,Z242,Z242⟩,⟨(R u53 Z1027 53),(R (R Z5182 u63 63) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1814,Z6722,Z1814,Z1814⟩,⟨Z2665,(R Z7435 u80 80),Z2665,Z2665⟩⟩,⟨⟨Z440,Z3839,Z440,Z440⟩,⟨Z1179,(R Z5715 u106 106),Z1179,Z1179⟩,⟨Z2003,Z6851,Z2003,Z2003⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7735 u104 104),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4588 u63 63) u106 106) u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1379,(R Z6042 u80 80),Z1379,Z1379⟩,⟨Z2267,Z7049,Z2267,Z2267⟩,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3456,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u90 Z899 90),(R (R Z4920 u63 63) u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6496,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2463,(R Z7297 u80 80),Z2463,Z2463⟩⟩,⟨⟨Z301,Z3707,Z301,Z301⟩,⟨Z1076,(R (R Z5311 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u68 Z1854 68),Z6755,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2706,(R Z7459 u80 80),Z2706,Z2706⟩⟩,⟨⟨Z532,Z3879,Z532,Z532⟩,⟨(R u57 Z1250 57),(R Z5772 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2056 u56 56),Z6897,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2918 57),(R (R Z7784 u104 104) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z667,Z4704,Z667,Z667⟩,⟨(R u90 Z1424 90),Z6130,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2316,(R (R Z7076 u80 80) u104 104),Z2316,Z2316⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3503,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z950,(R Z5012 u106 106),Z950,Z950⟩,⟨(R u65 Z1689 65),Z6542,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7353,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z332,Z3738,Z332,Z332⟩,⟨Z1113,(R (R Z5541 u63 63) u127 127),Z1113,Z1113⟩,⟨(R u117 Z1914 117),(R Z6783 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2739 117),Z7518,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4133,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u90 Z1319 90),(R (R Z5822 u63 63) u127 127),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2157,(R Z6935 u80 80),Z2157,Z2157⟩,(R u121 Z2938 121)⟩,⟨⟨Z711,(R Z4754 u78 78),Z711,Z711⟩,⟨Z1485,Z6226,Z1485,Z1485⟩,⟨Z2350,Z7133,Z2350,Z2350⟩,Z3204⟩⟩,⟨⟨⟨Z175,Z3583,Z175,Z175⟩,⟨(R u4 Z982 4),(R (R Z5056 u63 63) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1760 u106 106),Z6594,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2602,(R Z7409 u80 80),Z2602,Z2602⟩⟩,⟨⟨(R (R Z384 u80 80) u104 104),Z3789,(R (R Z384 u80 80) u104 104),(R (R Z384 u80 80) u104 104)⟩,⟨Z1151,(R Z5669 u106 106),Z1151,Z1151⟩,⟨Z1969,Z6830,Z1969,Z1969⟩,⟨(R u53 Z2762 53),(R Z7640 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z611,(R (R Z4419 u63 63) u127 127),Z611,Z611⟩,⟨Z1343,Z5956,Z1343,Z1343⟩,⟨Z2224,(R Z7003 u104 104),Z2224,Z2224⟩,(R u121 Z2974 121)⟩,⟨⟨Z729,(R Z4841 u78 78),Z729,Z729⟩,⟨(R u32 Z1516 32),(R Z6312 u80 80),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2366,Z7184,Z2366,Z2366⟩,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3341,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z753 u80 80) u111 111),(R (R (R Z4848 u63 63) u78 78) u127 127),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u90 Z1544 90),(R (R Z6326 u80 80) u104 104),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2382,(R Z7193 u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z206 65),Z3594,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z999 68),Z5113,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1765,(R Z6632 u104 104),Z1765,Z1765⟩,⟨Z2613,(R Z7419 u80 80),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z401 1),Z3801,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1160,Z5680,Z1160,Z1160⟩,⟨(R Z1974 u104 104),(R Z6836 u111 111),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7674 u104 104),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z637,(R (R Z4509 u63 63) u127 127),Z637,Z637⟩,⟨Z1355,Z5986,Z1355,Z1355⟩,⟨Z2239,(R Z7013 u111 111),Z2239,Z2239⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4882 u63 63) u78 78) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1596,Z6418,Z1596,Z1596⟩,⟨Z2419,Z7253,Z2419,Z2419⟩⟩,⟨⟨Z254,Z3677,Z254,Z254⟩,⟨(R u53 Z1043 53),(R (R Z5221 u63 63) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1822 4),Z6734,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2693 120),(R Z7444 u80 80),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3860,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u32 Z1193 32),(R (R Z5731 u63 63) u127 127),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6859,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u117 Z2848 117),Z7750,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z656,(R (R Z4645 u63 63) u127 127),Z656,Z656⟩,⟨Z1389,Z6064,Z1389,Z1389⟩,⟨Z2276,Z7057,Z2276,Z2276⟩,(R u64 Z3069 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3470,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z913,Z4954,Z913,Z913⟩,⟨(R u32 Z1620 32),Z6508,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u64 Z2470 64),(R Z7302 u80 80),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z310,Z3718,Z310,Z310⟩,⟨Z1097,(R (R (R Z5472 u63 63) u106 106) u127 127),Z1097,Z1097⟩,⟨(R u53 Z1874 53),Z6762,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),(R (R Z7471 u80 80) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z543,(R (R Z4009 u78 78) u106 106),Z543,Z543⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2100 57),Z6907,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),(R Z7800 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z672,(R (R Z4726 u63 63) u127 127),Z672,Z672⟩,⟨(R Z1445 u96 96),Z6162,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2326,Z7091,Z2326,Z2326⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3531,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z961,Z5026,Z961,Z961⟩,⟨(R u65 Z1703 65),Z6552,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7366,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3756,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1119,(R (R Z5565 u63 63) u127 127),Z1119,Z1119⟩,⟨Z1937,(R Z6789 u80 80),Z1937,Z1937⟩,⟨(R u117 Z2744 117),Z7589,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4186 u63 63) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u90 Z1329 90),Z5838,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2189,(R Z6941 u80 80),Z2189,Z2189⟩,(R u121 Z2943 121)⟩,⟨⟨Z716,(R Z4761 u78 78),Z716,Z716⟩,⟨Z1498,(R Z6272 u104 104),Z1498,Z1498⟩,⟨Z2355,(R Z7142 u111 111),Z2355,Z2355⟩,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3355,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z757 u111 111),(R Z4857 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1555 32),(R Z6336 u80 80),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2398 u78 78),(R Z7198 u80 80),(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨(R u65 Z213 65),Z3614,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5156 u63 63) u106 106) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1796,(R Z6656 u104 104),Z1796,Z1796⟩,⟨Z2645,(R Z7424 u80 80),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z422 65),Z3808,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1165,Z5691,Z1165,Z1165⟩,⟨Z1982,Z6841,Z1982,Z1982⟩,⟨(R u117 Z2787 117),Z7693,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z641,Z4548,Z641,Z641⟩,⟨Z1368,Z5998,Z1368,Z1368⟩,⟨Z2243,(R Z7028 u111 111),Z2243,Z2243⟩,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3427,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z871,(R (R (R Z4888 u63 63) u78 78) u127 127),Z871,Z871⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6438 u111 111),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2454,Z7263,Z2454,Z2454⟩⟩,⟨⟨Z270,Z3686,Z270,Z270⟩,⟨(R u117 Z1059 117),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1831 4),Z6739,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2698 120),(R (R Z7450 u80 80) u111 111),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z515,Z3868,Z515,Z515⟩,⟨(R u120 Z1215 120),(R (R Z5751 u63 63) u127 127),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2032,Z6874,Z2032,Z2032⟩,⟨(R (R u120 Z2907 120) u128 128),(R (R Z7756 u104 104) u111 111),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z660,(R (R Z4669 u63 63) u127 127),Z660,Z660⟩,⟨Z1393,(R Z6080 u104 104),Z1393,Z1393⟩,⟨(R Z2289 u106 106),(R Z7062 u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3086⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3488,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z938,Z4972,Z938,Z938⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6520,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u64 Z2474 64),Z7332,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z321,Z3725,Z321,Z321⟩,⟨Z1102,(R (R Z5493 u63 63) u127 127),Z1102,Z1102⟩,⟨(R u117 Z1900 117),Z6769,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2729 53),(R Z7479 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4045 u63 63) u78 78) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1276 121),(R (R Z5801 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z6915,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),(R Z7827 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z678,(R (R Z4730 u63 63) u127 127),Z678,Z678⟩,⟨Z1471,Z6196,Z1471,Z1471⟩,⟨(R Z2342 u111 111),Z7114,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3538,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z968,(R (R Z5035 u63 63) u127 127),Z968,Z968⟩,⟨Z1718,Z6562,Z1718,Z1718⟩,⟨Z2576,(R Z7384 u104 104),Z2576,Z2576⟩⟩,⟨⟨(R u4 Z347 4),Z3763,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1124,(R (R Z5576 u63 63) u127 127),Z1124,Z1124⟩,⟨Z1948,Z6814,Z1948,Z1948⟩,⟨(R u117 Z2749 117),Z7608,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4249 u63 63) u127 127),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u90 Z1335 90),(R (R Z5852 u63 63) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2210,Z6977,Z2210,Z2210⟩,(R u57 Z2947 57)⟩,⟨⟨Z720,(R Z4806 u78 78),Z720,Z720⟩,⟨(R u32 Z1503 32),(R Z6284 u111 111),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2359,(R Z7167 u111 111),Z2359,Z2359⟩,(R u64 (R u32 Z3283 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z770 32),(R (R Z4863 u78 78) u106 106),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1561 32),Z6350,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2403,Z7223,Z2403,Z2403⟩⟩,⟨⟨Z225,Z3620,Z225,Z225⟩,⟨(R u68 Z1015 68),Z5173,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1805,(R Z6692 u111 111),Z1805,Z1805⟩,⟨Z2661,(R Z7430 u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z430 65),Z3833,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1175,(R (R Z5706 u63 63) u127 127),Z1175,Z1175⟩,⟨Z1990,(R Z6845 u111 111),Z1990,Z1990⟩,⟨(R u53 Z2818 53),Z7703,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4584 u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1373,Z6022,Z1373,Z1373⟩,⟨Z2254,Z7042,Z2254,Z2254⟩,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3451,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z888 u26 26),(R (R (R Z4902 u63 63) u78 78) u127 127),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u32 Z1612 32),Z6454,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u64 Z2460 64),(R Z7293 u80 80),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R Z280 u78 78),Z3692,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u117 Z1067 117),(R (R Z5297 u63 63) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1837 4),(R Z6745 u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2703 120),(R Z7456 u80 80),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z525,Z3876,Z525,Z525⟩,⟨(R Z1229 u96 96),(R Z5761 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2053 u56 56),(R Z6886 u80 80),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),(R Z7776 u104 104),(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨Z664,(R (R Z4689 u63 63) u127 127),Z664,Z664⟩,⟨(R Z1418 u26 26),Z6094,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2293,(R Z7071 u80 80),Z2293,Z2293⟩,Z3093⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3498,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z943,Z5000,Z943,Z943⟩,⟨Z1659,Z6534,Z1659,Z1659⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R Z7340 u111 111),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z328,Z3733,Z328,Z328⟩,⟨Z1107,(R (R Z5508 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u117 Z1909 117),(R Z6776 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2736 53),Z7492,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4116,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u90 Z1315 90),(R (R Z5815 u63 63) u127 127),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2147,Z6928,Z2147,Z2147⟩,⟨(R u121 Z2935 121),(R Z7843 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z708,(R Z4749 u78 78),Z708,Z708⟩,⟨Z1476,Z6208,Z1476,Z1476⟩,⟨(R Z2347 u111 111),(R Z7125 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3158⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3574,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z976 4),(R (R Z5046 u63 63) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1734,Z6588,Z1734,Z1734⟩,⟨Z2598,(R Z7402 u80 80),Z2598,Z2598⟩⟩,⟨⟨(R u68 Z361 68),Z3782,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1129,(R (R Z5662 u63 63) u127 127),Z1129,Z1129⟩,⟨Z1959,Z6821,Z1959,Z1959⟩,⟨(R u53 Z2759 53),Z7633,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z605,(R (R Z4366 u63 63) u127 127),Z605,Z605⟩,⟨(R u90 Z1339 90),(R (R Z5867 u63 63) u127 127),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2217,Z6997,Z2217,Z2217⟩,(R u57 Z2952 57)⟩,⟨⟨Z724,(R (R (R Z4825 u63 63) u78 78) u127 127),Z724,Z724⟩,⟨Z1510,(R Z6306 u80 80),Z1510,Z1510⟩,⟨Z2363,Z7178,Z2363,Z2363⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3386,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R Z4869 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1570,Z6410,Z1570,Z1570⟩,⟨Z2410,Z7239,Z2410,Z2410⟩⟩,⟨⟨Z244,Z3647,Z244,Z244⟩,⟨(R u53 Z1030 53),(R (R Z5186 u63 63) u127 127),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1815,(R Z6725 u104 104),Z1815,Z1815⟩,⟨Z2666,(R Z7437 u80 80),Z2666,Z2666⟩⟩,⟨⟨Z447,Z3840,Z447,Z447⟩,⟨Z1180,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1180,Z1180⟩,⟨Z2016,Z6852,Z2016,Z2016⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7736,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z651,Z4616,Z651,Z651⟩,⟨Z1384,(R Z6044 u80 80),Z1384,Z1384⟩,⟨Z2268,(R Z7050 u111 111),Z2268,Z2268⟩,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3458,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u90 Z901 90),Z4925,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6498,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u64 Z2464 64),(R Z7298 u80 80),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z302,Z3710,Z302,Z302⟩,⟨Z1082,(R (R Z5312 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u68 Z1859 68),Z6756,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2707,(R (R Z7462 u80 80) u104 104),Z2707,Z2707⟩⟩,⟨⟨Z535,Z3881,Z535,Z535⟩,⟨(R u57 Z1251 57),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2083,(R Z6898 u111 111),Z2083,Z2083⟩,⟨(R u57 Z2920 57),(R Z7788 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z668,(R (R Z4705 u63 63) u127 127),Z668,Z668⟩,⟨Z1429,Z6134,Z1429,Z1429⟩,⟨Z2318,(R Z7077 u80 80),Z2318,Z2318⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3505,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z952,(R Z5014 u106 106),Z952,Z952⟩,⟨(R u65 Z1692 65),Z6544,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7358,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z333,Z3739,Z333,Z333⟩,⟨Z1114,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1114,Z1114⟩,⟨(R u117 Z1917 117),(R Z6784 u80 80),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2740 117),Z7527,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4142,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u90 Z1325 90),(R (R Z5827 u63 63) u127 127),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2158,(R Z6936 u80 80),Z2158,Z2158⟩,(R u121 Z2939 121)⟩,⟨⟨Z712,(R Z4756 u78 78),Z712,Z712⟩,⟨Z1487,(R Z6236 u80 80),Z1487,Z1487⟩,⟨Z2351,(R Z7134 u111 111),Z2351,Z2351⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3585,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z984 4),(R (R Z5072 u63 63) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1761,Z6604,Z1761,Z1761⟩,⟨Z2607,(R Z7411 u80 80),Z2607,Z2607⟩⟩,⟨⟨Z387,Z3791,Z387,Z387⟩,⟨Z1153,(R Z5670 u106 106),Z1153,Z1153⟩,⟨Z1970,Z6831,Z1970,Z1970⟩,⟨(R u53 Z2763 53),Z7648,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z613,(R (R Z4420 u63 63) u127 127),Z613,Z613⟩,⟨Z1346,Z5962,Z1346,Z1346⟩,⟨Z2225,Z7005,Z2225,Z2225⟩,(R u121 (R u90 Z2976 90) 121)⟩,⟨⟨Z742,(R Z4842 u78 78),Z742,Z742⟩,⟨Z1520,(R Z6314 u80 80),Z1520,Z1520⟩,⟨Z2367,(R Z7185 u111 111),Z2367,Z2367⟩,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3351,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z754 u80 80) u111 111),(R (R Z4849 u78 78) u106 106),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z6328 u80 80) u104 104),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2388,(R Z7194 u80 80),Z2388,Z2388⟩⟩,⟨⟨(R u65 Z207 65),Z3595,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1002 68),(R (R Z5114 u63 63) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1782,Z6636,Z1782,Z1782⟩,⟨Z2634,(R (R Z7420 u80 80) u111 111),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z415 65),Z3803,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1161,Z5685,Z1161,Z1161⟩,⟨Z1975,Z6837,Z1975,Z1975⟩,⟨(R u117 Z2784 117),(R Z7679 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z638,(R (R Z4510 u63 63) u127 127),Z638,Z638⟩,⟨Z1358,Z5990,Z1358,Z1358⟩,⟨(R Z2240 u111 111),Z7018,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z4883 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6424,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2424 u63 63),(R Z7254 u111 111),(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨Z257,Z3679,Z257,Z257⟩,⟨(R u117 Z1053 117),(R (R Z5234 u63 63) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1825 4),Z6736,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2694,(R (R Z7447 u80 80) u104 104),Z2694,Z2694⟩⟩,⟨⟨Z493,Z3861,Z493,Z493⟩,⟨(R u32 Z1196 32),(R (R Z5737 u63 63) u127 127),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6860 u111 111),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u120 Z2892 120),(R Z7751 u111 111),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z657,(R (R Z4646 u63 63) u127 127),Z657,Z657⟩,⟨Z1390,Z6068,Z1390,Z1390⟩,⟨Z2278,Z7058,Z2278,Z2278⟩,(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3471,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z917,Z4964,Z917,Z917⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z6510 u104 104),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u64 Z2471 64),(R Z7303 u80 80),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z315,Z3719,Z315,Z315⟩,⟨Z1098,Z5474,Z1098,Z1098⟩,⟨(R u53 Z1877 53),(R Z6764 u80 80),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2722 53),(R (R Z7474 u80 80) u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z544,(R Z4017 u78 78),Z544,Z544⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2102 57),Z6908,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),(R (R Z7805 u104 104) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z675,(R (R Z4727 u63 63) u127 127),Z675,Z675⟩,⟨Z1447,(R Z6174 u80 80),Z1447,Z1447⟩,⟨Z2328,Z7095,Z2328,Z2328⟩,Z3105⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3533,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z964,Z5027,Z964,Z964⟩,⟨Z1706,Z6553,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7367 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z3757,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1120,Z5566,Z1120,Z1120⟩,⟨Z1939,(R (R Z6790 u80 80) u111 111),Z1939,Z1939⟩,⟨(R u117 Z2745 117),Z7593,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4187 u63 63) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u90 Z1330 90),(R (R Z5842 u63 63) u127 127),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2196,(R Z6942 u80 80),Z2196,Z2196⟩,(R u121 Z2944 121)⟩,⟨⟨Z717,(R Z4766 u78 78),Z717,Z717⟩,⟨Z1499,Z6276,Z1499,Z1499⟩,⟨Z2356,Z7143,Z2356,Z2356⟩,(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 Z761 32),(R (R (R Z4858 u63 63) u78 78) u127 127),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u32 Z1556 32),(R (R Z6338 u80 80) u111 111),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z7199 u80 80) u111 111),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩⟩,⟨⟨(R u65 Z214 65),Z3615,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1010 68),Z5158,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1797,(R (R Z6664 u104 104) u111 111),Z1797,Z1797⟩,⟨Z2647,(R Z7425 u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z424 65),Z3809,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1169,(R (R Z5692 u63 63) u127 127),Z1169,Z1169⟩,⟨Z1984,(R Z6842 u104 104),Z1984,Z1984⟩,⟨(R u117 Z2788 117),Z7698,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z644,(R (R Z4550 u63 63) u127 127),Z644,Z644⟩,⟨Z1369,Z6004,Z1369,Z1369⟩,⟨Z2245,(R Z7031 u111 111),Z2245,Z2245⟩,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3428,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z877,(R Z4889 u78 78),Z877,Z877⟩,⟨(R Z1605 u127 127),Z6442,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2455,(R Z7284 u111 111),Z2455,Z2455⟩⟩,⟨⟨(R Z275 u78 78),Z3689,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u117 Z1062 117),Z5278,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1833 4),Z6740,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2699 120),(R Z7453 u80 80),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z517,Z3873,Z517,Z517⟩,⟨(R u120 Z1218 120),(R (R Z5752 u63 63) u127 127),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2034,Z6876,Z2034,Z2034⟩,⟨(R u120 (R Z2908 u104 104) 120),Z7759,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z661,(R (R Z4670 u63 63) u127 127),Z661,Z661⟩,⟨Z1394,Z6082,Z1394,Z1394⟩,⟨(R Z2290 u106 106),Z7064,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3087⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3489,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z940,(R (R Z4978 u63 63) u127 127),Z940,Z940⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z6522 u111 111),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2476,Z7333,Z2476,Z2476⟩⟩,⟨⟨Z322,Z3727,Z322,Z322⟩,⟨Z1103,(R (R Z5498 u63 63) u127 127),Z1103,Z1103⟩,⟨(R u117 Z1903 117),Z6770,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2731 53),(R (R Z7480 u80 80) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4046 u63 63) u78 78) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1277 121),(R (R Z5806 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z6917 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2932 121),(R Z7833 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z705,(R (R Z4731 u63 63) u127 127),Z705,Z705⟩,⟨Z1472,Z6198,Z1472,Z1472⟩,⟨(R Z2344 u111 111),Z7119,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3540,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z969,Z5040,Z969,Z969⟩,⟨Z1720,Z6570,Z1720,Z1720⟩,⟨Z2581,(R (R Z7385 u104 104) u111 111),Z2581,Z2581⟩⟩,⟨⟨(R u4 Z351 4),Z3775,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1125,(R (R Z5580 u63 63) u127 127),Z1125,Z1125⟩,⟨Z1949,Z6818,Z1949,Z1949⟩,⟨(R u117 Z2751 117),(R Z7619 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z599,(R (R Z4250 u63 63) u127 127),Z599,Z599⟩,⟨(R u90 Z1336 90),(R (R Z5856 u63 63) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2212,Z6983,Z2212,Z2212⟩,(R u57 Z2948 57)⟩,⟨⟨Z721,(R (R (R Z4812 u63 63) u78 78) u127 127),Z721,Z721⟩,⟨(R u32 Z1504 32),(R Z6294 u80 80),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2360,(R Z7173 u80 80),Z2360,Z2360⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z774 32),(R (R Z4865 u78 78) u106 106),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1564,Z6368,Z1564,Z1564⟩,⟨Z2405,(R Z7224 u111 111),Z2405,Z2405⟩⟩,⟨⟨Z228,Z3629,Z228,Z228⟩,⟨(R u68 Z1016 68),Z5176,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1808,Z6713,Z1808,Z1808⟩,⟨Z2662,(R (R Z7431 u80 80) u111 111),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z431 65),Z3835,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1177,(R (R Z5707 u63 63) u127 127),Z1177,Z1177⟩,⟨Z1995,Z6849,Z1995,Z1995⟩,⟨(R u53 Z2819 53),(R Z7724 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z648 u78 78),(R (R (R Z4585 u63 63) u106 106) u127 127),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1374,Z6036,Z1374,Z1374⟩,⟨Z2256,Z7044,Z2256,Z2256⟩,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3454,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u90 Z895 90),(R (R (R Z4903 u63 63) u78 78) u127 127),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6480,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2461,(R Z7295 u80 80),Z2461,Z2461⟩⟩,⟨⟨Z281,Z3694,Z281,Z281⟩,⟨(R u117 Z1069 117),(R (R Z5302 u63 63) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1848 68),Z6748,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2704 120),(R Z7457 u80 80),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z526,Z3877,Z526,Z526⟩,⟨Z1235,(R Z5766 u106 106),Z1235,Z1235⟩,⟨(R Z2054 u56 56),Z6892,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2916 57),(R Z7779 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z665,(R (R Z4690 u63 63) u127 127),Z665,Z665⟩,⟨(R u90 Z1422 90),(R Z6110 u80 80),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2294 u106 106),(R Z7072 u80 80),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3094⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3500,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z947,(R (R Z5001 u63 63) u127 127),Z947,Z947⟩,⟨(R u1 Z1663 1),Z6536,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),Z7349,(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z329,Z3735,Z329,Z329⟩,⟨Z1108,Z5525,Z1108,Z1108⟩,⟨(R u117 Z1911 117),(R Z6781 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2737 117),Z7497,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4118 u63 63) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u90 Z1316 90),(R (R Z5816 u63 63) u127 127),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2151,(R Z6929 u111 111),Z2151,Z2151⟩,(R u121 Z2936 121)⟩,⟨⟨Z709,(R (R (R Z4750 u63 63) u78 78) u127 127),Z709,Z709⟩,⟨Z1479,(R Z6210 u104 104),Z1479,Z1479⟩,⟨Z2348,Z7128,Z2348,Z2348⟩,Z3183⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3575,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z978 4),(R (R Z5050 u63 63) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1744,(R Z6590 u111 111),Z1744,Z1744⟩,⟨Z2599,(R Z7407 u80 80),Z2599,Z2599⟩⟩,⟨⟨(R u68 Z366 68),Z3784,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1135,(R Z5664 u106 106),Z1135,Z1135⟩,⟨Z1967,Z6825,Z1967,Z1967⟩,⟨(R u53 Z2760 53),Z7634,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z607,(R (R Z4368 u63 63) u127 127),Z607,Z607⟩,⟨(R u90 Z1340 90),(R (R Z5868 u63 63) u127 127),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2219,(R Z6998 u111 111),Z2219,Z2219⟩,(R u57 Z2954 57)⟩,⟨⟨Z725,(R Z4838 u78 78),Z725,Z725⟩,⟨(R u32 Z1514 32),(R Z6308 u80 80),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2364,Z7179,Z2364,Z2364⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3412,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4875 u63 63) u78 78) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1590,Z6412,Z1590,Z1590⟩,⟨Z2412,Z7244,Z2412,Z2412⟩⟩,⟨⟨Z248,Z3671,Z248,Z248⟩,⟨(R u53 Z1032 53),(R (R Z5191 u63 63) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1816,Z6727,Z1816,Z1816⟩,⟨Z2668,(R Z7439 u80 80),Z2668,Z2668⟩⟩,⟨⟨(R Z461 u26 26),Z3854,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1181,Z5723,Z1181,Z1181⟩,⟨Z2022,(R Z6853 u111 111),Z2022,Z2022⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7737,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z653,(R (R Z4618 u63 63) u127 127),Z653,Z653⟩,⟨Z1385,Z6052,Z1385,Z1385⟩,⟨Z2273,Z7051,Z2273,Z2273⟩,Z3052⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3462,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z903,Z4926,Z903,Z903⟩,⟨(R u32 Z1617 32),Z6500,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u64 Z2466 64),(R Z7299 u80 80),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z303,Z3712,Z303,Z303⟩,⟨Z1088,(R (R Z5430 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u68 Z1860 68),Z6759,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2709 120),(R Z7464 u80 80),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z538,(R Z3976 u78 78),Z538,Z538⟩,⟨(R u57 Z1253 57),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2086 57),Z6901,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),(R Z7791 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z669,(R (R Z4706 u63 63) u127 127),Z669,Z669⟩,⟨Z1430,Z6136,Z1430,Z1430⟩,⟨Z2319,(R Z7078 u80 80),Z2319,Z2319⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3527,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z954,(R Z5018 u106 106),Z954,Z954⟩,⟨(R u65 Z1694 65),(R Z6546 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7359 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z334,Z3741,Z334,Z334⟩,⟨Z1116,Z5552,Z1116,Z1116⟩,⟨Z1919,(R Z6785 u80 80),Z1919,Z1919⟩,⟨(R u117 Z2741 117),(R Z7536 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4149 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u90 Z1326 90),(R (R Z5831 u63 63) u127 127),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2159,(R Z6937 u80 80),Z2159,Z2159⟩,(R u121 Z2940 121)⟩,⟨⟨Z713,(R Z4757 u78 78),Z713,Z713⟩,⟨Z1495,Z6254,Z1495,Z1495⟩,⟨Z2352,Z7138,Z2352,Z2352⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3589,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z986 4),Z5095,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1762 u106 106),(R Z6606 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2608,(R Z7414 u80 80),Z2608,Z2608⟩⟩,⟨⟨(R u1 Z389 1),Z3792,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1155,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1155,Z1155⟩,⟨(R Z1971 u104 104),Z6832,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7656,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z615,(R Z4473 u106 106),Z615,Z615⟩,⟨Z1347,(R Z5970 u80 80),Z1347,Z1347⟩,⟨(R Z2236 u111 111),(R Z7006 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 Z2977 121)⟩,⟨⟨Z743,(R Z4844 u78 78),Z743,Z743⟩,⟨(R u90 Z1531 90),(R Z6316 u80 80),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2368,(R Z7190 u80 80),Z2368,Z2368⟩,Z3335⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33247 ok33247)
