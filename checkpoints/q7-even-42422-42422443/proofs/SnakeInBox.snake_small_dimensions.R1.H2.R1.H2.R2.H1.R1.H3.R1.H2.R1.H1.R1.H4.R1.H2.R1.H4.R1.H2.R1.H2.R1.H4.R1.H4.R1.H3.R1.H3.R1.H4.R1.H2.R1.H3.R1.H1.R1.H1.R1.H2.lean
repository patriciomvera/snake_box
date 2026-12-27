import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s17594 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 981880382318706734) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 8191291205416773091360) (lf 1368103) (lf 1368103)) (lf 5973286983) (lf 7584161873)) (node (node (lf 13624369291) (lf 981901274516242516) (lf 13624369291) (lf 13624369291)) (lf 6936768500368374268044) (lf 1728595) (lf 3514795)) (node (node (lf 12147925139) (lf 6493929531958414721038) (lf 12147925139) (lf 12147925139)) (lf 846777897163571348) (lf 104576584825607806998102042) (lf 3244349)) (node (node (lf 103364428988556) (lf 7674539171474529533974) (lf 103364428988556) (lf 103364428988556)) (lf 1564735) (lf 843875) (lf 117656804573248))) (node (node (node (lf 1335443) (lf 98963563216948) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 7674674288259443916838) (lf 3288670245) (lf 3288670245)) (lf 14698537163) (lf 8389566517)) (node (node (lf 113811198697611) (lf 846759199962005526) (lf 113811198697611) (lf 113811198697611)) (lf 131403519221927) (lf 51133264076869) (lf 3293455)) (node (node (lf 14429708439) (lf 6493992582353198022670) (lf 14429708439) (lf 14429708439)) (lf 104465954029718) (lf 8389369933) (lf 3457359)) (node (node (lf 52228882915343) (lf 7674674279463350894614) (lf 52228882915343) (lf 52228882915343)) (lf 17114325151) (lf 130857454854342) (lf 6862999530218191224862))) (node (node (node (lf 1171591) (lf 927843785336537146) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 1044931877553274928) (lf 3959791659) (lf 3959791659)) (lf 1062963875027697804) (lf 2072827)) (node (node (lf 5436088337) (lf 1044938474623098940) (lf 5436088337) (lf 5436088337)) (lf 62125695672337) (lf 52232775720983) (lf 3473695)) (node (node (lf 14563877015) (lf 8560226076996030562318) (lf 14563877015) (lf 14563877015)) (lf 94905178115550791936065562) (lf 69825364451359) (lf 3408231)) (node (node (lf 105014032031895) (lf 7674638252865355120666) (lf 105014032031895) (lf 105014032031895)) (lf 13356277955) (lf 1958125) (lf 9298113863140357341214))) (node (node (node (lf 1253521) (lf 119854284357696) (lf 1253521) (lf 1253521)) (node (lf 33538124849165) (lf 999913472794525776) (lf 33538124849165) (lf 33538124849165)) (lf 122609439694991) (lf 1040509)) (node (node (lf 1812127763) (lf 7674638245168773726220) (lf 1812127763) (lf 1812127763)) (lf 1466531) (lf 1777753) (lf 3375405)) (node (node (lf 120409073901723) (lf 7674638249566820237332) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311931) (lf 6376104017) (lf 3252619)) (node (node (lf 1335331) (lf 7674638256163890004000) (lf 1335331) (lf 1335331)) (lf 954875284410613892) (lf 1941677) (lf 927836086473326636)))) (node (node (node (node (lf 286731) (lf 7600977388355065577518) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 999887084515459104) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7047028805) (lf 958563)) (node (node (lf 81000834017446539126980612) (lf 1135026961187209306) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 8707709974640019669132) (lf 6107586579) (lf 3211529)) (node (node (lf 14295670933) (lf 675618015605342222) (lf 14295670933) (lf 14295670933)) (lf 12819308723) (lf 1126021967331868826) (lf 3547567)) (node (node (lf 18144022454287) (lf 7231844335302459260950) (lf 18144022454287) (lf 18144022454287)) (lf 35738356146207) (lf 15906709669) (lf 9060614208))) (node (node (node (lf 106501) (lf 9298077846437966217268) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 6936804530807277813808) (lf 7046897705) (lf 7046897705)) (lf 1679437) (lf 2039929)) (node (node (lf 7600842263877932630150) (lf 846767996055027750) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 105015105872015) (lf 102762974726246480931749908) (lf 3277077)) (node (node (lf 2214797335) (lf 7674638246268285353998) (lf 2214797335) (lf 2214797335)) (lf 11511308769138242289688) (lf 6376087631) (lf 3408215)) (node (node (lf 86441664369572614550798350) (lf 855766398747000854) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738356162593) (lf 13282160193960348811304) (lf 837756396404949022))) (node (node (node (lf 204807) (lf 954875276826345536) (lf 204807) (lf 204807)) (node (lf 12550774955) (lf 8560226100085774745656) (lf 12550774955) (lf 12550774955)) (lf 52232238784583) (lf 2072701)) (node (node (lf 11879456911) (lf 6789041407241773760524) (lf 11879456911) (lf 11879456911)) (lf 797232803100295312) (lf 103367511432038389123694614) (lf 3244321)) (node (node (lf 14563942553) (lf 7674521155976508391444) (lf 14563942553) (lf 14563942553)) (lf 105016045559963) (lf 140202699612375) (lf 3178857)) (node (node (lf 122608365592731) (lf 8560117997202043240474) (lf 122608365592731) (lf 122608365592731)) (lf 14161600707) (lf 1958091) (lf 783720897457799212))) (node (node (node (lf 1138699) (lf 1135033558256894016) (lf 1138699) (lf 1138699)) (lf 103915460059301) (lf 8781650092566125297806) (lf 1024121)) (node (node (lf 14161191059) (lf 7674674273965792755724) (lf 14161191059) (lf 14161191059)) (lf 33538930286629) (lf 119311441764505) (lf 3178809)) (node (node (lf 12684894363) (lf 7674674278363839266836) (lf 12684894363) (lf 12684894363)) (lf 35738221977645) (lf 6376005665) (lf 3375485)) (node (node (lf 11476983971) (lf 6936804522011184791584) (lf 11476983971) (lf 11476983971)) (lf 98531217785703672605851654) (lf 1957999) (lf 1144008871808335916)))) (node (node (node (node (lf 1138821) (lf 1144009971320356910) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 6936804524210208047140) (lf 15503515811) (lf 15503515811)) (lf 5302231115) (lf 811091)) (node (node (lf 13758472331) (lf 1144052852273938544) (lf 13758472331) (lf 13758472331)) (lf 26941189316623) (lf 14295916691) (lf 3326217)) (node (node (lf 84023517438318590189256710) (lf 7674539167076483022862) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12416508055) (lf 6241869909) (lf 3293509)) (node (node (lf 34636831121431) (lf 8191075027137100775446) (lf 34636831121431) (lf 34636831121431)) (lf 12819325103) (lf 15570862244) (lf 138547525812336))) (node (node (node (lf 1155205) (lf 9298194940028278063156) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 7674692308155511570480) (lf 15637749927) (lf 15637749927)) (lf 51132458639373) (lf 16712007896)) (node (node (lf 1140973581) (lf 1130531062167699512) (lf 1140973581) (lf 1140973581)) (lf 8781442908838841073806) (lf 119311307415701) (lf 3211543)) (node (node (lf 3825410069) (lf 7674674275065304383502) (lf 3825410069) (lf 3825410069)) (lf 16711622825) (lf 6376054815) (lf 3359067)) (node (node (lf 105014166282395) (lf 8560226081394077073430) (lf 105014166282395) (lf 105014166282395)) (lf 35738221944865) (lf 136355080093864) (lf 86868935311390))) (node (node (node (lf 598033) (lf 1135020364117164096) (lf 598033) (lf 598033)) (node (lf 11745452171) (lf 936852082760745020) (lf 11745452171) (lf 11745452171)) (lf 100949364644900102929465358) (lf 139105000063164)) (node (node (lf 14026940557) (lf 8559955859918876213260) (lf 14026940557) (lf 14026940557)) (lf 97318323159184) (lf 122610110881943) (lf 3309861)) (node (node (lf 10404368998033136959498) (lf 7674566191972782178324) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 9224227824150620029098) (lf 140202699612319) (lf 3391851)) (node (node (lf 7010483411371519295630) (lf 8191291202118238208026) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 97926090784102505085681668) (lf 1126030764565676202) (lf 9371729710346070769708))) (node (node (node (lf 9597722763) (lf 1135043453861691456) (lf 9597722763) (lf 9597722763)) (lf 97318390243469) (lf 7583965263) (lf 991345)) (node (node (lf 12013756563) (lf 8560226075896518934540) (lf 12013756563) (lf 12013756563)) (lf 101716973740197) (lf 1117012018962530456) (lf 3309881)) (node (node (lf 10805747853) (lf 936830092528189460) (lf 10805747853) (lf 10805747853)) (lf 11658900736126696718380) (lf 6241853473) (lf 3408255)) (node (node (lf 10773096719422698307588) (lf 846764697050382368) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 127008023044291) (lf 8523735119) (lf 9298113870836938735660)))) (node (node (node (node (lf 1204359) (lf 918833285130879028) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 8560226089090658467876) (lf 2751782949) (lf 2751782949)) (lf 13758980291) (lf 2056403)) (node (node (lf 7527046280383705464964) (lf 846754801915494414) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 91277957943850287122169870) (lf 14698569923) (lf 3260685)) (node (node (lf 10671562903) (lf 7674566188674247294990) (lf 10671562903) (lf 10671562903)) (lf 12819161239) (lf 68725718605909) (lf 3293511)) (node (node (lf 17044242358287) (lf 7674638250666331865110) (lf 17044242358287) (lf 17044242358287)) (lf 140200551866543) (lf 108203214782563297027211302) (lf 783713200876404766))) (node (node (node (lf 122887) (lf 1135009369000771642) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 7674737344151785357360) (lf 12416589993) (lf 12416589993)) (lf 130306155323533) (lf 1024123)) (node (node (lf 2214731789) (lf 936852083230507068) (lf 2214731789) (lf 2214731789)) (lf 35737416622125) (lf 117112082825364) (lf 3326231)) (node (node (lf 5973155865) (lf 7305766415188206534670) (lf 5973155865) (lf 5973155865)) (lf 1531963) (lf 69825364451415) (lf 3490139)) (node (node (lf 122606352326807) (lf 7231844337501482516506) (lf 122606352326807) (lf 122606352326807)) (lf 4362543153) (lf 892971) (lf 8043699237328807100446))) (node (node (node (lf 79791760605869320014184452) (lf 1135023662652096576) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 8560226103384309628990) (lf 1417261) (lf 1417261)) (lf 122609573945543) (lf 140204511707358)) (node (node (lf 7674638256168252850316) (lf 6493947545257412608012) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 999917878962176198) (lf 3227943)) (node (node (lf 14698143899) (lf 8560036929110215540756) (lf 14698143899) (lf 14698143899)) (lf 9224227823600260169882) (lf 140202699514015) (lf 3482023)) (node (node (lf 10625612834976808763408) (lf 6789194540624220913696) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 117111747289283) (lf 7584194605) (lf 9297969755648862617644))) (node (node (node (lf 10403045515) (lf 9298140910026889052236) (lf 10403045515) (lf 10403045515)) (lf 103915460010125) (lf 114912791199888) (lf 3195139)) (node (node (lf 10182981044251920580612) (lf 6493920524759159963662) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 103916265447589) (lf 52233044189211) (lf 3440955)) (node (node (lf 846764701211852940) (lf 8560289130689348747284) (lf 846764701211852940) (lf 846764701211852940)) (lf 12685058221) (lf 729169) (lf 94567060209708)) (node (node (lf 11611218085) (lf 7674728328156437577760) (lf 11611218085) (lf 11611218085)) (lf 1035945575395639430) (lf 16040911023) (lf 1144008871808729132))))) (node (node (node (node (node (lf 155655) (lf 95665028333614) (lf 155655) (lf 155655)) (node (lf 10846892702916925472774) (lf 8560226086891635212320) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 7047028807) (lf 7584161841)) (node (node (lf 7453250302387237781643) (lf 9298140914424935563348) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8707709976289488486564) (lf 5839167571) (lf 3547567)) (node (node (lf 14295408787) (lf 7231799294908138962958) (lf 14295408787) (lf 14295408787)) (lf 828761849185206420) (lf 122610245066907) (lf 3277117)) (node (node (lf 103364831641740) (lf 693636812161368086) (lf 103364831641740) (lf 103364831641740)) (lf 35738356244527) (lf 811075) (lf 126452897726528))) (node (node (node (lf 1597587) (lf 1135006070465888308) (lf 1597587) (lf 1597587)) (node (lf 3825541157) (lf 8560118003799113007142) (lf 3825541157) (lf 3825541157)) (lf 13893197963) (lf 7852433461)) (node (node (lf 113811198828687) (lf 846761398985261082) (lf 113811198828687) (lf 113811198828687)) (lf 105015240155279) (lf 51133264076821) (lf 3178773)) (node (node (lf 7895918115861830975622) (lf 747675609643401230) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465551376534) (lf 68725718556749) (lf 3490127)) (node (node (lf 34636696838159) (lf 8560117995003019984918) (lf 34636696838159) (lf 34636696838159)) (lf 140200551768223) (lf 130857454854310) (lf 810734798640676894))) (node (node (node (lf 1237127) (lf 9298086856935755857978) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 7674692312553558081592) (lf 3959808043) (lf 3959808043)) (lf 1062962225558880396) (lf 2089211)) (node (node (lf 5436219409) (lf 972891875365814352) (lf 5436219409) (lf 5436219409)) (lf 62126769446929) (lf 48934106488855) (lf 3490079)) (node (node (lf 12416393365) (lf 8191327224318187470862) (lf 12416393365) (lf 12416393365)) (lf 94905178124557991190806554) (lf 69825364418639) (lf 3424615)) (node (node (lf 122606218076311) (lf 792718202986954778) (lf 122606218076311) (lf 122606218076311)) (lf 13624713411) (lf 2056429) (lf 9298140884738121613342))) (node (node (node (lf 1384593) (lf 1135026961187029056) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 1044949469739319376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 122609439662223) (lf 1040497)) (node (node (lf 10134659219) (lf 792710506405560332) (lf 10134659219) (lf 10134659219)) (lf 1466515) (lf 5973401685) (lf 3457327)) (node (node (lf 8043618172539877081226) (lf 792714904452071444) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 33539064504365) (lf 6376103969) (lf 3449251)) (node (node (lf 2617548835) (lf 792721501521838112) (lf 2617548835) (lf 2617548835)) (lf 1630279) (lf 16980484301) (lf 981879282807078956)))) (node (node (node (node (lf 548875) (lf 918829989012013102) (lf 548875) (lf 548875)) (node (lf 11745435815) (lf 6789194542823244169252) (lf 11745435815) (lf 11745435815)) (lf 5973352521) (lf 958547)) (node (node (lf 9887797121270329483268) (lf 1135033558256975974) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709976289488437388) (lf 14430150867) (lf 3227913)) (node (node (lf 7822230218758660702340) (lf 5903651735997144842254) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12416606359) (lf 1126021967331803290) (lf 3178821)) (node (node (lf 34636831121435) (lf 7674566193072293806102) (lf 34636831121435) (lf 34636831121435)) (lf 69823350956079) (lf 15637979301) (lf 138547391594560))) (node (node (node (lf 172037) (lf 9298086853637220974644) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 7674674293757002055728) (lf 11342766245) (lf 11342766245)) (lf 51132727140421) (lf 8121032793)) (node (node (lf 7600842271574581174406) (lf 846773493613166640) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 131403384938639) (lf 119311307530437) (lf 3293461)) (node (node (lf 3825410071) (lf 792711605917188110) (lf 3825410071) (lf 3825410071)) (lf 94300641436780481642561560) (lf 8523604059) (lf 3424599)) (node (node (lf 86441664369572064459407374) (lf 7674737329858134196246) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 35738222010417) (lf 13282196222757367775272) (lf 7600896314765679738910))) (node (node (node (lf 204805) (lf 112157702848576) (lf 204805) (lf 204805)) (node (lf 11611234443) (lf 8560262128882793775160) (lf 11611234443) (lf 11611234443)) (lf 44535523106831) (lf 8389369917)) (node (node (lf 14026940559) (lf 7674485122781442850828) (lf 14026940559) (lf 14026940559)) (lf 97318457409704) (lf 122610110882003) (lf 3178789)) (node (node (lf 14564139161) (lf 8559964871516177481748) (lf 14564139161) (lf 14564139161)) (lf 105015911276715) (lf 122610245099679) (lf 3211625)) (node (node (lf 105014031999119) (lf 7674692296060883664922) (lf 105014031999119) (lf 105014031999119)) (lf 14161633475) (lf 1958059) (lf 7527055302971760164908))) (node (node (node (lf 1006739467) (lf 136347495825472) (lf 1006739467) (lf 1006739467)) (lf 95119232770189) (lf 1712209) (lf 1024113)) (node (node (lf 10403111059) (lf 8560117989505461846028) (lf 10403111059) (lf 10403111059)) (lf 33538930286613) (lf 136903762026649) (lf 3211577)) (node (node (lf 10403094669) (lf 8560117993903508357140) (lf 10403094669) (lf 10403094669)) (lf 68723839311925) (lf 778273) (lf 3416479)) (node (node (lf 12013887651) (lf 7674674284960909033504) (lf 12013887651) (lf 12013887651)) (lf 98531217821732469624815622) (lf 7584211023) (lf 8043699245025388494892)))) (node (node (node (node (lf 1204357) (lf 837768491032854580) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 7674674287159932289060) (lf 15503581351) (lf 15503581351)) (lf 6107537483) (lf 811059)) (node (node (lf 11611021453) (lf 9372081032898448162936) (lf 11611021453) (lf 11611021453)) (lf 34637904994319) (lf 14698602707) (lf 3178765)) (node (node (lf 10256777027746147745798) (lf 693632414114856974) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12819259559) (lf 6241869901) (lf 3342661)) (node (node (lf 52229017165847) (lf 6789194535126662774806) (lf 52229017165847) (lf 52229017165847)) (lf 12819325087) (lf 15839297700) (lf 774706001621647390))) (node (node (node (lf 1220741) (lf 1135006070466281524) (lf 1220741) (lf 1220741)) (node (lf 11879653541) (lf 855780692398161968) (lf 11879653541) (lf 11879653541)) (lf 114912724082829) (lf 16712007864)) (node (node (lf 2214731791) (lf 855787289937690684) (lf 2214731791) (lf 2214731791)) (lf 8781505959783715651726) (lf 118761551708356) (lf 3227927)) (node (node (lf 5972893717) (lf 8560117990604973473806) (lf 5972893717) (lf 5972893717)) (lf 16711622809) (lf 6375989279) (lf 3391835)) (node (node (lf 122606352326811) (lf 8191327228716233981974) (lf 122606352326811) (lf 122606352326811)) (lf 4362575921) (lf 893027) (lf 1134993975837982750))) (node (node (node (lf 335897) (lf 1144027563506122816) (lf 335897) (lf 335897)) (node (lf 12550758563) (lf 8560226102284798001212) (lf 12550758563) (lf 12550758563)) (lf 100949364644900102929432590) (lf 139105000063164)) (node (node (lf 11879587985) (lf 6493929530858903093260) (lf 11879587985) (lf 11879587985)) (lf 1466419) (lf 119311441649815) (lf 3326245)) (node (node (lf 10671579283) (lf 8560009907512451268628) (lf 10671579283) (lf 10671579283)) (lf 9224227824150620029082) (lf 140202699579599) (lf 3457387)) (node (node (lf 8191210140627843072142) (lf 8560226083593100328986) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 11953832472922519257092) (lf 1941613) (lf 6862999537914772619308))) (node (node (node (lf 10403029131) (lf 1144052852273938496) (lf 10403029131) (lf 10403029131)) (lf 130304007577765) (lf 7583965261) (lf 991297)) (node (node (lf 14161240211) (lf 5534689832924518449166) (lf 14161240211) (lf 14161240211)) (lf 101716973740181) (lf 136354006220952) (lf 3326265)) (node (node (lf 12684894357) (lf 8560226080294565445652) (lf 12684894357) (lf 12684894357)) (lf 12685107381) (lf 761937) (lf 3473791)) (node (node (lf 10773132748219717271556) (lf 7305766425083811184672) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 127008023109831) (lf 7449731119) (lf 981879284283686956)))) (node (node (node (node (lf 1204363) (lf 927840484519837748) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 6789194543922755797030) (lf 3288670247) (lf 3288670247)) (lf 14698520779) (lf 2056371)) (node (node (lf 43433863667727) (lf 936826794463068174) (lf 43433863667727) (lf 43433863667727)) (lf 91277957943849737030778894) (lf 14698569875) (lf 3162383)) (node (node (lf 14429659287) (lf 7969714093854136991758) (lf 14429659287) (lf 14429659287)) (lf 104465954128038) (lf 68725718605901) (lf 3342663)) (node (node (lf 34636696870935) (lf 792716003963699222) (lf 34636696870935) (lf 34636696870935)) (lf 140200551866527) (lf 131407277777095) (lf 7600842271570151194654))) (node (node (node (lf 188423) (lf 7600977394952135344186) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 936845485690978352) (lf 15637815465) (lf 15637815465)) (lf 130305886822541) (lf 1040507)) (node (node (lf 3288473613) (lf 972880880249536572) (lf 3288473613) (lf 3288473613)) (lf 62125695688749) (lf 118761551593620) (lf 3162395)) (node (node (lf 10268893333) (lf 855762000700489742) (lf 10268893333) (lf 10268893333)) (lf 94905178124558541550665770) (lf 52232909938719) (lf 3539291)) (node (node (lf 122606352326799) (lf 7674566195271317061658) (lf 122606352326799) (lf 122606352326799)) (lf 4362543137) (lf 811051) (lf 9298077834343338311710))) (node (node (node (lf 1187975) (lf 1144030862041055296) (lf 1187975) (lf 1187975)) (node (lf 33538393350181) (lf 936857580318883910) (lf 33538393350181) (lf 33538393350181)) (lf 114912858267791) (lf 140204511707326)) (node (node (lf 1204243) (lf 6493974566855176880140) (lf 1204243) (lf 1204243)) (lf 12148170915) (lf 999917878962176150) (lf 3260711)) (node (node (lf 14698111123) (lf 6789194534027151147028) (lf 14698111123) (lf 14698111123)) (lf 1548349) (lf 1004422578034032798) (lf 3391859)) (node (node (lf 10805829785) (lf 6936768493214165762080) (lf 10805829785) (lf 10805829785)) (lf 13758931139) (lf 8389500973) (lf 837764092986343468))) (node (node (node (lf 11476787339) (lf 1135019264605814860) (lf 11476787339) (lf 11476787339)) (lf 130304812884133) (lf 114912791199888) (lf 3227907)) (node (node (lf 83418980840614172431630340) (lf 7674512145478718750734) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 101716973625493) (lf 104576584825608357357961290) (lf 3473723)) (node (node (lf 87971266199692) (lf 5903651740395191353366) (lf 87971266199692) (lf 87971266199692)) (lf 16980091061) (lf 5973352481) (lf 95666571837486)) (node (node (lf 12148088997) (lf 7674737335355692335136) (lf 12148088997) (lf 12148088997)) (lf 1035945575865442438) (lf 17114718415) (lf 9297996778346138517550))))) (node (node (node (node (node (lf 548871) (lf 1135002771931004974) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 972865486616985632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5436416069) (lf 7583965233)) (node (node (lf 9887652990688889487364) (lf 1135023662652325972) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 8707655931444491223180) (lf 6107603027) (lf 3383707)) (node (node (lf 12147957909) (lf 7674521152677973508110) (lf 12147957909) (lf 12147957909)) (lf 846776247694688404) (lf 122610245001371) (lf 3309885)) (node (node (lf 1302559) (lf 8559982887014198624278) (lf 1302559) (lf 1302559)) (lf 35738356244511) (lf 811043) (lf 7516717061))) (node (node (node (lf 1597603) (lf 1144013269854847028) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 855775194840023078) (lf 3825606697) (lf 3825606697)) (lf 14698504387) (lf 8523800663)) (node (node (lf 6420178585566483398790) (lf 846764697520144416) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 105015105904807) (lf 48933972254741) (lf 3195157)) (node (node (lf 1253401) (lf 6936768483318561112078) (lf 1253401) (lf 1253401)) (lf 11511056563710483300376) (lf 1826911) (lf 3539279)) (node (node (lf 52228882882575) (lf 7674692293861860409366) (lf 52228882882575) (lf 52228882882575)) (lf 35738356228145) (lf 130857387475110) (lf 7600869293167915466782))) (node (node (node (lf 1368199) (lf 1135009369001164858) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 8560145035292481929272) (lf 11745468587) (lf 11745468587)) (lf 1062963875027648652) (lf 2056411)) (node (node (lf 9731956877) (lf 5903597691702104670220) (lf 9731956877) (lf 9731956877)) (lf 97318524526761) (lf 52232641372183) (lf 3178785)) (node (node (lf 14563877013) (lf 5682272796012252938260) (lf 14563877013) (lf 14563877013)) (lf 105016045559987) (lf 52232641437727) (lf 3457383)) (node (node (lf 105014032031887) (lf 8191147086930162090010) (lf 105014032031887) (lf 105014032031887)) (lf 14161584323) (lf 1941707) (lf 1134993975838375966))) (node (node (node (lf 1384601) (lf 1144034160575987776) (lf 1384601) (lf 1384601)) (node (lf 97318390292645) (lf 999917870841036888) (lf 97318390292645) (lf 97318390292645)) (lf 131406606491791) (lf 1040449)) (node (node (lf 10403094675) (lf 8191147079233580695564) (lf 10403094675) (lf 10403094675)) (lf 12550824099) (lf 66526426882133) (lf 3506479)) (node (node (lf 10805797013) (lf 8191147083631627206676) (lf 10805797013) (lf 10805797013)) (lf 68723570860085) (lf 6376071249) (lf 3187075)) (node (node (lf 11208532131) (lf 8191147090228696973344) (lf 11208532131) (lf 11208532131)) (lf 56630687948871) (lf 16980484269) (lf 94565516705836)))) (node (node (node (node (lf 286739) (lf 981880383795314734) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 6936768495413189017636) (lf 11745419427) (lf 11745419427)) (lf 7047094345) (lf 958515)) (node (node (lf 9731940491) (lf 1135043453861691504) (lf 9731940491) (lf 9731940491)) (lf 1433647) (lf 14698586323) (lf 3260681)) (node (node (lf 1237015) (lf 6493947546356924235790) (lf 1237015) (lf 1237015)) (lf 12819308711) (lf 1126020317460381850) (lf 3195205)) (node (node (lf 52229017165851) (lf 7969714098252183502870) (lf 52229017165851) (lf 52229017165851)) (lf 69823350956063) (lf 15839592644) (lf 138547525812288))) (node (node (node (lf 303109) (lf 9298122882434240004148) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 8560118009296671146032) (lf 11879653543) (lf 11879653543)) (lf 44535388872717) (lf 66527500640313)) (node (node (lf 7600842271574514024582) (lf 1130517867491098672) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 131404458745999) (lf 119311307530389) (lf 3326229)) (node (node (lf 5972893719) (lf 8191147080333092323342) (lf 5972893719) (lf 5972893719)) (lf 12416622745) (lf 6376087583) (lf 3473751)) (node (node (lf 88521357615255) (lf 936831192039817238) (lf 88521357615255) (lf 88521357615255)) (lf 35738222010401) (lf 16712016103) (lf 9297996769550045495326))) (node (node (node (lf 204817) (lf 1135019264605519936) (lf 204817) (lf 204817)) (node (lf 11745452195) (lf 1044936275599786040) (lf 11745452195) (lf 11745452195)) (lf 52232104501263) (lf 114852565098911132447113276)) (node (node (lf 10805715085) (lf 6493920523659648335884) (lf 10805715085) (lf 10805715085)) (lf 97318457409680) (lf 119311441748119) (lf 3195173)) (node (node (lf 1269787) (lf 5903651739295679725588) (lf 1269787) (lf 1269787)) (lf 105015911276699) (lf 140202699612367) (lf 3309929)) (node (node (lf 122606218043535) (lf 8560145018799807512602) (lf 122606218043535) (lf 122606218043535)) (lf 945866985711370435) (lf 2056395) (lf 8043564137036567134252))) (node (node (node (lf 1812045835) (lf 138546787516480) (lf 1812045835) (lf 1812045835)) (lf 103915460059277) (lf 5436465229) (lf 8389533761)) (node (node (lf 12013723795) (lf 8560145011103226118156) (lf 12013723795) (lf 12013723795)) (lf 31339638464533) (lf 136354006221012) (lf 3227961)) (node (node (lf 12684845205) (lf 7674692292762348781588) (lf 12684845205) (lf 12684845205)) (lf 68723839311917) (lf 6241853521) (lf 3506557)) (node (node (lf 801734203301724323) (lf 8560118000500578123808) (lf 801734203301724323) (lf 801734203301724323)) (lf 98531217821735768159698950) (lf 7584210991) (lf 9298077842039919706156)))) (node (node (node (node (lf 1335429) (lf 837768494254080052) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 7674692301558441803812) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6107553867) (lf 679987)) (node (node (lf 13758505101) (lf 138001326563388) (lf 13758505101) (lf 13758505101)) (lf 34637770711055) (lf 14430134467) (lf 3195149)) (node (node (lf 10256777031044749778950) (lf 6493974567954688507918) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 12819259543) (lf 8389369947) (lf 3162439)) (node (node (lf 34636831121423) (lf 6936768487716607623190) (lf 34636831121423) (lf 34636831121423)) (lf 17114325179) (lf 65427989127239) (lf 774706004842872862))) (node (node (node (lf 1351813) (lf 963872580610555962) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 7674728336952530599984) (lf 12416524453) (lf 12416524453)) (lf 112713566560397) (lf 16711876792)) (node (node (lf 3288473615) (lf 882808887701962812) (lf 3288473615) (lf 3288473615)) (lf 8781505959233624260750) (lf 118761551708308) (lf 3277079)) (node (node (lf 3825475609) (lf 7674692289463813898254) (lf 3825475609) (lf 3825475609)) (lf 136901614280873) (lf 8523603999) (lf 3440987)) (node (node (lf 88521357582479) (lf 8560289131788860375062) (lf 88521357582479) (lf 88521357582479)) (lf 4362575905) (lf 1007725) (lf 7600977379558972555294))) (node (node (node (lf 598041) (lf 981901273039798336) (lf 598041) (lf 598041)) (node (lf 12550758539) (lf 972880879779774524) (lf 12550758539) (lf 12550758539)) (lf 100949364644899552838074382) (lf 115457101795695841518534718)) (node (node (lf 14027071633) (lf 7674521151578461880332) (lf 14027071633) (lf 14027071633)) (lf 3959857203) (lf 122609976631447) (lf 3162407)) (node (node (lf 10671579275) (lf 6493992585651732906004) (lf 10671579275) (lf 10671579275)) (lf 9224227824150619963546) (lf 122609976598687) (lf 3285391)) (node (node (lf 8191210140077751713934) (lf 8560289133987883630618) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 11953868501719538221060) (lf 8389533805) (lf 810742495222071340))) (node (node (node (lf 11476770955) (lf 8043735291414593568844) (lf 11476770955) (lf 11476770955)) (lf 103915728511117) (lf 114912858316945) (lf 925761)) (node (node (lf 1220629) (lf 5682263785514463297550) (lf 1220629) (lf 1220629)) (lf 103915996995749) (lf 136354006204568) (lf 3359035)) (node (node (lf 12684894349) (lf 8560262109091584475156) (lf 12684894349) (lf 12684894349)) (lf 12685107373) (lf 6241787937) (lf 3506559)) (node (node (lf 11611185315) (lf 855771896305139744) (lf 11611185315) (lf 11611185315)) (lf 963883583311200390) (lf 17114718439) (lf 9298140892434703007788)))) (node (node (node (node (lf 1335435) (lf 963869282075672628) (lf 1335435) (lf 1335435)) (node (lf 3825541159) (lf 792724800056721446) (lf 3825541159) (lf 3825541159)) (lf 13758980235) (lf 1728691)) (node (node (lf 81604190059559036492267526) (lf 846758100450377748) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 105015240155307) (lf 8043744303020015894674) (lf 3211535)) (node (node (lf 10671546515) (lf 720654011879129102) (lf 10671546515) (lf 10671546515)) (lf 104465954128022) (lf 6241820749) (lf 3408207)) (node (node (lf 52228882915351) (lf 8191147084731138834454) (lf 52228882915351) (lf 52228882915351)) (lf 12819226783) (lf 131407277777063) (lf 783713204097630238))) (node (node (node (lf 319495) (lf 918836586081779770) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 8191291214212866113584) (lf 15637881001) (lf 15637881001)) (lf 1062963875027697860) (lf 1007707)) (node (node (lf 5435957261) (lf 103360737542204) (lf 5435957261) (lf 5435957261)) (lf 62126769446959) (lf 1761367) (lf 3277083)) (node (node (lf 10805780631) (lf 936826793993306126) (lf 10805780631) (lf 10805780631)) (lf 94905178124558541550665754) (lf 69825364451407) (lf 3318163)) (node (node (lf 122608365609119) (lf 720660608948895770) (lf 122608365609119) (lf 122608365609119)) (lf 4362477601) (lf 614443) (lf 9298086841542593069086))) (node (node (node (lf 1253511) (lf 117655261069376) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 972891874896052304) (lf 26941055082509) (lf 26941055082509)) (lf 122609573945487) (lf 140204511576254)) (node (node (lf 1543675923) (lf 7674566187574735667212) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 999917878962077846) (lf 3309863)) (node (node (lf 14698111115) (lf 6936768486617095995412) (lf 14698111115) (lf 14698111115)) (lf 35738222026805) (lf 1144036915530088606) (lf 3424627)) (node (node (lf 10805829777) (lf 7010555469509138186272) (lf 10805829777) (lf 10805829777)) (lf 14295802051) (lf 2072813) (lf 9297996777246626889772))) (node (node (node (lf 13624270987) (lf 9298122896727891165262) (lf 13624270987) (lf 13624270987)) (lf 130303739076749) (lf 14027440272) (lf 3260675)) (node (node (lf 10182981059645083369476) (lf 8559955861018387841038) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 103915996881045) (lf 104576584825608357357961242) (lf 3506491)) (node (node (lf 103364831690900) (lf 6493947550754970746902) (lf 103364831690900) (lf 103364831690900)) (lf 16980091053) (lf 729121) (lf 112159246352448)) (node (node (lf 12148121765) (lf 7969930276531855818784) (lf 12148121765) (lf 12148121765)) (lf 4899528773) (lf 17114718383) (lf 918829986595995694))))) (node (node (node (node (node (lf 155659) (lf 1144009971319963694) (lf 155659) (lf 155659)) (node (lf 10847144904496058220550) (lf 8191327234213792120864) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 5973286981) (lf 111225344864161882050265136)) (node (node (lf 9887797105876965343236) (lf 1135024762163953750) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 8707709976289488486540) (lf 6107619411) (lf 3178761)) (node (node (lf 14295441557) (lf 7969669057857863204878) (lf 14295441557) (lf 14295441557)) (lf 846777897163456660) (lf 1126021967331868874) (lf 3350935)) (node (node (lf 18144022454295) (lf 6493974572352735019030) (lf 18144022454295) (lf 18144022454295)) (lf 69823350956091) (lf 15906709701) (lf 8926396480))) (node (node (node (lf 7158066364012550996100) (lf 7600977391653600460852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 8560226090190170095654) (lf 7046832169) (lf 7046832169)) (lf 14698504331) (lf 7986798679)) (node (node (lf 7600770206283894702214) (lf 846766896543399972) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 105015105904783) (lf 51132995510293) (lf 3227925)) (node (node (lf 1677910037) (lf 7010555459613533536270) (lf 1677910037) (lf 1677910037)) (lf 11511308765289616048152) (lf 6376087639) (lf 3375445)) (node (node (lf 52231030431767) (lf 846759199492243478) (lf 52231030431767) (lf 52231030431767)) (lf 35738356228129) (lf 1908841) (lf 9297969747952281223198))) (node (node (node (lf 1630343) (lf 927853678659469376) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 936849883737489464) (lf 11611234467) (lf 11611234467)) (lf 1695823) (lf 2056379)) (node (node (lf 10805715087) (lf 6493893502061884063756) (lf 10805715087) (lf 10805715087)) (lf 97318524526737) (lf 103367511432038939215151174) (lf 3211553)) (node (node (lf 12416458905) (lf 5903633724897170210836) (lf 12416458905) (lf 12416458905)) (lf 105016045559979) (lf 69825364418591) (lf 3506535)) (node (node (lf 122606218076303) (lf 8560081968405024210970) (lf 122606218076303) (lf 122606218076303)) (lf 13624729795) (lf 1941675) (lf 9298275992726942973982))) (node (node (node (lf 756688309946728580) (lf 126451354222656) (lf 756688309946728580) (lf 756688309946728580)) (lf 97318390292621) (lf 8781587041621250719886) (lf 8389599345)) (node (node (lf 12013707411) (lf 8560081960708442816524) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 136903762043093) (lf 3522863)) (node (node (lf 10805797005) (lf 8560081965106489327636) (lf 10805797005) (lf 10805797005)) (lf 68723570860077) (lf 6376071201) (lf 3219847)) (node (node (lf 12013838499) (lf 8560081971703559094304) (lf 12013838499) (lf 12013838499)) (lf 98530627489893313900199942) (lf 15906480301) (lf 1135001672419377196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135002771931398190) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 7674638258362913259556) (lf 127005338427555) (lf 127005338427555)) (lf 7047159881) (lf 974947)) (node (node (lf 11610988683) (lf 1144050653250650224) (lf 11610988683) (lf 11610988683)) (lf 34637904994343) (lf 14295916739) (lf 3293449)) (node (node (lf 10256524826167014998022) (lf 7231817309306648477710) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819308695) (lf 9224371956382669815962) (lf 3227973)) (node (node (lf 18144022421519) (lf 720658409925640214) (lf 18144022421519) (lf 18144022421519)) (lf 34638576082975) (lf 15839592612) (lf 138547391594608))) (node (node (node (lf 565253) (lf 9298140896832749518900) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 7010609521500759752752) (lf 12416524455) (lf 12416524455)) (lf 51132727140365) (lf 136904835801273)) (node (node (lf 1187857) (lf 846777891659677752) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 117112149942421) (lf 3162391)) (node (node (lf 2214797333) (lf 8560081961807954444302) (lf 2214797333) (lf 2214797333)) (lf 16711622837) (lf 6376054863) (lf 3490135)) (node (node (lf 88521357615247) (lf 8191291199919214952470) (lf 88521357615247) (lf 88521357615247)) (lf 4362575929) (lf 16712016041) (lf 918821190502973470))) (node (node (node (lf 335889) (lf 113257214492736) (lf 335889) (lf 335889)) (node (lf 12550791339) (lf 8560289150480558047288) (lf 12550791339) (lf 12550791339)) (lf 100949364644900102929465414) (lf 16980590828)) (node (node (lf 11879456909) (lf 7674512144379207122956) (lf 11879456909) (lf 11879456909)) (lf 97318457376912) (lf 122610110881991) (lf 3260709)) (node (node (lf 50031738740763) (lf 8559982885914686996500) (lf 50031738740763) (lf 50031738740763)) (lf 105015911211163) (lf 122610245034143) (lf 3342697)) (node (node (lf 122608365592727) (lf 936833391063072794) (lf 122608365592727) (lf 122608365592727)) (lf 1613893) (lf 1663147) (lf 9297942734051098345516))) (node (node (node (lf 1812062219) (lf 139646433361984) (lf 1812062219) (lf 1812062219)) (lf 103915728511141) (lf 62127843434573) (lf 1024065)) (node (node (lf 14161207443) (lf 936825694481678348) (lf 14161207443) (lf 14161207443)) (lf 33538661720085) (lf 119311374647448) (lf 3277113)) (node (node (lf 12684845197) (lf 8560145015501272629268) (lf 12684845197) (lf 12684845197)) (lf 68723570810925) (lf 761945) (lf 3383707)) (node (node (lf 1351717) (lf 7674692299359418548256) (lf 1351717) (lf 1351717)) (lf 118211393151171) (lf 7449927759) (lf 8043735273822407524396)))) (node (node (node (node (lf 1138823) (lf 9297996781644673400884) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 936838888621211684) (lf 1384489) (lf 1384489)) (lf 13893214411) (lf 111830139851395718072385586)) (node (node (lf 13758734477) (lf 846753702403866636) (lf 13758734477) (lf 13758734477)) (lf 91277957943850287122169894) (lf 14430134419) (lf 3244301)) (node (node (lf 10256777031044682629126) (lf 7231844330904412749838) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12013854871) (lf 51133398294605) (lf 3211591)) (node (node (lf 52229017165839) (lf 7010555464011580047382) (lf 52229017165839) (lf 52229017165839)) (lf 105015911243935) (lf 108203214782563847118798918) (lf 9297933719155262193694))) (node (node (node (lf 1613957) (lf 102262098100282) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 882802290162434096) (lf 15637749925) (lf 15637749925)) (lf 114912724033677) (lf 136904768684216)) (node (node (lf 5435957263) (lf 891816086956720188) (lf 5435957263) (lf 5435957263)) (lf 1450033) (lf 972894631594852500) (lf 3293463)) (node (node (lf 5972959257) (lf 846754801445732366) (lf 5972959257) (lf 5972959257)) (lf 1116994424494424216) (lf 52232909938767) (lf 3473755)) (node (node (lf 105014166282391) (lf 6493974574551758274586) (lf 105014166282391) (lf 105014166282391)) (lf 35737953509409) (lf 893003) (lf 7822338308443889827870))) (node (node (node (lf 598057) (lf 116555749425216) (lf 598057) (lf 598057)) (node (lf 6862972516324592599178) (lf 936853182272372798) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 122609573945547) (lf 140203773386943)) (node (node (lf 14027202705) (lf 8559964867118130970636) (lf 14027202705) (lf 14027202705)) (lf 1482931) (lf 118211661586583) (lf 3211559)) (node (node (lf 12550660251) (lf 7674584206371291693076) (lf 12550660251) (lf 12550660251)) (lf 9224218816401005428890) (lf 140202699579551) (lf 3457393)) (node (node (lf 4362346527) (lf 6493992592248802672672) (lf 4362346527) (lf 4362346527)) (lf 11953868503918561476612) (lf 7584194637) (lf 7527082324569524437036))) (node (node (node (lf 13624254603) (lf 9298113888429124780108) (lf 13624254603) (lf 13624254603)) (lf 130304007577741) (lf 14027440332) (lf 3162371)) (node (node (lf 10182836929063844724740) (lf 5903624714399380570126) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 99517816152213) (lf 1794139) (lf 3391803)) (node (node (lf 12684796045) (lf 1044916484390486036) (lf 12684796045) (lf 12684796045)) (lf 16980091067) (lf 761889) (lf 783720902222528556)) (node (node (lf 12148056227) (lf 7305793446681575456800) (lf 12148056227) (lf 12148056227)) (lf 1035941177349128326) (lf 16040911055) (lf 1135001672419770412)))) (node (node (node (node (lf 1597579) (lf 1035926877187342388) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 8560081975002093977638) (lf 7046766631) (lf 7046766631)) (lf 13893198019) (lf 16778936498)) (node (node (lf 81605370651179753903570950) (lf 1130531059751780372) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 97318524477583) (lf 1744981) (lf 3244303)) (node (node (lf 14429642899) (lf 8191075022739054264334) (lf 14429642899) (lf 14429642899)) (lf 101167016493206) (lf 8389369941) (lf 3440975)) (node (node (lf 34636696870927) (lf 8560081966206000955414) (lf 34636696870927) (lf 34636696870927)) (lf 17114325167) (lf 128108608413863) (lf 9297942726354516951070))) (node (node (node (lf 581639) (lf 9298077849736501100602) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 8560226095687728234544) (lf 3154485291) (lf 3154485291)) (lf 936861435992506508) (lf 1007675)) (node (node (lf 3288604689) (lf 999902478013808700) (lf 3288604689) (lf 3288604689)) (lf 62126769446957) (lf 52232775721031) (lf 3408159)) (node (node (lf 12416393367) (lf 8191291195521168441358) (lf 12416393367) (lf 12416393367)) (lf 94905178124558541550600218) (lf 52232909873183) (lf 3514795)) (node (node (lf 87421577519247) (lf 8191075029336124031002) (lf 87421577519247) (lf 87421577519247)) (lf 4765294659) (lf 109412288176133264657432618) (lf 8043735266125826129950))) (node (node (node (lf 1384583) (lf 1135024762163740736) (lf 1384583) (lf 1384583)) (node (lf 33538393350157) (lf 8191327260602071187536) (lf 33538393350157) (lf 33538393350157)) (lf 122609439695047) (lf 1148555359906676926)) (node (node (lf 1812111379) (lf 7231916387398939181068) (lf 1812111379) (lf 1812111379)) (lf 1532083) (lf 999917328870719638) (lf 3326247)) (node (node (lf 14698373275) (lf 7305703368091958116372) (lf 14698373275) (lf 14698373275)) (lf 35738222026797) (lf 6376104025) (lf 3473779)) (node (node (lf 88521290481808) (lf 7231916398394055458848) (lf 88521290481808) (lf 88521290481808)) (lf 14295867589) (lf 1941709) (lf 918828887084367916))) (node (node (node (lf 11476885643) (lf 1135020364117442638) (lf 11476885643) (lf 11476885643)) (lf 130304812884109) (lf 14027423888) (lf 3293443)) (node (node (lf 10182981059645284720644) (lf 5903633721598635327502) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 846777897163571364) (lf 104576584825608357357895706) (lf 3522875)) (node (node (lf 103364831690892) (lf 7231817313704694988822) (lf 103364831690892) (lf 103364831690892)) (lf 1135011022429913260) (lf 663585) (lf 113258757996608)) (node (node (lf 6641602578041397330052) (lf 936836689597956128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5436416071) (lf 16040714415) (lf 927837185984954414))))))
set_option maxRecDepth 524288 in
private def p17594 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dae31f8ada8ecf0e3c539472d8b021cb23b2c64514d516d601a89f68b6716d42d947618c4e2b0a3afc22515211d6631f8a7c8eaf17bc533475586da204a3a9c64513711d3e3218aaa8e9b18fc53b473f8076220a39ec23915c91cce31e8ac8852f17b414b45978bce2aa219fc63f067d03de01580f687af16042cb41f1805a07c20f9c02d03e50f5601783d687a700bc1e943d1805e0f4208bc02f07a902260148088810b00a404240878052021a089c03b0225044601d8110822b00ec08b410f8076045207dc03b021d027601580fa807300e404e409f8072027a102c03d0409081e01e8206840700f41014209807a082207fc02b01fd03f601580fc81f300ac07c43e9807e0fa21f5c03f07d50f9e01f83e687db00fc1f6400f8eaa003a36dc7550db51b3e3aa86ce8d331d5434c46798ec219e2387c7610e1d1b663b086d88d671d8435946a78ec21a9a397c73f0e5d1b0e39f86c28e371d643a947138eb21d5a383c7070e251c36383874e8e0b1c1c38d46dd8e7a1d3236ac73d0e091b4639e86dc8d231cf436846558ece1952347c7670e1919de3b286768d131d9436a46178ebe185a02cc69100b11a1e34780588cff1a2402c467d8d0e0162007c67d001d19ee33f800e8cf319ec00746558cf2003a326c7710ed61ccc280433b8c7e0cea1a1c63f06850cf631f833c868318fc1a046398c72193231dc63b0ca9140631e850089f718f427d44fd8c7a13f2549c04115f929d63238a74854308b4150403380662a4a2cec0470b3903a632280e8878f011c1e342a580fe0a9210ac04504290fe602383f887ef011c1fb43f5808e0fd21fdc04707f51976321865c8cb7190c32d46598c86196232fc6430cbd142e322850a8a13191428443598c8e0d62287c6450a1d141e32285068a1b19142864abd8c8a2b3a054c041015102b602080ac8247010c09140ab808202aa052c0410149029e02080a6813300c404c410b8066042a0ffc03503fd0f8601b83e086a3191c1a843538c8e0d4a1aac64706a90d5e32383568ea3191455e45bf8ea216fa33bc677001d01f603e85d09603180c3028a268f9f2c043e7880505761f9a3e7c2bd057e1f3a580c86d101e0ae43fb49e987f20f2430f4497892a125c01341cf839e0c6a1ddc3bb13d20ee44ed43bb87760ef45144aff830605f4039809895fb01f40534afb85be0e4c5584989882211b422843338666262257cc4e70c692bde24584b695eb050409f86349373123430f49898662019a48bc917131206644dc49bd937a263c0cc891c95e70ccc08c831c95e3133431a4a71882a29c253bc24314ed1c863ac872095d71b8c37d476385ae0cbc181408b80b22bac04547438e861d8c38f468b8ec21a2c02c4aef827e019a357c7650d5d2b960a38ae48eb71dac3ad861695db204c3ed83650fa9204e1b3836f10251a963b386a495d71a54344488381ba044243bc8830a22144c43b488390f214744414ae980860114191475d8ec61d7430b469b8eca1a6a396c627098e1cb42cb46958ece1a520e7c1cf063d2b9e0a48ae581a6019a571c0d500cd2b860a5863295bf00ec358811095bb052c03346538c82194a56dc33f0dfe140256cc50d0ba2126c24c824b15af091c0134aad81aa11f253ac15706ea29d2384c6430bfa2ab237fc6ff0e121cea56ac6430bea196a327c6450c9d2b4e320864e95a3034c0ef472b8ec61caa567c48d0a0d1c8e39f8722959b035c0334acb8e121bfa3b4ca830ed12b26243852709f513fe31f814f0a5a13fa563c0d708fd2b161c28a6e8e8b16043a24ac387ca165a560c3d9004d2afe20b843c957b106c246850c8d771d9435d468d8d1a0162536c6470b9e094c12a8a6c8ddb1d8437647518ea21dac38e46f18e7a1bc23a9c7530b7d2aee16f8a9e9573028c2344ab787be10f255ac15715691dbe2f38097050d1cc63b78730956b191c16f839306a50b362478491004d0b2e166806305952ace32386589547191c0b08aa2956304841914aaf8846107c01345998b021662556c3990cb52aae1cf865a8e7308c4115858e8d031a0439c4aa9812e0a22553c76b0e652a9620e8419004d2a8e249854b0a1d2a862ee858e953f048418e46e78c3a137a341c6830dcd2a763b18742852f08fc15d82968e8b0f942cc472d8e8a1d643964a9b819e0b3a54cc5bf0e6e1d643a94a978906131a54ac7310ede1da2371c7590dc52a4e071810a95230e94192468d8eaa1a322cec3c107ed0a86022859d05420852074c4930a11039e07480e70c3d2a3e16b831c951b132c30f4a8b8066050c03349f783ca0c040ff445f88be0ffc1fe89f888bf27ec20289f6878f117c1e383f4854b0a941a781e904ad2a26022822f00cd2a1e22c847c9407011c03347158c06181450146f98c86187a366c7670d991bde0a381de8deb1d9438a46858dee1dac35f460b8c721bd437e86850d021da439c84fd09fe182c2db864c83530e3c04d81a88ca319042ee86508b6716cc2dc861706761d743b186f8950b01842774a838ede1bd20eac12103a929ae535850e95031acc3b0869e94ff191420d850c94fb053c1a14a7b87be164a53cc76b0ded29de16a833a94eb09241aa4a73829e090c27e8615068529c631e84850a3213ea537c63d029e0cfa536c50d14d7126424d802694d317e410985a494cf14bc20883e5089d) (ReplayFast.packedGroup 6 0x29ea625c0b1010d31262ef858e84d709ac2e843e788920f9a089c0db0225311e22d83f4988b118c0dd8b7c8517134c27942818d561bc419340f38502171c14540f181e603c2621c149181931060a584f2987f052c31784f097d72fac0ec4c3d87820f8261dc14909dd30e603680869813154c60443e787fe0f9a61bc23d00cd30d6246850c9867052406381de986305240ef4bf5824e2fd2617c1ad16b530b603580b1013d30ae22e8c29819611f2613c0ed02452fd607c86a30d5e2fd2612c4c507cd308e184861e984308dc5014509895a2e3200cc48d0a11004e009801900cd0046008801700cd306e0e18c1a976b2ed407f4c1f8862021a5f4c0ed18051d0606a84788b331d6c3a08598899f116426783f485e7042c179861e8bef064c5f445a38bee168a60ec12f171501de03a80770ba1306e2688c0e9833050426884ee982f0a5401c4bd584562f52364c6c903b130560cc82910071304e0318099003e0f825b8c19916e12e1e0158b86982307143a3408980d610b40444c0f82822d6a606c031019a019a605c68f0e2d30262fd865e980f0d741c1874c90ef154c5334875980e21dc28f852110e9301e28a8876980b08741924c03828213440914c018da2081a5ffc21903c607ca5fec23d046a163a5c4c12701ba06745c44bfb805e101c3464bf980de00e25fbc12717eb037407d4bf38d5203e25f8c0c500e20292144c03500620a225f7c06d01092fb603880a8866f018c030833697d71b1435780fa97d304a40884be782960cda5f2c0d1086e11fa5f1c14b00ce08e411a828497c3085418f4bdf8e762b2c19e4bdd82ba056c0134bdb8bf6156432f4bd98d0e1bc43af4bd78bc21632019c13b00652f560f281fe97a7164c11b858c901311cc238880897a3177c1ed8592979f031c3a34bcd890e14025e5c41b0a0d2f26245861e8ec316043b04aa3827a048a536c61d0a0629b41ac4161954605842e78358978f048426e40e785ba039c182435185be0d4230bc71b0c2d2f16390844e9787053c5af472d87ca1cb25e0c64317212efe120833a85fb0f7c2ef859305fa12e25dec0d503bd2eee2ef843d0886163406885af00cd2a3e1978a8e86a717841a947f581da050409184cd062b0c5430f47f18742048a3f7c7f50fde14543f847f58a22147c3fa4bb983321a72076c0ef01da187a59ec4170bfe2cf2157c24d041e17e415744458282134c091443f888a171421f4bb7864a2ed637886aa976717842c74bb1805202f433e4b87970e19fa5d7c147018e2de25d6c2fb02152eae2d8806509e52ea6068847c886710cc23f4b5d80ca2d725d3c0fb001a080a5d2c41b15792e8e2fe8ba18746197a5cfc5c10b92110259ec5e716792e76031847c9737035c23e4b9985ae0c6a373c1210dce2ac2219c433087217425cbc4ab0c3d2e5622d80a896ef03145bb40f181e2187a5c9c0dd01f12e4616b861e971f001c0424b8d8616187a5c5c0df01f12e2639f86b1170f1a9407c4b8583e62e0e10386cb8d121b2a5c0c1e3040d1a76035869c96ff0b8c0134b6d96da1a7a34ec09f0d3a1a540434b7d80e20314053454f8842153c2874b63955e2d8a5bdc0d30ded2de601b8066902f208c3f3836310711f6640b835f0fb11f761b4835d0fb92dde038809896eb038407d4b73816a02cc4f04b7180de027a5b7c0c1016e24525b6c6b301f52dae25180f895db125c26d47d384860a623aacaed0eaa0d841b587d2867f0e3c12181a90d0a0cfa5a5c6650cc221b2323c64716950e4616f839096a72d4c4374b69818e02aa5b3c0f716cb1a943584b638bee17425aac2df072a2d545ab435586aa172c32d4b618d321aa25afc2d506ba0cf25aec061059d0e461c8824f06b12d6e0758122847f0e2411f8b2e96b30cbc5a3484184920dd41a8483d908211b441e4b57872a196a5aac5cb06b12d4e337889096a3090c5374b4f8cde21125a6c5e50ca52d2e16f861e96930d943a64b4785ae0c023a7c5fd0e9d2d16170821496870e3c121875896830cbc31a4b3f85ae0cbc17f4b3d848a174259dc14f06812ce624284fc966f07f418242d986e60b6259ac1090601115620a85f308a92cce33788029663104c27f435383fa163a16cc2d906a5223e3348661111d12de08484b6965f026c2f982989313026c2f98988965b105404d85f308a12cae305833c9653105c2ad4b27821212d2592c5bd0a012c8e030847e93670b64180435786ea0d5a4a1c9b3031e250a590c27b0ba12c7e2f08592963b106c5894b1b829213ca03dc07b01592c662d68a90962f0f141f04b158bea1962589c5e7012e1102588c1e703fd2c3e1f185a4961b0f041fa4b0b891a2b941ef84f3028a12e2560c10905b62b0425c4b0989c6297a583c3d10e0e0162582c5dd0b191d1e03c80a486af09241ab472f882a121c3a08747154e1c8c397850108aa066426444c7898e1cac39a4b0380f202b2259c48b09652bf60fe82fe952b2a5431c4ae5891a12ce1ef84b295b7195434e4ad982261abc33e4ab78bbe2ada567c079014d2b262ee8ad28e67144c2098732958717f432c4aab8bfa197a554c2d506852a462ef83df0b191d5e236875694fb1c8439b4a778bc62b4a539c48509f7105427d4a6b84860d0a533c5fb0cb127de38f872b098d26e606480aa91070f041fc408b8052022a409c64515b1)) (q (ReplayFast.packedGroup 6 0x323c28083b107121cda659c31b03820c7a605cc0b07d532c624687fa99130b54310833a8e8b189c3a24c878c8a109c6444c778a061962286c6450a1a10942138aeb8a96187a172c243165e2bac537425385ca094c1ac4c5587ba12e23a2c5ef0e892e9e1188320895319142544b6190ca14a442940f38bc203ca56bcad511152a5631f8a94954f053c59d861509f92a5629f814f082a2a5437d873714d72d0c30a85008d7f053c20a81a90d7e2a9c53c85010c2a29aa558c671112113260d78c5486470c8c2644a958486321a538ca710a322a5253ec3430a011b3e36786ee841f189c107447b81ae11ea449cc77112521ae337886a8ecf1cc454187668f3f11c45398a7d0b2d1e5e3cf82bb0f2d1fee210854d0a0d1cf62358b1c8dcf139c2ad45cf98c21fea2a7c0d305a1136e5b08b92873b01e40b14107820e12ea105c46d0a5e111c214849f09c614745328a61150a11e20f4c1590a9d07561d0865c83a707a418f40a3824215542ff80a3073a07540e985cf0dce08341058ab115da136c03f861d05661cf418e4ab18292019a373c39d0aaa1b9c5588ad707de09442a545cf814617fc06a80d30b9d1ace35986d9174d32be0358038995b133430f49b3819e0b421b9c373021226ca27dc4870a6e13ea5c3c0dd170d1c6e209871a982b02d460a4baf80822eba646c21704091dbe28f884c8bbb17746464031806219143b7452b8a562222655c5d70fd91fae28a85210fd532a62e48442904f11cc413453d86f620821f9c3f309bd09ce2f8853d0c75099613282730ba1329e048841d08810f6e2ef8aa5004e0f6c21e4ca5813611523b4c24306770cec3b486388edf1dbc0ad4ca387821a2a447c04300820742333c6290cce223a55cc38f0e99173e55c85cf056532861d08bec993f0dec3284c87882a321a64ec65b0cba326e2fd855a99330574213850e8edf172c3b741fb83f60c0a5ecc22517b1314e20d8c5296ff05f40c1807302c52d5e06380a696a30e3c5a849dd8a922b0a2a5c2e116fd03a60ac80e88513173c21284270512009a074c54b01d10e263718388932f04ec5ab492793ba265c0c78926847f0ae411f40f58bc203d20fdc1fb03ee08520eac39d03a92ad61bb8ab485b3055c16c465f8aa2197a64bc5490cb932562a68a66984b0e846124bed8aae19722f1c5e317d92ace1d0865a8b7729e431f835d05aa0e142dd875a94db0b7c559839515d229b21c8c1570721324e2a8815918e9324637f8b3893eb24ec4d4818f13e9323e20a814f070a14fc3b5465f8742197a57ec0dd024e2bf2539c51114e50cb616b8105065a0c022d0c5f50b412b7e32a812715bd2e862fe85571741323601b80350b25322e1cd8a7494e714a45394b378836110207ac1fd0b2603d459b4c8985b6187a2ddc5bb0c260cea191c10d04020c8a643c5f30e35321602280470b49320e2e782848db7080c36d86b48f2b1e5415c879c87130e245974b6783ca085257ecb6701f528be1ca865c8ebb1bfc5af44a98926187a079c37903fa2cdc57e8bfd01e6024c54540f5879e03d4254472f870628ba1a1c63f0e6a1cec3ae8acb0b760d0a107c3e50e5e1d820f6c24d041e07b2018c035006203ca164c2c90f5a0e0c3cf49f18046058a3fdc0f102c50b261c283890ff5018603280610591269e0678098931b27944db819d130d246e4c681a5123510ee0cb8900852f080414b4435886a10ec2e849378b82172421e4811926e27c40c789a68ff3061c4f147d190221f443fc4c81828a042a1f8c04707e2009a54fc2df153e2bec117821498ff05040914811857e0ae44084c7d81ae0b421e5c3cb09391f4615e87d08e731ce410a4c7b8b262f4c0ff4bbf85be0e4c1ac4ab98bfe2ae21cbc24f072e0d625abc0e30245204e5ab85cb10250d461248350961f1c8437185ed01362cbc14d860504022c3c229459985aa0d8c5df44338b021662179c0d1086502062e680808287050c179472f8a7e1cba4f4c04713d11d9e31f876682030de40804c678162319a5b6c19916d930560378c14977302c45dc45b5845616d2634c13118d12b8e0218ae2811302dc0444c79825e03e234ec0b10d392ebe11e8bae9697198c5a549898a66262263bc66b111d2fb61bd8652975b050c5d64bdb865e2e623b0c5ef0ec12dce05b8b7296df030c5b7473f824e1cfa5e8c0c517d92cb61d08bda95af17fc05182b4810303c4040816290270e541a842db85ba0b6a0adc0970836204c22185d102b605741ed8ad68b2f14fc59641db83ba076c033410183fa165c5e8824b048e009c16e8101060931d620d850a95bb08e456e4c4998920f82639c40b018619f2638c45907f531be0f181f085570944155807c98db167c1fb4c6b819611745b5c1c7159d1a2e2ff846687a3037c0998b6a800b00bc387868b000a0f42634c2ed01fd319e218869c98cb06245fc4c4f81a2313a631c23b15993186040807f0ba112be257861e98bf060c62ec0d508fd0b6e16d802698b703540c14c5988ba032c23c4ae3827a2b8a1d1c5fd0746196a5b8c2db05ba2aba5b6cb7101c22db214cc5ed05310b661c982d898af177c2204c55818e2b3a629c4930a92141a612c5510cb92fd606e8bf4889310141df844918492e4e0938b9298a32e5c2774c4f886e02622d1c3f50b460fe2626c42f189701ac6254a7b8bbe) (ReplayFast.packedGroup 6 0x6dc57d875c945b0e045cc4a23874a287e0988bb701fd286e5018ac0937f1cfc5b28b928c83190c32082530c822d2a4bdc2f70c3d09c613889a6924324844bd82270436288a4bdc9211436087c5164921843a08a41128a1e9217174428285ce8147198c05140098522002247fc31f03ca164a0d0c90b034223fa485c90b12f606944df46f784c22482373c6f703be052431a44db986a1b9a042c4db01092fd60cc8bf490cb219432c4b3b8a222cea598c513166130be1ec80268e5b17bc3964b258c6616bc0334a6f8bfa196a263c487098e13ea398c14f0e622a0c5928a6e95d3051c06a8ae8984317842e84a8d82962a34628411d80360474052407f80f201fc159400d82620bb400645f781ba17da3aec0ed154513fe1c284ff029e1d720d0c189034126de48689b7031e25f2608c5810c4e138c24183e50eb61ca454b4913821a26f40c3818f1225193e32785c5186930060648066919f300446780bb12c1300605e80c311992fe62758c2697db11dc06c4b3b8a5a053c6488b3a97d70114118806697c7133418f483d907a20ee23984711075271e4e386050c06274a4e3c9c10c02271a5efc06509dd2f762128427004d2f3e243838897930cbc3194bbf829a30d25ddc8d3031e231a5d2c237047a0c0a405c25b07560ba43ea47fd886e0f8236dc6db057e0aec3fe46db90960ae440546b385ae0bfa01cc02b025e02fc33e400984361acc34f8039000e002436d4665828a12c427745998372265a29ec1bd15a10dde5a586650cc61bf456986510bca1f941bb85990a790dde1bb88368c2b16b4319433d8c2a0cf25b3c22b16cd2e5603b809895cf2b9c41f82028e3718f438d4b87808203144374b71817e0ea45124b638c4e0f942f78537082a121c4fb844e8bbb177464341db8bba076a575c5dd15d514362ee850c87b717741ed454b8bba152a536c5dd14d90fc62ee83f095c717745714b618bba2dc2080c5dd02010b6e2ee82da82b717740ad4aff8bba2f72576c5dd18c52b362ee8be2958317745dd4aaf8bba2d8a553c5dd15d9125e2ee8496954b17745604a898bba2bfa199c5dd066528de2ee8aae9407177455242cd8bba0b323b2c5dd0ec9237e2ee8a88885b177450140278bba009a033c5dd00cd10ae21588df147610b451b48df88622a9a215c8e311c210ac46f4a218436089451042158bfa17d410a4a8b8bba2b3207dc12b01f507e621b81f9182528960708a8a8ed30b543b446bf86ca3222172c38f05c918e61c786be841712f410545db8bb618e2107c5ef041d001609380048847032c51240a188460282573c0b318c91e1e0588cae851306bc5e740318bbe00c207bc5c50511002e2ee823b15cd001606e80f6800310b40028697010e0004005878693d3167c4f44b53831224225a2c48b09ce12d2595c5c10b8a119a2b6c56d14011196134827b08c3119423085d088d3177402383f5155e11a257dc2d717912bbe12f87e295d3177461b4add877e0ff408b4a2588b6029a1e2c4b1175a30fc62483c502851d0e198831a87af0f5c3a1844e863b0c845a2831c92470a4c1488a24851f24ac491828f12752b6e0658b94822304b408840a184a202840414ad98bba019c56e823b0c65166e0b9816d03a111a61fa85a307f2166c234478f8bba010c5774787805e10b42028b068ed318841b287688bbb1e3c3c3866b0bb919a633586690a011e2e0ca81a3130d17762ee878b0f1f19bc2ee86750f1d2aee4f683bd14592ad61d0865b0b822b4a54cc415153229ca553c42f14692646226869c90a700ec429491f80762b622dec4ff0b7a2a9a0d0c1a10332264247fc91f033a23fa558c42d18952a7e30e84b889fb2f7c27e433b8bb60cea254c2d70951067e0cf8bf89517061c0948bea94eb00cc256861e94e315245d24893894e2fd20f1c1e3009e300236dc6db01f51a36201868c8ccf03243334879847a2de2437c23d151521960de865a90b730c425a4853824e2e1a41fc6d10d4118e61b38638904b04f461747bf8a361efa291c5170a461f0a403c879107e053c3dd4801828a13ca0e6c0e303991fa612e87e380da02ec04247d18262088c17683248ccf0a8c6084647837e1d1a1fbc14f0a5a1454595433b84820cea1f9cbf907271a6c36281d886a31f441a8886e81170974045425396a60e4c3378252872f08c410a41cd839a300a1c9c66b10e50d4640382bb0fd10b6616c857f0afa297219bc6730cea140216cca050af227fa12ac0b9025e0762051c8930cce2ac200ac0a3002a0952051cab50145058640082bb0fc5028e5a580a302c20b6455a887285b3028c0b08ab504a719d444840a382c219bc0514249804a08441fb416187262fb2051c2490726216c16f816104a62d841c982df002a2ba4051425387262fb43378121151e209416c801505be05844328ae9066e214c051c0a302ae094a19bc62114e2176c53a87e885b30d6c1b783510fd100560ab80148493122c32340378bc216b42c74015802a00dc1c982df06b2171c12482d918f5095657d8393157608bc16f8ae902420b640ab8337072e0d6412981db04aa02a40e8409d8eae1d0c3b04035806a3082006c09d001a07ca129c1210aaa0e4c5df825304aa2a7c24b83f2911b2b6c04f486b8f6219bc3e245098a1200ca280cac910d622321c4c3850a7e1afc20a8243029e))) (q (q (ReplayFast.packedGroup 6 0x2fe4247849100fa0c7c2d681fa84a319ac33a81ed90a2213442f809d10d1072e33a8838833f028c0b084eb021a0dec08485af033e0b2c2be82a50c86019c0e584b90c3a123c24883030b1207dc0138a1b011a05ec63080790bf62fb20e5c64309562e420cfc10d06f61d3c2be41618c6a028a086c109060e2cd430e858b0971028e64f80438cd619d41604017802e0cbc021407782c20afc15e87cc809f03443464043802e028c2458c41014612342458491091e18740218017047a327c08484bb033e162c2d88379009e051c5d781cb03b62de406a82b303da1d3c53482130aba11a2027c1090976010c00b8587033e0de411e85b10b16028c64f82b30c3a07b40864017993e010c084804f0c321874247849106062cd41bc8077002e0acc15b83930dce016c2be807d8bfa094403e4017809e187459a8379193e0acc155807709d6013c30e8b35008604245d2830309561234248861906e6327c15b84b7002e05ec12f82c380ce0a9633a83f2802f05bc0b18079003a005c00880d91436162423b85ff18c1097e02d808d03ee0b3203bc04f09160aac58d807683970be40e540778212013c30e830300862e940fb85890b622cd41bc8619193e04340e582cd054a05ec12f8076854b318412fc5f506a1043630c85f905f20b3403b8c6102f5013e64f810d06f20acc15580a315f20424086804f097205a40ba8c9f0afa190c1d18ac30c3e1b9c18d805b018e097c0508b6119460b6a12fc4db0ab60f0c2ee404f821a0de464f804f0565062e36d87cb057a1f7a027c0a30d8e2b0c2fe810d0212010c1558c9f0d56187c17a84b706f212e417e8587009e05ec5f2837116ee0f041e1868b09b5013e15585fd0cb62b0c24f82e70212327c31486ab15f22fe41bc837302de242c2e782a5054e062c3028a21009e0afc16183b90655013e3028305009e1b2412f8a1311d2097419546c992a225240c788fa8d8f327c2be46ab8c8615f2051c2d7193e028a25bcc9f0725028e37c80a287270e8c2be4371972a01dc02d82da83971b1c3bd82bb0ef1013e15b804f119e097c0e5432b92d223a4498839313410c1633587b285f317e464242c18ce221c2155c04302120aac30e83030b1612ea159c66b0f9d0aae0848043096e162c16b830280fb16240fb807d004d09462fe8643008a0794013858904a20aac1cf82b284bf04c45da832a84b723d44a6818f1289094e3c1877d0f0202743bf407d84a201f4158419f82122c9c25d861d0b160c12091c1230fbe11bc3f0412385761b6c23787fe81f70b7430e80911549010e15b8109093e03ec129825f138e010c30182e70fc62e6405d80df01fa1aa434c8bef15de097436482f90c0a294a021c603113e05d4129825f056e271c07d810905ce127c5cc80df01fa1a8c355869b0daa010c3028a6314a626c432583b302460dc2021c60505ce127c08482531732097c15b89c701be03f435586d5113e05d45318a530c960ecc1b882c10085048e066814704b6286411a88df181a289c0208c151281010e0218253113e05d452982e7093e04244b9825f13a6037c07e86a30d3603ec0a382bb04b6286411a830f10b62964248848b033e048c0da894084bf227c129810902d2059c301825e8e032bec412425f85ce127c3f18b990c0a02ec5298a630c960ecc12f83710e021c0c3538699171e03f244fc2530e2a180c302857714c51fee4888777831e2602376c23506091b263028a18873b071c1ce43f38cd61e32129c3f306f60de45a582530cd61d3c3e74661961a0fd41e4c3c9097102a65d180a886a30d4433087ce8afb2d2c129439380d6021204fc393013d0fce1f9857c8d8f0afc15e877687e703541f9468d8022313a2bec109030603441f9ca9108fd0c9601f868c839702d405d88c88317190c078848d0ea605743fd847708fa016c55240fb8c060adc07d818b13da02fc55d849f021225ac09782e701fe1a9436381d90396268c0c98187031e293c4e4893318d629342ba8a488397061445881cb139206345278be90afa292a0e5c8b1149a2bec2b88c0f1495062e1dc818b0256089407d810905ce127c0e5892112a5072e1128a1f0aee25da0c5c3b9044a0b9c24f8a4501f60424173889f1296254c05f8135064a25641f9894f031625bc0e58afb01da048c0a0857d12e9062e09a818b18090fce08483f2864b042407d8953026a02fc4a5822505ce23444a78319064a25bc0c5c6ed03161b2246bc0d108fd2346084895312960fce4bb85710ac625d460d8978839702fc0c281cb11fa0a441f940fb82120b9c24f80fb12d604340ba816911d6272452680bb01be03f43548699187210a42178c5d1491043616b8b3481f70424173849f021a0b5c59a817502d22a441dc812b044a287c19288d1129e25dc37486eb0176038403686af0d2a021c07d842f033a06644b9897918b223f23f1c60511e10436112810d02120b9c24f82d706062cd4115817502d228b409880ff143e288c35482bf0d321f8c18c88d68fc723b43f189cc945b0424022889f12962bec0ed875c91af235c3f1898490b7310c593431b81aa042430e885a821b0c6c08682d7063d24865168b9286370424490894b113e0b5c5b2831a973318144b94a45826203fc516c6ab0de219c41954921856e2484173849f145a29141dc8a1e948b22c452289a316cb) (ReplayFast.packedGroup 6 0xa3c14a8a1c85df16342c78b11172d0bae33882ef05d6282a155c809107a0aac1c18a328d8f29840c989ac8a4314843b788488a431474290885880bb0174277430784d60c1a35dc18303021aae0a481b303bd1aa65618be080cb16c403284f08d4f244c4c1421583ca0852160c2c10326061c4e2427b82821a9a050c23b014109a613d826903ca2aba155c923051d08b6155822c8d4f190c613436d859a0db21eec5e10b260a145cb83dd0496152a34cc269164111ce5cb843e86df2d74279436d98aa009a1b4c47306d220643eb836d10510da61b784bb06d21fb21b7c36b06de1f7a158c5fd05611a363aa835d06c61f9a338ca0d14520bb44ae463788e620a231ac5210c37144c431427d927a25c447789cf135a01bc04240fd938203f4494426b84fa09aa2ffc961138224a45fa89988bc7171464145dd8106152a2eaca35147628e44948a3d11c21134633455d804e0b341e64555857a0d74397429d853a2782234c75508d113e60bd817d01260dfa22fc4f908be25b41768a148a9f05ec13a817c89f3117c17582e912ad137e2ea85d9195512ee239884c896f110c21e809508f911a64158831105e2d8c416445f942625a41778a4286f708cc1378b110c3d007600e837a885f11a42174373896e117c4fd89f913fe23744f5898b077e10c4112812b160d00061b989d913ae236c4c389df08be088c00044b7807e00ec4d543b188e2209a14eca31141e0a7451543998c860e641658375076205fa234c0bf06e510be1b980c301762372206c01f13e10fce15e812287630d3430f42bb8f320aec3c9418d8762061c0c689b4876326140c989d4875b11c4239884687572fc42ac8bd086f700840b14335864a0e4c0c7832b832e26ba192c3f312310bf6248848d16fd031628985210f85027e037809e80c3018427940a9818a01c40548b7c85bb0b740c3818d135d0bd65eb8bd4856b243c0c7897e85570aac52183b1145508b64f089eb075627ba03ac9b30596269c11685fd00ea0ad216ec9d103262602162c0bf05f90b064be818d133909e613c827f0b1d0aae1d683b71461099e13380cf008a17f4162831b073e0ad214ec3ad05d21d5441142618c86174414e832084bf1b340f94045808a08b4033425b846609bc0ff82cb06fe2f5412685fd06920ad211cc9e11382061c4cc41618dee249203ec07d04b503fe03c81c502c5005e335801681f72eec46d40a3880a045a000c12b000102860208c0080fb01f40c4818711e501f64a3819911ed001603e835300fa0aac07d8005018e01040a48067096e03ec0a48005018e01f408481df035e12ec0c040178ce21f1a002c0fb0142001400b80d500fa11fc2f185fe802f03540a4847f00ce178c1524005858203ec084855d08d206040028825168a028a002c01701f602842a7810900fa157423481810c6a097c0a482e7093e08e40c281dd036610b40b0800501fd097e05880bd125103fe07f825f0d4624043578bf684bf03fc3638325147e08a451542398212005c03e80fb0aba02842a784690c6a05240ef80af05ea0cac002c6ab05ce127c0358239133228c400280850d52098434c8a0f18960bc421588ad172d08e634686970d4e2e4c0fdc601133d03f60cc89988143157407d810900be018c0328335014206040fd861d05ba077c23f81551549028607d816906f6157419a80a100c601f400b8109093e11fc5ce842901fa18dc02140fd888e019403181df030a0b9c11c869d121a23e449580df00da03f435186bb02a213e449685590af908e60c282e711b2231c46688e301be01bc07e86a30d76054427c88e5037215540de8a8f09e50286031805f02120b2c12f82390c3a0b740b48b9d08fe028455243358aba03ec03e8109002e127c2ee818103f6186c30e8701164e0cd425c4239846608e418343358c3a060410b806500c6017c17381df030a06cc0aa82db0782137c2798335060e08cc20686d502c325844b1842f02c11b5607f832515fa2402192c6a9005202c4363832481ff2e4c07f813113251b1e35186a90d361a64616846f189518de19a8636881b103446646ab9252180449743259332049c192468d8c023134520463591ce1804470440d918e239c47088d3016e10322aec0fb02ea194407d84b7019a01f42ae85ff8c62010a2aec14903be0a940ed44b781f605d403e8651096d0dce1b980b9018223821b9c8db017a278207dc10901f6060c1bd855d06e517e62fc86350bfd1a2e23984710f6918d605e80b7118917fe46e80b1123117e605c80c10166232a2eec37b0abb01f425b40fb80fa0dcc07d84bb86f612de02183350c6503ee031805f021207ec07d8a88864b28fc1928a38860b19d4182437386e604240c1846986f6010c03e8bc8881b103442943f39316069450043c3831e064c4964393927a158c49f4373802e0b0464f89b30656052c1b980d105850dce1528067012a0dc63358675109a11cc51d83518aee2782195c07d193e18cc021431b8082031403342fd96e62dbc49442f993c218044f342f592ce18044b042c180fa0aae31880a284bf08cc11c830283f704243768b34833f24544c381a513c905864b288cd11f226444af407d8212028c03e837916b101f6051832f00f904362148c4a80fb0b5c086819f014605841bd8109168a2e94181854f0afa0a9432181db0c3e)) (q (ReplayFast.packedGroup 6 0x35413d857305e203f432583b300eb186c42640118742004202fc0cf1536017c56c4011965a11dc1d184eb000a0004328864315aa0d5432d83fb0b92062c0dc817f02fa223c1d584b1095a07441e6861f0a120c5c2a58633011e0234008823700ea048c50b8a511476202c52341b988ee07740dc82a515b2019c04f83310641062e32d85c9165a2b541fd800106aa11dc1d1855109d60014328864306f605fc0be888f075612c425681d1079a187c284854b0c66023c0468011046e01d40c582f905390dee27586510372077415281db066218cc190cbeb06410be641d88090762155437c42f1934a24d40cc89ca854724ac4cd8199138508e615189b883f70bc430f41e185f2271c0c381e10c0a07ea0f0c2f90472180c0f0437186120c12178cbd70b220bc411a8b1086df1d3c18e43518e9e0dba030c54f0e9e018215dc46113fd0006564800084df2c8c27941cd8cb632742e48c348003000402140378f7619b43d74001806e051427780370002073456985e506a1073625686650c8604241bd81cd186a17142c941cd82ee05cc08484ad0cca073464e839904de0dfa0e6c17702e604242568643165a0e8432d8ad50576172c2e483fb039a29d41e685dc857705cc0a2888f0576166a000c371006e000423b8457159211dc64a8c9d028a13bc25686650bf611fc03186430212187c1a28463163e0dfa232c66b0f2d118e34c8b108003000401b83c7828a13ba162c09f0aee0be2000c03706e2265c24f84b100020b1461a83c702e605dc21783730aee0ef2162c001006e0dc44cb817302ee10bc1de8ac905890ef64ff8a3b135a273c1de8a24858b00dc0b9817706e2156c00084b1093e265c0628239058a118c2bb8372800300dc0b9846515920002232c57f08c1000601b84b109f232540bb8173021212b424f8371132e031426d85750c86187c64e83450c860be4317846306fe1194302800089f300dc2568371132e156c345817309b601042864371806e05141b884ee86eb21d404fc375013d0dc655a8037095a05dc0b9849f06e20e843218b2d08ee187c332865b15aa172c2e483fb079a17740e683730aee28ec4d689cf16e2295a1b9c42f05f2278446e862f00520dca1b8c03702e62cb423b860506e1118630289e2856b245c15a8189030e240a184c2ab09b60b1616283090ff5107e20f87c10f7e1eda20fc5230f72148c28c87ba84fb09f430286d513fd0ee64948961138226640978b6c84ff27841368278806f2b2401b426993c2062c4ff4037806e09a464a8875150a107c64e8643186205ec13f86430fea1c0a1bac60506e909fe5bb8bf104fe091423041e183c2271a199c5e306660c12009cc030282004a134c037150a2f7c61d82690a9e0b42134cac9006e107c61d847704d218bc13d817b16fa13e41dc85e3077a148438145e384720c1227cc68b09b7181415543b993c227fc4f583b90a4109a601b841f187611dc17c89c702f62df413484db03120c1226dc9290c062502134cb7d08ee1a2c13d830904d1107e20f83a309b60eac0bd44db883e00dc1d081d108570504277441f806e30ea1bac6011481027e51d860314c500de01b809f06a31d3c1654333858a0c2430287fa861306240c3860512090b16302826c855726dc134c2690312061c48040c5818a1eec28a87b884d324540cc8986813f1bb401b809f16ee30cc0bd409f8dda09a401b827b192a327422382ab02f6235c18486a7066618144b889ff139e24f433a812f058a027a199ca3b0afe278a184cc9506121d3c0c5c0770a26062a184c17b11ae15cc1a842ab800a190c564817518620dfc06a8709068a2e5c15582b3057b238c4cd89c3125610ac5dc42ab8ae60aac47080fd08561a7449442bb81922b6213ec99b0ff2270a13cc675057509d602d850c84db262c48c8199137509a6376855b0c9e00dc00284db0b921d4c32d8203868a0dfa01bc6ed09d600dc13a8ad102f507860c389b0806f1bb413c80370bf60df41ba800509d6190c27c817b04f6023c13f826d0ba2107c15283330a9618cc5f5831e806f325464e85fb06fa0dd412c849f0c8605d4618805b015e0354063827b0e9e0c2401b827d0bfe187c134848f092218bc18689c71602168c10d8467146e07841ee82bd04061b5c34a8bef0c0623c21eec66b0c6a201a184c27b00b6325464e85fb0c8600dc5cb82690c5e1be44e38605085619b440342698c3e1244319831f07ba16240fa82690e7100de02d8a9f06120b8c1708633146e162c2338037110509e600286ed09d6190c2ad848d0972136c5cb827915a2153a13cc5c90cb60df41ba85e309f205ec13c862f0e2b0a9459245e382ea178c184858b0c6509be1378b1e8e070c14353c6a712262d4c4de470183320c12376c3a10dd91bde2bb8a3a8ddb1bb4002865b0b822b4c5aa837e8ddb1bdc1d0865b0b96170427586ed111e019c19885af0c651be633584ba8ddb0df42758175054a1bb237bc37d191600140ee84f88bbb223c2ee46ed80ce2b645668285046e18ca17cc71505f11b6e04084668347263c0d1891c8dab273c0c389ac8b1f147c288886285571f3c28a8076801304ac00441c18382303a0fbc76305ae07dc354409980e602620e9c25705c2074a147c41d18ad048e14782ab024628ca1f9ca930a1d0e0e5018c2f0ab90a3e165880907e6) (ReplayFast.packedGroup 6 0x195c317849f0c52079c2e780050b120dfc33a82b3024609b43aa868d1045079e1a785d10bbe11fc06a827a83bb327432d854d08ee0f7c0c541d380fa00042ac81c908ee196c04ec5df01390556000807d02aa317c0e984750d56060a0e9caad030505560aa809300020d24002817f95920dfa0aac15500fa00043218c9d0cb6140c2a6861f08ee11f40c582e100b60f6457f415580fa18cc00086430ab2072423b847d15aa196c02d8c7101e205fc1708155070505fe546818a8127000403e8081000201f40bf86430ab632742fd8395012505fe2ac81c908ee196c2f3809d8b920f7c25b40938bc2173a040c5030a9a12e41ef847680fb02040498a850002027404c827d00fa190c078805d00e618bc60d817f03ce140c30f82e107b5027613e8081000201f4321809309de30ec5ef805d0c5e306c0e9865702de025c0f385030a9a14140af861f04d60c1c189809d16ba09dc130409d969a169c58f8c3d0b4a027441d83b103ba0d741dd41e78c8603c4039839502c5074e3218ad5193a196c281854d0a0a17042e585fd0c3e0fec54d816f0506162c0f383cd15fd024e321800100fa020413e825b02de195c049816700e618bc60d80f1045a058c17e854d0a0a1d4c18984b90cc2169455b86750b4e161c12985d106da09340e9422d8002020413e825b02de194404984eb02ce1c241a6805f0ea609d4128826905661bda0c4c62f0311024e03e8001010205bc5a684eb0c5e024c38a409d845a117c40f881d1032027440d427d80fa18bc0008c1b039205fa0f6c2a50ab9020604081e103d909462b9857f057507b603e80810a9a169c56485ad04a1077633581ec81ff1f243f387db0ed21f52040c081193a156c2fd807d0002190c0ee8c3b04f616b407880ff04cd077603e827d04b6195c000864303ba09ec00285030972060c0408ac918aa161c1bf890b048e0a9457f427d83ba01f4000864301e2096c13d8657010203fc2d6826684f70d240c1427582962ada136c95d145219c4506822318d204c414041dd80fa16b40ee40758c9601d20eec74f03b9099e133855a83bb0004321825b0cae020414481dd0ab60e54133c40d0b9e0fe459541dd8c8603c43a986ab00b605740ee425b80fa080e31780010313306c0bfcad5174e0dba040c00103922b541d1807d0c5e306c0408bdf0639020600081c90cb61704569807d0b9606cc0e3862f18362b541d184eb02ae020411d831c8103036400286bb06fe0624142407d802200040bf808102de01f43218203072a0bf404642578c860232040c08100fa060a040c63304ae05fc0008643069203c404085031845020631986570ab603fc040840d08ce0c342d142578022080e000817f193a196c32180f10ea61704569815d054a0776170836c82ff07741d1807d02fe025c16582c482ff077400081c902fd077600081dd0392196c2e083a30aa201f412b8bdf1536080a12bc3a309d6017c16241dd8002072432d85c1074615440ee8bdf150a0b3c101cad306e9077631980010392196c2e585c1038e01f45698157000a060c000837f03ba096c5d941dd81b20a94566417f973e196a03ec00100fa05fc00081b302d2195c321863318660234247850310260c342d186db0ab501f6000807d02ff2a14355407d800206cc32d85cb0b82190c3198b7b02d200140b3828700cb17045fe82ee802701942d8823714f50006000817f17be2a140098c1908fa13bc61d8b2d192a11740a281dd08722b4c5f2809705a20c1403e82ab0d4e0ad43f784a7057e07ae42c851510a907760bf84ef028a30ec0bd414b88362ca2009c74f02fe2a145ef82cf029630c40008a7703ba0eac00941dd829605fc5428c3103ba00020f0c5df166d052e0bf83a117be2b54277814102960dba0eec43f0cca05ea0bfc00102fe06e20e6c2eb12b60ba44aa417f82fe00043a88c9d039a025404b8091000a156c2fd8a770c861b9c0ee81e102fa12b4179861f03d60d2c3a7825683c30dfc1a382f283bb07340ee874f07550776000875102fe156c0e680950dce13ac20b85fb14ee119c13d804715b20dc20e6c00500021d440bf855b082e29dc3218c9d039a12c40e8c5df0885073620b817b030230c423a8b13040611ca0dec5e7050d06e653b804282ff15640008005037205fc23e81bd096224dc55941bd8ab2000400281b902fe11f40be88650b922ada0bfc09503ba05fa0dcc559037211f40de84b102ee10fa0deca77039a06f41cd817b012e0dfa0e6c6430cb617042e48b9f087a329c0ba8b9707b2223c2a541b9812a07740bd84b11566062e2e08ca8831308dc16141238cd620e2047c26d011e06243bb408f9222061c482401380260dc2008cae109dd000600883c7002230ec000817c811b308c319401180220004328804280230044046827b186a109c2a684eb00021944047817f16fa048c02f8267134d048e23b8370811f0234008848d04ea30c2046c01109d60004328808d011e05fc0be899711ae048c13e8304811f0234008855b088e073427580010a7a19446198c3101aa03340c0827b0962023c4e789ad0e0224f2047c6050579023600884eb00021944046817f02fa023c091c74f00bd023e4cb88d7018a0c240f08b87011e08b43358074811f1be41dd8605076a0ebc4ec408d800200440e684eb0a7a19440628c331862)))) (q (q (q (ReplayFast.packedGroup 6 0x63614a84548317084c5ed40ed86461d12032c3e500c902d61ef8ac0801302d400440d987f2220c1e44043808603b2062c0c50a3e03620c4cb2317790316062888482ef217c41a8365103905b60bb816d06c20dac3d0417b91be168a038c07117e2083401341778f461ecc1b287a881fb03f40d189f482e704a40ec415d891a12d20adc15b02b905b63d6835d0f4d05860b082d882bb05740b685670ad229720aeca05141215944ff415b82ba056a0b7c247004d05b6530857b14c905862b985770ade27f20adc15b0ada281a0aec55f0ac615844fe415b8ae215d452f414b882a193413940ff8b1e07aa07ec0fd0322063c49d40fd9352065448440fb828a12c427a40ed866e19a443640e5873e2a3a06cc5111111031628a888081530e3c1fb409f95021e1a04ec3bf07fa0faa04cc6750759020e0a78082812714fc652408f84322e02046c53f0c71021610c8c6e810308ac10a40758bc2056a032c5ef07ad018629685bc80bf249c3c589010322245202ec30b1959016e2e185cd088500de5648042803b2b242be4019855a0a9c21a400597ba30d2000c00114ce001200bc0cb0e8d004e3aa8816802300444284005800a200400080050026005c561814500bd005e000800500ea004c00b89971586017432c85c115a60214258818b17360c140f38334802f05145684013800a00040098075132e19642e081770ca605c40548ba9060a05ac1844013800a01d44cb8001162a0fec009801700320f1c00240198cb2172c2e0816d050e1974561807d15a612c40c580650039005e00283c7000219642e4850b00261704569800500ea265c58a83fb093e12c40c58477085e005c02d82dd06e5005e23b80c50d160ef2009cc3b000219642e585c10c8600140b98287096212b430f81dd000a12b400082570cb90046421835d1055001600281410002190c040865c800b02340008b15000a004c0494005802e02340028037002201d40008a67019e000458a808508f62eac00c8073013209c45d9401780ea0234002806102de194400b4061802200dc030808d80020014561803716ba017a01bc0050002299c5d4800114ce00140548011011a00dc3028334811b000403a86590b822b4c182401180ea00140668c30800b00140dc8010810b08e455589b8802300440028350802300141378001162a00440028bab0589004658d80058002197400880048107121427e40118c860504040400580220cbc008800500022c545ef81f6810303b43f8407d838a2c0a032c2b3006d00460008a67000a018c0084037806e067a008c0010cb22e7c0084063950a11f2008c00100222b0c002805d96ba13ba01bc3c30876267200ec4770d1611942ea401180ba000432c8011003a19740e0862f000a17242e585c1162a299c1fd838115862b4c0c1834906fe0a1411b81f500ea2c0c354861d0a0e11dc43a82bb006e079c3634011800a004201bc41f00c600dc52d8a61089a24f201bc46f006d018e3da879b0f4a1eac3de85d70ed10176002800115860174542806316ba2b62031c01d0002299c23b8005150a2c541fd8ac309de05040ea80ab06121a2c184842f02f20ccc1be827f04f228f451c83b9089a24a200ec005187500660d0808f0c020632002c00114ce196404e8005003a000432c85c1003219740e0807515a62b0c533864301e217240c18477160617e424f834906fe2af40b1825900d20c140f383250d9202041c980850655007600086590b92006403a8abd02d217045698ac314ce13ac24f85cb162a18a432184e118622b44031828700fa00740ff82b3010618bc032408384da07341b4846880fb0004517405b8d161814160898c803313ac000865d00fa12e424887f1091e2a7c32c85c115a6006453384770b92172c03a817b186230cc069805b0106009c04688ff0c5e027c4e3867507b9023632c85c115a6299c23b8ac306ae0c1415980fd0ae60a8a03ec005000219643218b970956170456985cb0cba01d40bd81811862034c1a2837f050a162c046407583aa0006000807d02d601f40a284ef000201f403a84b10316196c0e4814b03a101d603e8801000201f40b58075078e01f203ac00100fa039432184ad00ea187c06c85fb0a9a196c1a6839c81b3000403a81c70e9e2c0a03ac07d0212074c03e84b10312190c256861f03ba171400081ed069a16bc2d686570392039403a8ac705a2099c02d854d02ba0fec170855c80eb01f4000814502ca07b432184ad0c3e0d3418981d3096206240ee85890b8e2b2426f816d0b5a195c0e483810c5e169c60d82b10cea036423b854d01fe0acc18280fb03f605840c7899b00ea265207fc0ff0fd61f9a0fdc9e300ea276a06cc64304ce03642a68253164907b610181d283bb16bc2c982f71621074e03e86330c8612c425681fa831301f400081d303ba06220f3c6750df1077632b8001039201f425684b101ca190c2d68ac90c3e178458f834d18c207d40b1854d0a0a0fec0f641898312074e2588bd6839b07343384093952213b2040c8d5031e232a03ecac900860004040807d175215345d485fb0cb62cb432188d708720bcc1a785ce810301f40408a8508fa17ec2a68b2d08fe0004321809302ab177c2e740938cb60d2462d86ba810301f4000808100fa024c0aa800103a607742ad845715921d3c2d78c7d0c86) (ReplayFast.packedGroup 6 0x2e3445782290253081c093c8a9062e187a08ec49f0096227400788950dae1b7c35286cd0d1e1c1402988b509562e34457800d114e162c46080e7104a04565c588a281cf160c2c084bd09a622dc20183ea80ab086c10f88ab00162302029c58307aa028c2148c5d1171012e44a85850b06160402580e7114a22f4029803300aa05c424f84b11152225c45a820708621b5c34783d48097012c4578141112a085c10e82231152229c02a897b00ce12b42668a8481cf012c45780e3001e22542c285830b02014c019849f095a12c418a88b511660e9c02a88a9040e1b5c344868f0d8a045c56e8051116e07640c2844480ab0c5c53a4053828222545c88109009b1334277404b912a0934187830b0622048453a8bdb0459003e44a85850b02014c00788a5025e04dc09a8129113a22ec45788a106160c4453a88a9170601262c2804a801f013402985850b02003c45d8133025a04e444e88a1115e0594071830b0622228c45482070dae1a54024404b85ce0bec0984049912a05c445e889700da021c60f8429116a12bc58b8142801f012c02480530b0a160c2c080551142049c44e800f1152081c36b8165036d003e08e8055114204ac4578127113a01340258049112a16142c1830d045e22cc0b28171117a228c44b819b01c201b433b800f0d261ad435e8bef183e021c08a815104b222d4214851b097a145c12984b1078a1f040738c3f03b9047602a88a1025622bc08e88a9045e068208ec127113a012c02480530b0a160c2c082070dae1b6434f811d113206bc0dbc8a301c2195403681b182e2225a08ec127113a0474037817b82ca228a098c1f3114d04760c2804d009601242c28583182e195445980e10362228a02ac04d00a616142c08055030a06b40db81b5114622cc44c806f023a22a4103883f182d047602a8121112a0c4418b88af0262227453a8b3518750156025804900a616142c18581023a226402a80db01d6038c451889d00de04c432a88af0dae0c44092c2071151015602a8053112a16142c185811546111425e84cd116e2e441f587190da2081c092411d80aa014c44a85830b02031c08e8aa3088a12f426688b717220fac38c86d104d604964548311062e22bc53a81311139047602a8053024a16142c185810046006c08f811d01c6029c146889d088e04c445783111152081436f870507d222dc124817a84d716142c0820684d3128c5c940278936009a133c38f082a14fc0a78a950c221824307861314f9098631e8a988497003c5f94123824619d45a74123824620da0e3c533038d040e276815a80e3040c038401f8206007a0b7c10302dd082e0818ae8816b040c05a4005820600120f4c10310f1076e0818a8a8017040c00541b9820621ba0d0c10303b506260818aea81ef040c07b40f3820603ca080c103020105de0818aec82db040c5bc415d82060b32013c103004d019e033810382061e243378ac90f21040e56482a48063105c018407185b6187a018c5e70ba1007e2f385d1049606e2008c1a100260d6c03a878d002200c42be40118afa004421081a100ea1e3400986450a9a17ec038801f0206143a038c1a100ea09840088cb110b2099c0ae887702ee138c000854d164605645ad816d031201c4561801682bb00442be887703420984008857d196210842a6807510b217ec13382690f1a004c322817704d614c40b6815903d2007c081c49b02de3082008c1a104c2099c134807508ee15f40088549000205dc08188590a42138c52e41038f1a0574081875302ba05840b282e1000900462be81a100ea004442c8abd0b921962008c47703420044130826704d201d4426851d041629840bb853301d205b2135c001161205da03ac1a104c219d41334031806217ec03a426989760d7431b426790660d7443642618342072c42241a18cde06841b2883703420d9409141a1904619ac41981a110410636121818c80632c745cd803083bf1bfc598418182fa060406681de84b7139c000418b873e062a12bc40b02721a1a129c2fb17a907162668b9082a704a45ba407980f2116c56d859d08462c340e28153055e0fc2128c4591619093602e8996849308f421642478d4e0d24408423997220b5c5f1422d821213b2115c14f0a7e1054535421595ea309a109c0dd094e03e2106cb670ec50636313818c8407090c1c781a90d0a2aa20d5ca83029e0e1419e873080c3145403040938a7e10542f9809b16a2090c1c7814f05ca023437d86fd0ed602fc37187210d86122414d80930b2e06ac10d83ff0252247a0ffc2d716822bcc27741fb84820b541b18b3a831b0f942c0863f090e10543ad84330c2e1c740c685b283ef20fc3c3416f849605ba0e3c09b127d06861b0836b1029067e04d86e30e42165c302829880ef068403b81c7033d07d61218b430c261c6a032c62700c9065e0658ace808f047c023401f803e0094212876480e301c448d81970326241a038c943140d0106020807080eb191403a400d844600320f6c3670675004e00987550fba1f620f5c23705fd079e13c87950f6107765508b0503fe00941f041d3844a088450841d1849207362cf8396808f13740238aa6839309740f841c785721fca0e0c5ad0b1906e6123849681db187424083e50c4e1cac54e80ec8347105427d84c70e6e15e45e241a180ee21820cfc0771019)) (q (ReplayFast.packedGroup 6 0x103c45c88c102ee08f4455804f04ba225a025c5850b0200344548207007e00cc36f870d0da222740158039116a04fc01e80031176003c34380af03d2230431585aa806700e445a803f0616003445488950b0a160407184af00662eb417388a704322e1201cc03f061e22cc09f800d1152000c45d85850b0616042038039113a038c0258219043e086c45388c111562eb424f81170e221b4410482950142226201cc0031176101c01f830f11660034454800f0b0a160425280390e221c1c36886ad040e082410d828d052a22ac44c80c90c8e045201fc00d1152000c45d85850b0222bc10e82070dae1a3c029889d007e22d42038038807f22bc00688a9043a16142c082070dae1b34029889d00ba229c00188bb0dbe1c3401f80e680bb161417681f280a7000c45d88af0b0a160400688a9043a081c36f870d007e230436b8695027622f42b888a502ca05c445188970052014c11d823711561fa445340538b0a160400688a9043a081c368803d000622ec0338ae3015e095c45c404d8b161aca025c5850b02003445482070dae1a3c00188bb0b0600662038117094222f2006c003117622542c1858106220c5c4578019093e003425788b5080e045c388870b0dba1bd401f88c10c3e122c4f488bd116e0fac25f88bf0b3201062b888a4801b006418c88b3062222bc18b80031176003c44e80410dd61d2c00688b5007e2304118858b114e0bb43e8875f074e22ac452813d01a6019a01fc5810c5a08a420785aa801b000c188831700322d1c0208717113a00ac24f88af117622542c285830b020f3c20381170e221c2c38386910d5a003445381e505ea187c57b848d02ba27a403488b7007e0fac1f48677097e111c06f88bf1146070c2ad4041913a127c45788950d4a1b3400688a703ca187c0ae848b113a22ec45e83d111462094039818280330c644598311115e000c45d800f0b020064460862d0452103c2d5870d0de60ca41d383a5114a22ac09e80d3008900e62c184a5022d006618b88950c3e0c5c44a8039014a0104455801904620c644598311115e000c45d800f007e100402688b90186012c45a858b0d66229c019802d113a0bb45ec404d800622ec200803f001e2b8c45280bf009622d458b858b085210dc453808b112d00e602088ab003208c418c88b3062222bc00188bb001e160c2c084bd09ae22dc01f840107d61c6437a86f10ebe0b9c019889d005600e463988a515c622e2020c05d023e048408d81771172013426b8495116e014c05b80bd1132010444b404d862e013202ec317112a017402980a593d222da02ec89500ba22e406080b7114a22640da875c80bb02bc1188ae317d6229408c80b90166225c44c829f17e1014e00188bb080200fc00c8311115e003c2c2804b116a162c35988a7006600b444e867f05da097a025c0031176100401f800f0b0616040178bfb00b21bbc382870707d6045c27284a5064e22741738032803308c418888af062e000c45d889501b2088c11280ef114e22ac0f282a100a6012c2da813b0031014e00188bb09aa046c45f81770aca22e2025c26501ee0f2a00cc17700ce001e45c80d30af62292001c1410096000c003801911520c444578b4701b208a41118225099a230445388ab17d62f540f2858b09e20b1c2c481c10e7100660038003112a087400c805d115d006610e821f115e30fc4604007800e000c2154007803216142c080071152081c36f87050096160c25e84d10242134c45f88b707ce0fb445c8447089a22645be819702f100662c28581000e22a410386df0e0a160c00c84bd09a2134c45f88b707ce0fb445c8447089a30a444c40198b0a160400388a9040e1b5c352803d0006012c44e802b028222542c188251146037c32a806900de01b444c8897018e06d40528c7f117a04b401182e3094e22d41f084f1063600643a1404d912a187a003c3170006225430f81410099000e025889d112a127c02988a5000612ac5c68315117a22bc45980d9074e287c17688a7000e04ac073c58b1181001e36b86a5183a228c60d8563117d000e02988a5093e012c44e81410b0a160445a80030622001c45480e7040e1b5c352868f18f22b7406d8445116d000e45788b50006036402988a5093e22542c28581062a22cc1d381290282003c36b86890d1e1ba456e8329116e18a414540d9912a0874093400380a622940a080ef099a31fc45e8007115e000c10b82251156076c2ba88b8800713340778c7f000e123c30e8053114a127c025889d00560504007858301b2045c34787070d5a307463c88a3000606fc33f80b3113103662c2840508120ff445c88c1116e05dc06c8c471156167c44c88a919660a4457388a2800f061402988a5093e012c44e81410b0a160c2c0830f062222cc45480e7040e1b5c36c86a50d1e1a7c60e8c79022e228c0038051037e305c44c40e7842e086c45581db0afe22e2029c49f0096227400788950b0a039c460800b115603ac3838053116a12ac2c58b8d062a229c0e988af11660bb40f986cf0ebd03ae07388c1093e012c44e88950d5a1b4c09688a3104a133407588b50b162e34453800d115d03ae07581ad088a22dc41284bd0b06160402983fd1815039e08e849f0096227409588b500a61c2c38386ad025a1bd445180e7104904b60078b8a825722542c285810956) (ReplayFast.packedGroup 6 0x2444b843701a2013c3fe8067114e008c6098c8104b20d4c0f886cb00a5002600388b5005a12c40a280250006228400780091156035c0ed8045046600f445488a70dae1b4436686b717fe13bc17384bd0226042a004c00b00a2001c45a802d096200a401282b70012230420188b7078230f445e84cf085222fc01786930066158c452402f804a001c45a8087189601b444c80791145002601c802d028a161401786a10012019c02982370dae229c36681c8805f002c0288039000e22d401684b10052009400188a1007616142c186d10d22014c06a80cb114a2264006806b005e1b14004869f0cf2036c6408049115e0edc0b94009805a00e401280d5114a002445b800d0196226400388b5112a30b43c3844d05260a4445f88b31152199426583130c3d00be0128007116a00e401686d100a6032c44c806b0d2212c40148003114200ec2c285830cee036c64080490099002e01c802d0052001c45a80250006228401d800f0b06160400586f50d1200f445580bb0d0e1b7401788c100a603544528009116e012c1f5402f80721604017403d805a0514012858101ae076c02282330079002e01c802d0052001c45a8003114200ec00785810e9219f405c80bb114a22ac00580fb118218a42d54039800e22d40168145004a085c0ed88ab044e0884460858b114d00b645d88bd008200b444b817b005600a40128003114200ec2c2858301c201b432a86b1022206740cc88bf18562262016c8bd0ae205c4452402b897a009400388b5000601544504029804a001c45a802b005a00a444e88a7112e05c4452804f007222ea02ac4c1098622fc12888b6809f03440a284b103f2019a025c4bd0cc900fe00188a10076003c2c280e10056160c125806f113203e435186f500d216044df8b89030a22fc5ab8c45006b111c1f688b6804b22e42b988bc803316142c1888c800f009445d8583000e0062012c0070b0600fc45c804f114a00941e9842918b9009601f88b9009e22940a480d500ce085c012889d08120ff402588c1116e1b5c10580350d9a22bc02e88a6809f00fc45c804f001b000c00688a0809f009444e80031142224c45e403f804a227400385830146129c45e402f8c0616a2012c583000e00944608409005d00960038583004a00be1e981170a3a22f2012c1450b0a015c20283fd117222dc0bb88ab0012229402580d50dae00d436688a703e209740d8400980062284004800d830e063c0c988a3113231ac45f4009801222640658a87001900260a281771156000c450802503722fac4578009115100962c2858101a2225c01288a9052207dc102402581a2225c00188a1001e009422c800c804b167c63683fb004a12f40e6828d013e043a003c02f00062284388870b0da21a6c00388a5007e015c203840508120ff445d88b9118222dc02788ab00aa227402980cb01a2226444b818f0f0e30b41468291088e074445440558d5e000c450803b0b0a160c06e80850cee06140c7806908462262029c5850b0205145f58124809f00fc20488c1080a22e420388bb0e0e1ab400188a1001e05dc0a2889d042622f201fc007114a1c2c3578707005e000c45080550112227401f805300e500fe044889d005e1c1c01f88bb0006228401d800f00b2085c02788ab044a089c11088af1182229c31782fb17cd013e00188a10076003c383802f00b2085c01f88bb011222740a28007114a015438586af0dea160c2c081db1172013c44c80c9085a22dc22483e9117e111c5b5807382a6228a027c03f1176022444e81450e1e1a5c38586f5005e01cc45b804f019e2ac444b40738b0616040394089805e1c1c00388a500aa1c2c357808580062fdc450407388960fa202ac003114200ec0078187031e064445188991166199c45580bf00b2089410d88af061a22a2029c0b902d6225a01fc007114a00e62b888bc800f1c2c0178039000e22ec25280331139001e38886d100961c3c34b87070e1600bc00188a10076003c2c28583007e22e400380af01a6031c06680591156226444b8055044a0884044806b115222bc45382590cee094c06e889c800f00fc45c81490e221b44025870b0dea00bc00188a1009e22dc22488bf000e30c2027c7070e22000c450803b001e1604216821700b2030c4558045046622a40f188a6807f052438886d1009600e424f870b0dea1b742c080d500ce13d461d82170c5212f42d5809d118200fc45b404b8b02101c202840907fa22ec45c88c1116e052406a803f97d600d401ec8a9011e229a01cc7070d5a000c45080391726227201cc70b005e00ce00188a1007616142c1817102ca225c451806d01c219da003c003114200ec2c28583036606ec451889901c2001a006c56b117d001e03786768007000c45d800d115200fc09f8039116a00cc10b821f04362304455816d02ee001a019c033113a00ac01f813f001a22a401e80031176003c2c285830b02081c36f86890da21c140258235009e22ac02988b908162ec43438897015e030405b842d114a226445b81b516fa111c1f4405381ae1e3a027c03f009608d42c28581001a22a410386890d8a00cc44e802b061e22cc01e80031176003c63988b915c61e3c45280d101960ea444b8899032a0952025c5850b02003445482070dae1b3401c88b5007e04fc00188bb114e021412c804b0816))) (q (q (ReplayFast.packedGroup 6 0x214024860d05a603d201ac0550be201ac2a1862500ae0e3431d877114f21dcc3718c07013608fc04287d300920b5c15b80f280672cb403740158ce61404005ca6f0182002c33580b48017002432d85fb002a002c036867501650056034867500e5002e56a80150c4e29bc05d80c10672002432d85fb0bd219741f280330ae615fc238800b0162015c2a8809d015e026c1fd89f316d224e2019cad5002a0f940608a6f0176090c19c865b0bd219742928643006600d42a880af071e026c22980bd0e3e1c743928011153a29e434187610e9a2cbc3018084806b014433a805280670f9401a4015810219d40274009802a02ac32e855714de00cc004807b015d00260198015192e196c2fd8a6f016e009402b81d7001100ce537865d0cb617ec2ab8c97014600cc33586750111030600a80aa80670e3c01940bb81760222019c6750cd60224039803300a102fe1338088802b29bc00a40bd951e2d040e28214814b029402a40bb8cea02da05cc05900ae0e2c03040b79666018205ac66f004a200a059c85d0cde01aa057c0a300dd01c6100801680bf077c3ac403f8e9e00561ca82df0c86005432e80b309aa187a00ac3950cba0e5416f8841059602cc00a8c090a9201c44098b5506b605a401f805f00ef028c057403f83ce023c03b8515007d02ce1ca8b550cb6055c0af8c9a80e301c4581835881632034012805280f700943ce4071849e01ea013c645004e01c2004cac9001102be564886a81572b2409140119592004203acac900e9010e564804281532b2406240139592004a053cac901fd029656481ca81472b2418240a195922b5a04fcac90a55027656482c881272b245a5408f95921f3a046cac90fcd022e564884c81132b244024087959221f2042cac910650206564886880f32b2441c407395922142037cac90f8901b6564885e80d72b244434069959221fa030cac9101d0176564887280b32b244484057959221b202acac91089014e564888880a32b24431404f9592222a026cac91045012e564887a80932b243fb404795922212022cac910b101060be8147030100fe12380fc807b15cc2bc8a5480770d7c1208ac480730e0453740318bf600c2016c3ef02dd00ae2978c10804b19ac33786490afa0094410862105aa0d940158861015221ac59683a103aa2acc650884f15aa14942f4885d031a219a015c66f0cd6009441082d50c4219242be8243184a3254015884f071e17cc299809b16921bec3908989109600b435f81ed0b6e1f9439e8450805b19bc335838f16921bec39089891096106c299851f0aee215c5df8202804b1904324857d0cd219ac337828d17820b5c1978b41004a309464a84a900761234015803910ae13bc5428c3b063e147c0a280ab0606020463b86a6804b19bc33586690c9215f401e8bc90b4e1e14430802514ce2c540ea884f10ce00ac1078092804b19bc33588610a2a19a45a0832f05ae19242be8bc1099600b43f2802510d60e8455981cf03fe170404084ab0b2500b633486490afa2f2416b803f06f22d64082802c807f2d045e084cb065e2a142568379168d00f61ad8367167e07f43f240058ea60b8c1708004807719142548215151d00e6187821515e20c5201ac627001615bc5b1403380661bec39b822a8067090c0cf402f818e13241f9402d80ce06e40f5402b95921ecc33587b0805317ac130402189061d5c1f284e313ed006e00d8021008d009612083670a5a053c305806106821a04306876d0bb5008e58c8006803f106c05a84eb15c9006639b873b159607d200bc3f50b49003e208863f048626242f985be801b186400f400b8a52068a004c889108a023443f40078bbe0f7c5e98a91082e110c55f80d10b62019c275810680070094004889d000e22ec015800b001a229445e84a30006225c0b3803f1145000e00388bb0012227445e84a3004a002c00688a501aa005c015800311420374014803b001e16142c1858104d2092c351806900d61bd444c8423006a029a00bc1850017000c4508009113a037400388bb0056044435880031142002444e86a5000e22ec13488bc800f001c00c889918520092003c025003222640658007116e002c44b80031142002444e80dd005200ec2c285830b02111c22e88bf098a0fb438b87190e0a195436886b900da1cfc2fb88a3030a069c45280171166052414682a900ce32344544019800e22dc005889700062284004889d01ba00a4012803b0b0a160c2c080b100d619ec32a86d10e2e00b4223801900460fa400688c100ae2294103814901aa2fac454402d8b06161400188a10012227406e80290076002c44b806b0caa1ac45fb8025000622840148009113a037400588970076160c2c2806b0cf21a5c00688a5021a1d02003c00b112e000c4508009113a03740148025000e22d401d85850b060f0426788bf005a0fd425e802f113201ac0d28ade805f00cc00388b50782002c44b8025099e22fc01683f5097a22f400188a1019611e4214802f030a06740cb88a28067002c44b8025000e22d41e084cf117e00b405c8aad114900be004889d0006228439f86b10ac61a544528c390992228a016c0031142002444e80dd0052009401d844708b62264058806b034a0062011c5830b02100c1f4400b804a001c5f288b48013001c45a80250b0a00b40a284b10072) (ReplayFast.packedGroup 6 0x560058003007e01e416a8011008a188c003805100e617ac20a852914e611c439b8721089e0f8c0098557178d004e003805100e614a42f58471082a00440228a730e6e1c8422783e30e762b2c38980a7007e003c04b848500f201dc00a814f0112091401c80830eb20d0c1ad85b9037a0adc30385a70b2a1684040400b800600fc03c82d5002201140038051001e190c053802700162cb459e80770112053c6488b42801701cc036803f00f20b5400880450c46001c31f80370056002c0408b150742156a001c011008a0b9c0038051007e01e4046817f00261764120800303f601dc596802900e5005e173803f002605fc0018079011a09042ec8011008a001c02881fb00ee2e84596808900e617b41304011807e003c01b825b096601b40038051002e01cc29b8010802f00fc01b8023001d004601f800700a2003c01b8073002e11c420a806516320202003c03f001e001c02280110e9e0222008c037192a01cc0058381007e003c649807718a601b4298800100f218fc1218b41009a004431182d5157200ac37d80330101005e2d3809300ba00fc548800f803a029400c803b0062005c017802500ee000400f85d7073e022464a847700e6026c007889b118602b403e8035084e30d200cc03b004a01dc018801f0bae01041cf808900a200f403c85ed00310106018803b193900f6036873300a100ee1d08016806b01b42718044804f149c294852d004e021a018c03113ba21dc23b80310a92124c64c802f194201dc33a80ad00e6071c044403190ee007c2eb8675194201dc3a7807900e602fc028401f803e009404540218042002a017c03118a60014000846b006200bc0b0817503c100be0028035005e140c2a8800108d600c401f8161007a1874008803b02e2078201dc041060100d6002800108d600c401f8b1d14fe00d40b4803d1782004a01ac005000211ac0b0402f806211ac20d8c75007600bc0b38034807700140008c750c6200ec0b3815a8077106c2208587087d00d65cf86588063325401840338bea2c3a018c099000900be55e8102804f2cb403b40258cea0012003ca71000d008600e83a100ed007e3358004802f002c01b401580a201cc3cf80448013190c0184007803e2c2a002c01d000a19a40058007072a02aa003c01d000a00943a780b6800b0014003848b004e177c53d8a9107be12cc11b84e900ce0254221805b083a10640c44007800e014c00a8055004201bc0a780090702005c02380a916721cec02b8acb00762f0c3398049010a14041bc81fd167d009e0048381004201bc0038053002a01540258b3100ae104c28984ff010a0014340837700b2190c57d402180120e8400e4009800a002400e4017800e014c00b806f013e14a402c8b2d00d1005e0038053000a14fc2a0802100b1001e0138059002e001c03780050a660082013c017000e14d40374017803a001400b802190ee01a200bc0050a92124c00b8bcb0095005e2238057000e01bc0eb80050a92124c214846d08ee2804017893f01362b0c030400781d20016002802100a6001c0ac806e800f00840298017000e01ac2a38c9500b1008600b800700d614e429d803300b1005e00a8055000e00140a6805700d6005c029809300b2190c59685fb00de0e14010808516be1bf43408bcd0826055402540218086024c02c8bc1002a001400b8007165a103432180f1093a04242fd85cf0ba6058c037805300aa015c5ac876306b60de40f781ab00921b841208263056e023c1cf807e802f007464a8006802b00fc00e4007800a053402b806b00d2001c00a80590c4a150c00b8053090e052c1c680b9072201ba00bc00702be001200ac00700ae0e5400a400780d200140a6805700d60154003801700a614dc20a8bcd0e6a1cec3408acb0eea008402c8027010a301c1d18060804f0e840358bc101da0282010c6250be20e1c31d401782b20012003c00700c21d3c00e400780ae0154037838500d201ac2a28005029a00d404d85f3048601645e7805303ae06a419f86c100ea1b8c5e08027053612642fa8070800b024c02c800700a6005c0278063010a017c0348021000a011a010c06b07ca14bc31380570906138c3118021152e012c394803f192601542dd806e80c7005c00380530126016464a802780d62f04246804709c6120402780690a5e1cb42d38bc90085005e021800700a600140498059000e014c64a802700d2021402b809300b2001c02985f50cbe01bc3a78b5500c2027402a8243180e026c2f986fb0dc61c8414d89890402012c00b849914fd009e02b809300b2001c02985f50cbe01bc5e0818b14da1264030809d00aa090c02f8069002e026c2f9820104220a6c01386e50e46262402580911682018c147405f812601640038c9500a5001e049805900ae01ac27b85270086002c3a78b550742018402a806f029e001c02380a916721cec5658b51180e0d6c042832d09de2d02003c09300b2010c005838107422d5402a800700be0214197861480bf010c049805900160e041d08b5500aa001c037874f00c2090c16a805f1632012a003c06b090e01bc02b874f00c20e2403482430c8601ec10a80a3010a0b5402f80070095028e3a782d717822d04197831f095a083203dc14f00d6149c24384f700ae011c0548b390ece1cec3938acb16a2301c01d8b4306b6)) (q (ReplayFast.packedGroup 2 0x188c16a8acb00262d0c59e80888003000c6508000801700dc01080030002005c026803f00f202340088007006e029c02280510c86053c29681c516722a3c39b832f01ca08e41c086e3052e0222001c03700062d040264009807e04040074003807e003c001800b002a17ec2a984170012003400d802d09b1) (ReplayFast.packedGroup 1 0xa19d433580010cc60172000c643007e01e4007800700a2004402280a70016000403b814f0a5a002459c804d0e76)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17594 : (runProg 6 (evenMask 217) (s17594,get4 s17594 0) p17594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h91 h96 h100 h110 h112 h114 h120 h122 h123
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s17594 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5239 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,Z7476,Z917,Z917⟩,(R u4 Z1827 4),(R u64 Z2876 64)⟩,⟨⟨(R u65 Z219 65),(R Z5764 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1123,Z2083,Z3337⟩,⟨⟨(R u78 Z472 78),Z6905,(R u78 Z472 78),(R u78 Z472 78)⟩,(R Z1337 u122 122),Z2321,Z3601⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z7182,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,Z1553,(R u57 (R u53 Z2518 53) 57),(R Z4436 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5348 u96 96) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z7582,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u117 Z1911 117),(R u57 Z2953 57)⟩,⟨⟨Z323,Z6193,Z323,Z323⟩,Z1162,Z2147,Z3388⟩,⟨⟨(R u91 Z538 91),Z6947,(R u91 Z538 91),(R u91 Z538 91)⟩,(R (R u91 Z1392 91) u123 123),(R u48 Z2362 48),Z3684⟩,⟨⟨Z720,Z7242,Z720,Z720⟩,(R u91 Z1598 91),(R (R Z2660 u113 113) u123 123),Z4938⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5538 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R Z7683 u110 110),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z1974 u110 110),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z352 4),Z6561,(R u4 Z352 4),(R u4 Z352 4)⟩,Z1198,Z2196,Z3464⟩,⟨⟨(R u68 Z581 68),Z7025,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1472,Z2417,Z3786⟩,⟨⟨Z743,Z7337,Z743,Z743⟩,(R u65 Z1689 65),(R u117 Z2737 117),Z5019⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5628 u96 96) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1093,(R Z7837 u110 110),Z1093,Z1093⟩,Z2018,(R u64 (R u48 Z3267 48) 64)⟩,⟨⟨(R u1 Z398 1),Z6823,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 (R u91 Z1276 91) 121),Z2242,Z3527⟩,⟨⟨Z641,Z7112,Z641,Z641⟩,Z1504,(R u48 Z2456 48),Z3854⟩,⟨⟨Z811,Z7428,Z811,Z811⟩,(R Z1760 u100 100),(R u117 (R u114 Z2786 114) 117),(R Z5116 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5247,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z943 u27 27),(R Z7483 u110 110),(R Z943 u27 27),(R Z943 u27 27)⟩,(R u4 Z1834 4),(R u57 Z2916 57)⟩,⟨⟨Z251,(R Z5833 u120 120),Z251,Z251⟩,Z1127,(R u57 Z2102 57),Z3352⟩,⟨⟨(R u78 Z485 78),(R Z6913 u110 110),(R u78 Z485 78),(R u78 Z485 78)⟩,(R u91 Z1368 91),(R Z2344 u110 110),Z3620⟩,⟨⟨Z707,Z7194,Z707,Z707⟩,Z1561,(R u114 Z2599 114),(R (R Z4456 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5361,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),Z7633,(R u4 Z990 4),(R u4 Z990 4)⟩,Z1924,Z3052⟩,⟨⟨Z330,Z6409,Z330,Z330⟩,Z1172,Z2161,Z3417⟩,⟨⟨(R u4 Z551 4),Z6976,(R u4 Z551 4),(R u4 Z551 4)⟩,(R Z1419 u27 27),(R u48 Z2403 48),Z3718⟩,⟨⟨Z729,(R Z7261 u110 110),Z729,Z729⟩,Z1614,(R Z2689 u50 50),(R Z4966 u96 96)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5588 u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1058 117),Z7721,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1982,Z3158⟩,⟨⟨(R u68 Z366 68),Z6720,(R u68 Z366 68),(R u68 Z366 68)⟩,(R Z1229 u96 96),Z2215,Z3471⟩,⟨⟨(R u68 Z590 68),Z7047,(R u68 Z590 68),(R u68 Z590 68)⟩,Z1476,Z2439,Z3793⟩,⟨⟨Z747,Z7351,Z747,Z747⟩,(R u65 Z1700 65),(R u117 Z2744 117),(R Z5060 u96 96)⟩⟩,⟨⟨⟨Z175,(R Z5645 u96 96),Z175,Z175⟩,Z1107,Z2027,(R u64 (R u48 Z3276 48) 64)⟩,⟨⟨(R u65 Z422 65),Z6833,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1299,Z2272,Z3581⟩,⟨⟨(R u78 Z681 78),Z7122,(R u78 Z681 78),(R u78 Z681 78)⟩,Z1511,(R u48 Z2463 48),Z3873⟩,⟨⟨(R u65 Z849 65),Z7434,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1788,Z2806,(R Z5126 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5309 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z958 91),Z7512,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u53 Z1874 53),(R u57 Z2926 57)⟩,⟨⟨(R u78 Z263 78),(R Z5871 u120 120),(R u78 Z263 78),(R u78 Z263 78)⟩,Z1135,(R u121 Z2119 121),Z3359⟩,⟨⟨Z515,Z6926,Z515,Z515⟩,(R u91 Z1375 91),(R u48 Z2349 48),Z3639⟩,⟨⟨Z711,Z7199,Z711,Z711⟩,(R u91 Z1590 91),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z4716 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5410,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),Z7646,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z1942,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u4 Z335 4),Z6528,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1178,Z2177,Z3424⟩,⟨⟨(R u4 Z560 4),Z6986,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u91 Z1429 91),(R u48 Z2408 48),Z3733⟩,⟨⟨Z734,Z7281,Z734,Z734⟩,Z1620,(R (R Z2717 u100 100) u120 120),(R (R Z4987 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5606 u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R Z7755 u110 110),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2001,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u68 Z373 68),Z6746,(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1234 u96 96) u120 120),Z2222,Z3495⟩,⟨⟨(R Z621 u14 14),Z7076,(R Z621 u14 14),(R Z621 u14 14)⟩,Z1495,Z2443,Z3803⟩,⟨⟨Z752,Z7385,Z752,Z752⟩,Z1734,(R u117 (R Z2752 u113 113) 117),Z5072⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5650 u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1114,(R u48 Z2038 48),(R u64 (R u48 Z3281 48) 64)⟩,⟨⟨(R u65 Z430 65),Z6872,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1316,(R Z2292 u100 100),Z3586⟩,⟨⟨(R u78 Z689 78),(R Z7159 u110 110),(R u78 Z689 78),(R u78 Z689 78)⟩,(R Z1526 u14 14),(R u48 Z2467 48),Z3882⟩,⟨⟨(R Z887 u50 50),(R Z7449 u110 110),(R Z887 u50 50),(R Z887 u50 50)⟩,Z1805,(R u53 Z2820 53),Z5155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5340 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),Z7555,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u117 Z1903 117),(R u121 Z2940 121)⟩,⟨⟨Z277,Z6061,Z277,Z277⟩,Z1153,(R u121 Z2126 121),Z3376⟩,⟨⟨(R u91 Z525 91),Z6940,(R u91 Z525 91),(R u91 Z525 91)⟩,(R u91 Z1384 91),Z2354,Z3649⟩,⟨⟨Z716,Z7232,Z716,Z716⟩,Z1594,Z2639,(R Z4924 u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5519 u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z7667,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z1966,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z345 4),Z6545,(R u4 Z345 4),(R u4 Z345 4)⟩,Z1184,(R (R Z2187 u110 110) u122 122),Z3430⟩,⟨⟨(R u4 Z566 4),Z7002,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1447,Z2413,Z3739⟩,⟨⟨Z738,Z7299,Z738,Z738⟩,(R u64 Z1624 64),(R u53 Z2725 53),Z4994⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5615 u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1076,Z7785,Z1076,Z1076⟩,Z2008,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z384,Z6767,Z384,Z384⟩,(R u121 Z1268 121),(R Z2236 u123 123),Z3501⟩,⟨⟨(R u78 Z629 78),Z7105,(R u78 Z629 78),(R u78 Z629 78)⟩,Z1499,Z2447,Z3830⟩,⟨⟨(R Z779 u14 14),Z7423,(R Z779 u14 14),(R Z779 u14 14)⟩,Z1743,(R u53 Z2757 53),Z5086⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5685,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1119,(R (R Z2078 u100 100) u112 112),Z3319⟩,⟨⟨(R Z462 u14 14),Z6889,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1325,Z2299,Z3593⟩,⟨⟨(R u78 Z699 78),Z7170,(R u78 Z699 78),(R u78 Z699 78)⟩,(R u78 Z1543 78),(R u64 (R u48 Z2471 48) 64),(R Z4140 u96 96)⟩,⟨⟨(R u114 Z903 114),Z7462,(R u114 Z903 114),(R u114 Z903 114)⟩,(R Z1815 u100 100),(R u117 Z2845 117),(R Z5189 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5243 u96 96) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z938 u27 27),Z7477,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u4 Z1828 4),(R u64 Z2877 64)⟩,⟨⟨Z225,Z5766,Z225,Z225⟩,Z1124,(R u57 Z2086 57),Z3339⟩,⟨⟨(R u78 Z473 78),Z6909,(R u78 Z473 78),(R u78 Z473 78)⟩,(R Z1338 u122 122),Z2334,Z3602⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z7184 u110 110),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,Z1555,(R u57 (R u53 Z2524 53) 57),(R Z4452 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5350 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),Z7586,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u117 Z1913 117),(R u57 Z2956 57)⟩,⟨⟨Z327,Z6253,Z327,Z327⟩,Z1163,Z2149,Z3412⟩,⟨⟨Z541,(R Z6967 u110 110),Z541,Z541⟩,(R (R u91 Z1393 91) u123 123),Z2365,Z3686⟩,⟨⟨Z722,Z7246,Z722,Z722⟩,Z1599,(R (R Z2661 u113 113) u123 123),(R Z4939 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5540,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),Z7691,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z1975 u110 110),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z353 4),Z6653,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1202,Z2198,Z3465⟩,⟨⟨(R u68 Z586 68),Z7028,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1473,Z2418,Z3787⟩,⟨⟨Z744,(R Z7339 u110 110),Z744,Z744⟩,(R u65 Z1692 65),(R u117 Z2739 117),Z5034⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5630 u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1098,(R Z7838 u110 110),Z1098,Z1098⟩,Z2021,(R u64 (R u48 Z3272 48) 64)⟩,⟨⟨(R u65 Z415 65),(R Z6825 u110 110),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 (R u91 Z1277 91) 121),(R u48 Z2243 48),Z3540⟩,⟨⟨Z651,(R Z7114 u110 110),Z651,Z651⟩,Z1505,(R u48 Z2458 48),Z3861⟩,⟨⟨(R u1 Z814 1),(R Z7430 u110 110),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1765,(R u117 Z2787 117),(R Z5119 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5254 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z948 91),Z7501,(R u91 Z948 91),(R u91 Z948 91)⟩,(R u4 Z1836 4),(R u57 Z2917 57)⟩,⟨⟨(R Z254 u14 14),(R Z5864 u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,Z1128,(R u121 Z2112 121),Z3353⟩,⟨⟨Z490,Z6917,Z490,Z490⟩,(R u91 Z1370 91),(R Z2345 u110 110),Z3632⟩,⟨⟨Z708,Z7196,Z708,Z708⟩,Z1562,(R u114 Z2602 114),(R Z4462 u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5371,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),Z7637,(R u68 Z999 68),(R u68 Z999 68)⟩,Z1935,(R u64 Z3069 64)⟩,⟨⟨Z332,Z6453,Z332,Z332⟩,Z1174,Z2164,Z3418⟩,⟨⟨(R u4 Z554 4),(R Z6978 u110 110),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1420,(R u48 Z2404 48),Z3719⟩,⟨⟨Z731,Z7272,Z731,Z731⟩,Z1617,(R Z2690 u50 50),Z4968⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z5594 u96 96) u120 120),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1059 117),Z7725,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z1984,(R u64 Z3174 64)⟩,⟨⟨(R u68 Z367 68),Z6725,(R u68 Z367 68),(R u68 Z367 68)⟩,(R (R Z1230 u96 96) u120 120),Z2216,Z3488⟩,⟨⟨(R u68 Z592 68),Z7051,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1484,Z2440,Z3794⟩,⟨⟨Z748,Z7356,Z748,Z748⟩,(R u65 Z1703 65),(R u117 Z2745 117),Z5061⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5647 u96 96) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1108,Z2030,(R u64 (R u48 Z3278 48) 64)⟩,⟨⟨(R u65 Z424 65),Z6837,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1300,Z2284,Z3582⟩,⟨⟨(R u78 Z683 78),Z7126,(R u78 Z683 78),(R u78 Z683 78)⟩,Z1513,(R u64 (R u48 Z2464 48) 64),Z3875⟩,⟨⟨(R u65 Z854 65),Z7438,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1789,(R u53 Z2809 53),Z5130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5327 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z961 91),Z7516,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u53 Z1879 53),(R u57 Z2927 57)⟩,⟨⟨(R u78 Z268 78),Z5872,(R u78 Z268 78),(R u78 Z268 78)⟩,Z1137,(R u121 Z2121 121),Z3372⟩,⟨⟨(R Z517 u27 27),(R Z6928 u110 110),(R Z517 u27 27),(R Z517 u27 27)⟩,(R u91 Z1378 91),(R u48 Z2350 48),Z3641⟩,⟨⟨Z712,Z7227,Z712,Z712⟩,(R u91 Z1591 91),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R Z4908 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5413 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z7656 u110 110),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z1954,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u4 Z339 4),Z6533,(R u4 Z339 4),(R u4 Z339 4)⟩,Z1179,(R (R Z2183 u110 110) u122 122),Z3425⟩,⟨⟨(R u4 Z561 4),Z6990,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u91 Z1430 91),(R u48 Z2410 48),Z3735⟩,⟨⟨Z735,Z7284,Z735,Z735⟩,(R u64 Z1621 64),(R u53 Z2722 53),(R Z4989 u96 96)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5607 u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),Z7757,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2002,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u68 Z377 68),Z6752,(R u68 Z377 68),(R u68 Z377 68)⟩,Z1235,Z2224,Z3496⟩,⟨⟨(R u78 Z626 78),Z7080,(R u78 Z626 78),(R u78 Z626 78)⟩,Z1496,Z2444,Z3806⟩,⟨⟨Z756,Z7386,Z756,Z756⟩,(R Z1735 u50 50),Z2753,Z5074⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5652 u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1115,(R u48 Z2044 48),(R u64 (R u48 Z3283 48) 64)⟩,⟨⟨(R u65 Z431 65),Z6884,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1317,(R (R Z2293 u100 100) u112 112),Z3587⟩,⟨⟨(R u78 Z690 78),Z7161,(R u78 Z690 78),(R u78 Z690 78)⟩,(R u78 Z1532 78),(R u64 (R u48 Z2468 48) 64),Z3884⟩,⟨⟨(R Z888 u50 50),Z7454,(R Z888 u50 50),(R Z888 u50 50)⟩,Z1808,(R u53 Z2822 53),(R Z5168 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5341 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),Z7567,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u117 Z1905 117),(R u121 Z2941 121)⟩,⟨⟨Z301,Z6077,Z301,Z301⟩,Z1155,(R u121 Z2128 121),Z3382⟩,⟨⟨(R u91 Z529 91),Z6941,(R u91 Z529 91),(R u91 Z529 91)⟩,(R (R u91 Z1389 91) u123 123),Z2356,Z3651⟩,⟨⟨Z717,(R Z7234 u110 110),Z717,Z717⟩,Z1595,Z2645,Z4926⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5521,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z7674 u110 110),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z1969,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z346 4),Z6549,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1186,(R (R Z2188 u110 110) u122 122),Z3441⟩,⟨⟨(R u68 Z574 68),(R Z7005 u110 110),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1469,Z2414,Z3741⟩,⟨⟨Z740,Z7301,Z740,Z740⟩,(R u64 Z1625 64),(R u53 Z2732 53),Z5000⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5616 u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1087,(R Z7819 u110 110),Z1087,Z1087⟩,Z2010,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z387,Z6781,Z387,Z387⟩,(R u121 Z1270 121),(R Z2238 u123 123),Z3503⟩,⟨⟨(R u78 Z632 78),Z7107,(R u78 Z632 78),(R u78 Z632 78)⟩,Z1500,(R Z2449 u112 112),Z3835⟩,⟨⟨(R u78 Z785 78),Z7424,(R u78 Z785 78),(R u78 Z785 78)⟩,(R u114 Z1744 114),(R u53 Z2762 53),(R Z5102 u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5703 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,Z1120,(R (R Z2079 u100 100) u120 120),Z3321⟩,⟨⟨Z464,Z6895,Z464,Z464⟩,Z1328,Z2316,Z3594⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z7173,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,(R u78 Z1545 78),(R u48 Z2472 48),(R Z4204 u96 96)⟩,⟨⟨(R u114 Z905 114),Z7468,(R u114 Z905 114),(R u114 Z905 114)⟩,(R Z1816 u100 100),(R u117 Z2846 117),Z5233⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5245 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z940,(R Z7479 u110 110),Z940,Z940⟩,(R u4 Z1831 4),(R u64 Z2879 64)⟩,⟨⟨(R Z249 u14 14),(R Z5784 u120 120),(R Z249 u14 14),(R Z249 u14 14)⟩,Z1125,(R u57 Z2089 57),Z3341⟩,⟨⟨(R u78 Z478 78),Z6911,(R u78 Z478 78),(R u78 Z478 78)⟩,(R Z1339 u122 122),Z2336,Z3603⟩,⟨⟨Z705,Z7186,Z705,Z705⟩,Z1556,(R u57 (R u53 Z2525 53) 57),(R (R Z4453 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5351 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z7601 u110 110),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u117 Z1914 117),(R u57 Z3011 57)⟩,⟨⟨Z328,Z6309,Z328,Z328⟩,Z1166,Z2151,Z3413⟩,⟨⟨Z546,Z6972,Z546,Z546⟩,(R Z1415 u27 27),Z2401,Z3688⟩,⟨⟨Z723,Z7251,Z723,Z723⟩,Z1611,(R (R Z2665 u113 113) u123 123),Z4941⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5582 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),Z7703,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z1976 u110 110),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z361 68),Z6716,(R u68 Z361 68),(R u68 Z361 68)⟩,Z1209,Z2207,Z3469⟩,⟨⟨(R u68 Z587 68),Z7037,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1474,Z2419,Z3789⟩,⟨⟨Z745,Z7340,Z745,Z745⟩,(R u65 Z1694 65),(R u117 Z2740 117),(R Z5052 u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5631 u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1103,(R Z7843 u110 110),Z1103,Z1103⟩,Z2023,(R u64 (R u48 Z3274 48) 64)⟩,⟨⟨(R u65 Z418 65),Z6826,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1279 121),Z2245,Z3542⟩,⟨⟨(R u78 Z679 78),Z7115,(R u78 Z679 78),(R u78 Z679 78)⟩,Z1507,(R u48 Z2459 48),Z3866⟩,⟨⟨(R u65 Z840 65),Z7431,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1782,(R u117 Z2788 117),(R (R Z5123 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5288 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z954 91),Z7502,(R u91 Z954 91),(R u91 Z954 91)⟩,(R u4 Z1837 4),(R u57 Z2918 57)⟩,⟨⟨(R u78 Z256 78),(R Z5869 u120 120),(R u78 Z256 78),(R u78 Z256 78)⟩,Z1129,(R u121 Z2115 121),Z3355⟩,⟨⟨Z493,Z6920,Z493,Z493⟩,(R u91 Z1372 91),(R Z2346 u110 110),Z3633⟩,⟨⟨Z709,Z7197,Z709,Z709⟩,Z1563,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5388,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z7641,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1937,Z3072⟩,⟨⟨Z333,Z6472,Z333,Z333⟩,Z1175,Z2166,Z3420⟩,⟨⟨(R u4 Z555 4),Z6979,(R u4 Z555 4),(R u4 Z555 4)⟩,(R u91 Z1423 91),(R u48 Z2405 48),Z3721⟩,⟨⟨Z732,(R Z7279 u110 110),Z732,Z732⟩,Z1618,(R u114 Z2694 114),Z4977⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5596 u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R Z7728 u110 110),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z1995,Z3183⟩,⟨⟨(R u68 Z371 68),Z6736,(R u68 Z371 68),(R u68 Z371 68)⟩,(R (R Z1232 u96 96) u120 120),Z2219,Z3489⟩,⟨⟨Z599,Z7053,Z599,Z599⟩,Z1485,Z2441,Z3799⟩,⟨⟨Z749,Z7368,Z749,Z749⟩,(R Z1706 u113 113),(R u117 Z2749 117),Z5065⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5648 u96 96) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1110,(R u48 Z2032 48),(R u64 Z3279 64)⟩,⟨⟨(R u65 Z427 65),Z6854,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1302,(R (R Z2289 u100 100) u112 112),Z3583⟩,⟨⟨(R u78 Z684 78),Z7131,(R u78 Z684 78),(R u78 Z684 78)⟩,Z1515,(R u48 Z2465 48),Z3878⟩,⟨⟨(R Z859 u113 113),Z7442,(R Z859 u113 113),(R Z859 u113 113)⟩,Z1791,(R u53 Z2810 53),Z5136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5336 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,Z7525,Z966,Z966⟩,(R u53 Z1885 53),(R u57 Z2928 57)⟩,⟨⟨(R u78 Z269 78),Z5914,(R u78 Z269 78),(R u78 Z269 78)⟩,Z1146,(R u121 Z2123 121),Z3373⟩,⟨⟨(R Z518 u27 27),Z6934,(R Z518 u27 27),(R Z518 u27 27)⟩,(R u91 Z1379 91),(R u48 Z2351 48),Z3642⟩,⟨⟨Z713,Z7228,Z713,Z713⟩,(R u91 Z1592 91),Z2621,(R Z4917 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5512 u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z7661,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1957,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u4 Z340 4),Z6537,(R u4 Z340 4),(R u4 Z340 4)⟩,Z1181,(R (R Z2185 u110 110) u122 122),Z3427⟩,⟨⟨(R u4 Z563 4),Z6995,(R u4 Z563 4),(R u4 Z563 4)⟩,Z1435,(R u48 Z2411 48),Z3737⟩,⟨⟨Z736,Z7290,Z736,Z736⟩,(R u64 Z1622 64),(R u53 Z2723 53),Z4991⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5609 u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z7759 u110 110),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2003,Z3237⟩,⟨⟨(R u68 Z378 68),Z6758,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u57 Z1242 57),Z2228,Z3498⟩,⟨⟨(R u78 Z627 78),Z7083,(R u78 Z627 78),(R u78 Z627 78)⟩,Z1497,Z2445,Z3823⟩,⟨⟨Z757,Z7395,Z757,Z757⟩,(R Z1736 u50 50),(R u53 Z2755 53),(R Z5075 u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5664,(R u65 Z207 65),(R u65 Z207 65)⟩,Z1116,Z2060,(R u64 (R u48 Z3284 48) 64)⟩,⟨⟨Z440,Z6885,Z440,Z440⟩,Z1319,(R (R Z2294 u100 100) u112 112),Z3589⟩,⟨⟨(R u78 Z692 78),Z7165,(R u78 Z692 78),(R u78 Z692 78)⟩,(R u78 Z1534 78),(R u48 Z2469 48),Z3885⟩,⟨⟨(R u114 Z897 114),(R Z7457 u110 110),(R u114 Z897 114),(R u114 Z897 114)⟩,(R Z1813 u100 100),(R u117 Z2843 117),Z5170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5343 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R Z7574 u110 110),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u117 Z1907 117),(R u121 Z2944 121)⟩,⟨⟨Z302,Z6129,Z302,Z302⟩,Z1157,Z2131,Z3384⟩,⟨⟨(R u91 Z531 91),(R Z6942 u110 110),(R u91 Z531 91),(R u91 Z531 91)⟩,(R (R u91 Z1390 91) u123 123),(R u48 Z2359 48),Z3682⟩,⟨⟨Z718,Z7235,Z718,Z718⟩,(R u91 Z1596 91),Z2646,(R Z4933 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5528 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),Z7675,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z1971 u110 110),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z347 4),(R Z6553 u110 110),(R u4 Z347 4),(R u4 Z347 4)⟩,Z1191,Z2189,Z3446⟩,⟨⟨(R u68 Z577 68),(R Z7023 u110 110),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1470,Z2415,Z3756⟩,⟨⟨Z741,(R Z7303 u110 110),Z741,Z741⟩,(R u64 Z1626 64),(R u53 Z2735 53),Z5010⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5621 u96 96) u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,(R Z7833 u110 110),Z1088,Z1088⟩,Z2012,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u1 Z389 1),Z6787,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1271 121),(R Z2240 u123 123),Z3505⟩,⟨⟨(R u78 Z634 78),Z7108,(R u78 Z634 78),(R u78 Z634 78)⟩,Z1501,(R Z2450 u112 112),Z3837⟩,⟨⟨(R u78 Z786 78),Z7425,(R u78 Z786 78),(R u78 Z786 78)⟩,(R u114 Z1746 114),(R u117 (R u114 Z2784 114) 117),Z5113⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5723,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1121,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3323⟩,⟨⟨(R Z465 u14 14),Z6899,(R Z465 u14 14),(R Z465 u14 14)⟩,Z1331,Z2318,Z3595⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z7176,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,(R u78 Z1546 78),(R u64 (R u48 Z2473 48) 64),(R Z4424 u96 96)⟩,⟨⟨(R u114 Z908 114),Z7474,(R u114 Z908 114),(R u114 Z908 114)⟩,(R u4 Z1822 4),(R u117 Z2847 117),(R Z5235 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5246 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z941 u27 27),Z7480,(R Z941 u27 27),(R Z941 u27 27)⟩,(R u4 Z1833 4),Z2882⟩,⟨⟨(R Z250 u14 14),(R Z5812 u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,Z1126,(R u57 Z2095 57),Z3351⟩,⟨⟨(R u78 Z479 78),Z6912,(R u78 Z479 78),(R u78 Z479 78)⟩,(R Z1340 u122 122),(R Z2342 u110 110),Z3613⟩,⟨⟨Z706,Z7190,Z706,Z706⟩,Z1557,(R u114 Z2598 114),(R (R Z4454 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5352,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),Z7621,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u117 Z1917 117),(R u57 Z3013 57)⟩,⟨⟨Z329,Z6361,Z329,Z329⟩,Z1169,Z2154,Z3415⟩,⟨⟨(R u4 Z548 4),Z6973,(R u4 Z548 4),(R u4 Z548 4)⟩,(R Z1418 u27 27),(R u48 Z2402 48),Z3707⟩,⟨⟨Z724,(R Z7253 u110 110),Z724,Z724⟩,Z1612,Z2666,Z4950⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5587 u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R Z7719 u110 110),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1977,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z365 68),Z6719,(R u68 Z365 68),(R u68 Z365 68)⟩,Z1211,Z2210,Z3470⟩,⟨⟨(R u68 Z589 68),Z7038,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1475,Z2420,Z3791⟩,⟨⟨Z746,Z7341,Z746,Z746⟩,(R u65 Z1698 65),(R u117 Z2741 117),Z5054⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R (R Z5643 u96 96) u120 120),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,Z1105,Z2026,(R u64 Z3275 64)⟩,⟨⟨(R u65 Z421 65),Z6827,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1288,Z2271,Z3543⟩,⟨⟨(R u78 Z680 78),Z7116,(R u78 Z680 78),(R u78 Z680 78)⟩,Z1509,(R u48 Z2461 48),Z3868⟩,⟨⟨(R u65 Z845 65),Z7432,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1787,(R u117 Z2789 117),(R Z5125 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5308 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z956,Z7506,Z956,Z956⟩,(R u4 Z1838 4),(R u57 Z2920 57)⟩,⟨⟨(R u78 Z262 78),(R Z5870 u120 120),(R u78 Z262 78),(R u78 Z262 78)⟩,Z1134,(R u121 Z2117 121),Z3357⟩,⟨⟨(R Z514 u27 27),Z6924,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u91 Z1373 91),Z2347,Z3635⟩,⟨⟨Z710,(R Z7198 u110 110),Z710,Z710⟩,Z1567,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R Z4714 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5395,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),Z7643,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1939,Z3098⟩,⟨⟨Z334,Z6493,Z334,Z334⟩,Z1177,Z2171,Z3422⟩,⟨⟨(R u4 Z557 4),Z6980,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u91 Z1424 91),(R u48 Z2406 48),Z3722⟩,⟨⟨Z733,Z7280,Z733,Z733⟩,(R u64 Z1619 64),(R u114 Z2707 114),(R Z4979 u96 96)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5604 u96 96) u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),Z7730,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z1998,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨(R u68 Z372 68),Z6742,(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R Z1233 u96 96) u120 120),Z2220,Z3493⟩,⟨⟨Z615,Z7066,Z615,Z615⟩,Z1487,Z2442,Z3800⟩,⟨⟨Z750,(R Z7384 u110 110),Z750,Z750⟩,Z1712,(R u117 Z2751 117),Z5071⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5649 u96 96) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,Z1113,Z2033,(R u64 (R u48 Z3280 48) 64)⟩,⟨⟨(R u65 Z428 65),(R Z6870 u110 110),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1305,(R (R Z2290 u100 100) u112 112),Z3585⟩,⟨⟨(R u78 Z686 78),Z7143,(R u78 Z686 78),(R u78 Z686 78)⟩,Z1518,(R u64 (R u48 Z2466 48) 64),Z3881⟩,⟨⟨Z864,Z7447,Z864,Z864⟩,Z1802,(R u53 Z2818 53),Z5149⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5338,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R Z7553 u110 110),Z970,Z970⟩,(R u117 Z1900 117),(R u57 Z2929 57)⟩,⟨⟨(R u78 Z274 78),Z5989,(R u78 Z274 78),(R u78 Z274 78)⟩,Z1151,(R u121 Z2125 121),Z3375⟩,⟨⟨(R Z519 u27 27),Z6938,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u91 Z1381 91),Z2353,Z3644⟩,⟨⟨Z714,Z7229,Z714,Z714⟩,Z1593,Z2634,Z4919⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5517 u96 96) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R Z7663 u110 110),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z1963,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u4 Z341 4),Z6541,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1182,(R Z2186 u122 122),Z3428⟩,⟨⟨(R u4 Z564 4),(R Z6997 u110 110),(R u4 Z564 4),(R u4 Z564 4)⟩,(R Z1446 u96 96),Z2412,Z3738⟩,⟨⟨Z737,Z7295,Z737,Z737⟩,Z1623,(R u53 Z2724 53),Z4992⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5613 u96 96) u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1070,(R Z7783 u110 110),Z1070,Z1070⟩,Z2005,Z3257⟩,⟨⟨(R u68 Z379 68),Z6762,(R u68 Z379 68),(R u68 Z379 68)⟩,(R u121 (R u91 Z1265 91) 121),Z2230,Z3500⟩,⟨⟨(R u78 Z628 78),Z7089,(R u78 Z628 78),(R u78 Z628 78)⟩,Z1498,Z2446,Z3829⟩,⟨⟨(R u48 Z768 48),Z7399,(R u48 Z768 48),(R u48 Z768 48)⟩,(R Z1737 u50 50),(R u53 Z2756 53),Z5076⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5670,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1118,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3317⟩,⟨⟨(R Z461 u14 14),Z6886,(R Z461 u14 14),(R Z461 u14 14)⟩,Z1322,Z2295,Z3591⟩,⟨⟨(R u78 Z695 78),(R Z7168 u110 110),(R u78 Z695 78),(R u78 Z695 78)⟩,(R u78 Z1536 78),(R u64 (R u48 Z2470 48) 64),Z4124⟩,⟨⟨(R u114 Z899 114),Z7461,(R u114 Z899 114),(R u114 Z899 114)⟩,(R Z1814 u100 100),(R u117 Z2844 117),(R Z5188 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5347 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),Z7576,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u117 Z1909 117),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨Z303,Z6164,Z303,Z303⟩,Z1161,Z2136,Z3385⟩,⟨⟨(R u91 Z535 91),Z6943,(R u91 Z535 91),(R u91 Z535 91)⟩,(R (R u91 Z1391 91) u123 123),(R u48 Z2360 48),Z3683⟩,⟨⟨Z719,Z7236,Z719,Z719⟩,(R u91 Z1597 91),Z2649,Z4935⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5530,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),Z7676,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z1972 u110 110),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z351 4),Z6557,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1197,Z2194,Z3462⟩,⟨⟨(R u68 Z580 68),Z7024,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1471,Z2416,Z3763⟩,⟨⟨Z742,Z7304,Z742,Z742⟩,(R u1 Z1663 1),(R u53 Z2736 53),Z5013⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5623 u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1090,Z7834,Z1090,Z1090⟩,Z2014,(R Z3263 u123 123)⟩,⟨⟨(R u1 Z392 1),Z6821,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2241 u123 123),Z3506⟩,⟨⟨(R u78 Z635 78),Z7111,(R u78 Z635 78),(R u78 Z635 78)⟩,Z1502,(R u48 Z2455 48),Z3839⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z7426,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R u114 Z1755 114),(R u117 (R u114 Z2785 114) 117),(R Z5115 u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5748 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1122,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3325⟩,⟨⟨(R Z466 u14 14),Z6902,(R Z466 u14 14),(R Z466 u14 14)⟩,(R Z1336 u122 122),Z2319,Z3596⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z7180,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,(R Z1548 u96 96),(R u64 (R u48 Z2474 48) 64),(R Z4428 u96 96)⟩,⟨⟨Z911,(R Z7475 u110 110),Z911,Z911⟩,(R u4 Z1825 4),(R u117 Z2848 117),(R Z5236 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17594 ok17594)
